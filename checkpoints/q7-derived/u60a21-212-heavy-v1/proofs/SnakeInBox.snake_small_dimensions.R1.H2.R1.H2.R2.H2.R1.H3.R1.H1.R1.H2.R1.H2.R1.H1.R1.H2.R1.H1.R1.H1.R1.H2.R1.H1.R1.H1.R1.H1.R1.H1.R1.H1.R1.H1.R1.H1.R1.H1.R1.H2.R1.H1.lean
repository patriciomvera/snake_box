import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 72019286777859)) (leaf 4309361)) (.fork (.fork (leaf 140202833862871) (leaf 85218258296859)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 460020114175) (leaf 461630923525)) (leaf 653)) (.fork (leaf 57613155) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 911196409186092210183895384112)) (leaf 443509318355)) (.fork (leaf 1183538385630951721292142985310) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 56367819) (leaf 4555261)) (leaf 46440415236)) (.fork (leaf 935920755438411884356153589818) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 57809787)) (leaf 4587977)) (.fork (leaf 47834058006599) (leaf 53746059))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 55040553)) (leaf 136901614280857)) (.fork (leaf 4227417) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 1267728283084220674327277469824)) (leaf 4276521)) (.fork (leaf 53330676293663) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 34637770743847)) (leaf 1242968575382764907674482425974)) (.fork (leaf 139105067245805) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 1188499817268455151218130681952)) (leaf 4325759)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 56924943)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 85221748859011)) (leaf 250)) (.fork (leaf 58384693) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 846815668756377456688769843222)) (leaf 439079592649)) (.fork (leaf 990414902064898750246514917392) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 120406926254107)) (leaf 435857973953)) (.fork (leaf 70926084153425) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4473337)) (leaf 4440531)) (.fork (leaf 4473321) (leaf 4374825))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 12644987756547)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136901614297269) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4555237)) (leaf 469282267927)) (.fork (leaf 58022805) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 119311441666201)) (leaf 4538755)) (.fork (leaf 56531679) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440541)) (leaf 139100905971885)) (.fork (.fork (leaf 4325683) (leaf 53975463)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 140204578889967)) (leaf 131407143362735)) (.fork (leaf 4456905) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 35738356146207)) (leaf 69827243532351)) (.fork (leaf 1134023806189555049689116655690) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 4571543) (leaf 22541666164741)) (leaf 4309293)) (.fork (leaf 4555201) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 466060649233)) (leaf 137997233119347)) (.fork (leaf 53330676293661) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 58384681) (leaf 125908377215173)) (leaf 4456865)) (.fork (leaf 62127843385361) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4538849)) (leaf 454248047345)) (.fork (leaf 57729796874249) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4538769) (leaf 437468783299)) (leaf 440690401997)) (.fork (leaf 4342093) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 132506789388489)) (leaf 29140078370853)) (.fork (.fork (leaf 58384665) (leaf 4555257)) (leaf 4522493))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4563499)) (leaf 18144022437905)) (.fork (leaf 95117218521101) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 55630449)) (leaf 136904835801289)) (.fork (leaf 140204578660475) (leaf 442032743119))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 54843921)) (leaf 4260225)) (.fork (leaf 871577492225609516479488393248) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 85222151577731)) (leaf 35736342749201)) (.fork (leaf 4489679) (leaf 42414448713))) (.fork (.fork (.fork (leaf 57285435) (leaf 4366867)) (leaf 1267728283084220674327277207680)) (.fork (leaf 4210975) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 822053844696854088489839919116)) (leaf 931005867666333555936184696888)) (.fork (leaf 66527500738601) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 123709085573321)) (leaf 55024167)) (.fork (leaf 940910596906454227163330347068) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4391293)) (leaf 66526426767385)) (.fork (.fork (leaf 22541129293831) (leaf 871577492225609516479219892256)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4538831)) (leaf 134705544077493)) (.fork (leaf 99509359501333) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70926621089889)) (leaf 4538785)) (.fork (leaf 106113677861009) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53762445)) (leaf 132505178595473)) (.fork (leaf 841863304062539150880236142612) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 78624276406403)) (leaf 46732801122309)) (.fork (leaf 623) (leaf 4555265))) (.fork (.fork (.fork (leaf 54696447) (leaf 72018481422339)) (leaf 727958917284696619459446849542)) (.fork (leaf 4538777) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4243741)) (leaf 4522491)) (.fork (leaf 141304358969569) (leaf 4243813))) (.fork (.fork (.fork (leaf 4391269) (leaf 135805726941411)) (leaf 136904835915977)) (.fork (leaf 635) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 70927023743041)) (leaf 457066963705)) (.fork (.fork (leaf 54663675) (leaf 4407779)) (leaf 681))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 123708011454617)) (leaf 4555235)) (.fork (leaf 70927023825015) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 127007486189767)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 55990941))) (.fork (.fork (.fork (leaf 4538779) (leaf 4309347)) (leaf 1064700371882249584611865968782)) (.fork (leaf 70926889525345) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 124807791796355)) (leaf 134702322458677)) (.fork (leaf 124802288099427) (leaf 4440517))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4473303)) (leaf 4456945)) (.fork (leaf 473577759523) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 767577834835439091427274276902)) (leaf 461765157637)) (.fork (leaf 96214716899371) (leaf 4276531))) (.fork (.fork (.fork (leaf 44964896879) (leaf 56515293)) (leaf 1109271653573446052925511303232)) (.fork (leaf 4424161) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 141303956250849)) (leaf 53331750395977)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 44535120011273)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 457335431929)) (leaf 1109271653573455062324326301760)) (.fork (leaf 29138736029701) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 140204444672215)) (leaf 1084509830362490931464203714614)) (.fork (leaf 99515801968661) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4407775) (leaf 4465183)) (leaf 24740957888517)) (.fork (leaf 4325725) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 55531042054213)) (leaf 98)) (.fork (leaf 851768033450251791294590943256) (leaf 4276579))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 5021876)) (leaf 846815668756404478836625424406)) (.fork (leaf 70927023611969) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 72019286745091)) (leaf 436126442177)) (.fork (leaf 69823216672815) (leaf 58384765))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4571567)) (leaf 40134926016521)) (.fork (leaf 123709622493385) (leaf 70925010329689))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 43891023967)) (leaf 40134925950981)) (.fork (leaf 134704738771141) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1109271653573455062323789299776)) (leaf 4210991)) (.fork (leaf 437334549187) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 438945358537)) (leaf 133605897429091)) (.fork (leaf 14844279480323) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 122) (leaf 836910939368709853920291733522)) (leaf 56351433)) (.fork (leaf 4391247) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 139103322218709)) (leaf 66526426865737)) (.fork (leaf 4391295) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 66528440164409)) (leaf 44535523156043)) (.fork (leaf 4227429) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 136903762043093)) (leaf 70927023743073)) (.fork (leaf 641) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 53017886822) (leaf 7129)) (leaf 172)) (.fork (leaf 767577834835439090877182820374) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4555259)) (leaf 132507192074449)) (.fork (.fork (leaf 4227361) (leaf 458677773053)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 673) (leaf 140200686117047)) (leaf 53942691)) (.fork (leaf 132503030833297) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 66526963769429)) (leaf 53331750412361)) (.fork (leaf 55528894341157) (leaf 4571545))) (.fork (.fork (.fork (leaf 4587983) (leaf 643)) (leaf 4522465)) (.fork (leaf 58384761) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 39058595863)) (leaf 1015176725534081272640691126410)) (.fork (leaf 453979579121) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4227393) (leaf 1247920940039705221737177874552)) (leaf 671)) (.fork (leaf 76425118900227) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 119311307448473)) (leaf 58384685)) (.fork (leaf 57105189) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 70927023824991)) (leaf 70927023808625)) (.fork (leaf 4538821) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 7147429601283)) (leaf 54494462076)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4276581)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 42817151055) (leaf 69826975031351)) (leaf 4325755)) (.fork (leaf 4588027) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4522453)) (leaf 40134925950983)) (.fork (leaf 137997233119323) (leaf 4227433))) (.fork (.fork (.fork (leaf 4571523) (leaf 29139004465157)) (leaf 822053845287149898848545570828)) (.fork (leaf 105015105871919) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 26)) (leaf 124808194449539)) (.fork (leaf 461496689413) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 141304358904033)) (leaf 53582199)) (.fork (leaf 53959077) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 42334217674757)) (leaf 4358529)) (.fork (leaf 97318524477487) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 1129071441495734758279226654792)) (leaf 132507191861423)) (.fork (leaf 80814775779332) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 67627683438643)) (leaf 54303183)) (.fork (.fork (leaf 107211712913411) (leaf 1030033818471898054197563752480)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 70927023808609)) (leaf 56892171)) (.fork (leaf 120406926319643) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 443375084243)) (leaf 62129454227497)) (.fork (leaf 4440475) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4588033)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4506001) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1109252612881106658073752371264)) (leaf 1247920940039705215139034103928)) (.fork (leaf 822053845287203943693542834188) (leaf 56711925))) (.fork (.fork (.fork (leaf 4489723) (leaf 23641312026627)) (leaf 74225826193411)) (.fork (leaf 58399683) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 70926084087889)) (leaf 629)) (.fork (leaf 4325729) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4292941)) (leaf 123705863905425)) (.fork (leaf 106114751783085) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 101717107974297)) (leaf 138005018599603)) (.fork (leaf 1252872095844639916863203786938) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4424193) (leaf 56875785)) (leaf 96218475782191)) (.fork (leaf 4276535) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 5218508)) (leaf 45631544647683)) (.fork (leaf 70926889607261) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4424185) (leaf 132506252353737)) (leaf 812149115899509319876720771140)) (.fork (leaf 35738356211759) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 53332690001999)) (leaf 57088803)) (.fork (leaf 58203051) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 69823216607263)) (leaf 4227357)) (.fork (leaf 30238247673863) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 141304224686305)) (leaf 58383297)) (.fork (leaf 1005271995260933923337441165334) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 4555255)) (leaf 1247920940039705221737177612408)) (.fork (leaf 4424165) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 42280214599)) (leaf 35737416605737)) (.fork (.fork (leaf 67626206978075) (leaf 33538661785629)) (leaf 4227441))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 58219437)) (leaf 4596271)) (.fork (leaf 4432411) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 56154801)) (leaf 4440573)) (.fork (leaf 575) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 138005287166179)) (leaf 58384669)) (.fork (leaf 4243835) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4506059)) (leaf 54876693)) (.fork (leaf 1178595087991454503741959667804) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4227409) (leaf 138005018534011)) (leaf 53331750412365)) (.fork (leaf 57727649128457) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1218209169838954549289179250796)) (leaf 4358525)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4292877)) (leaf 43488321625)) (.fork (leaf 437603017411) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 891386950410734484999266664520)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 123709085573265) (leaf 140204577906811)) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 4506097) (leaf 577)) (leaf 452368769771)) (.fork (leaf 52212482138) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53286355050)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 44025258081))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4374849)) (leaf 141304224751809)) (.fork (leaf 136905372803273) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 802244385921482852506127581188)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 1010224360840251973481320742936)) (leaf 40133315338247)) (.fork (leaf 583) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53221707)) (leaf 1188499817268446144018875940960)) (.fork (leaf 693292364427837485998026178580) (leaf 51129237069837))) (.fork (.fork (.fork (leaf 4424097) (leaf 1188490447982663666200514658400)) (leaf 48185458718)) (.fork (leaf 114912858284177) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4522393)) (leaf 4301323)) (.fork (.fork (leaf 4374801) (leaf 138003542139035)) (leaf 114912455614601))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 70925010313249)) (leaf 55056939)) (.fork (leaf 4358441) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 76424849481731)) (leaf 35737953542169)) (.fork (leaf 48051224604) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 53926305) (leaf 4506057)) (leaf 767577834835439091427274276886)) (.fork (leaf 4276533) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 990405230067978467210733617168)) (leaf 140204578857083)) (.fork (leaf 62125695672361) (leaf 4358465))) (.fork (.fork (.fork (leaf 51809779796) (leaf 35736342732825)) (leaf 4473301)) (.fork (leaf 16079734143533146123) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4292989)) (leaf 67627683438675)) (.fork (leaf 1143928535577249675705230868558) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4374815) (leaf 141303419248833)) (leaf 38655893521)) (.fork (leaf 1129071441495703231432567619656) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 30239321546759)) (leaf 569)) (.fork (leaf 1119166711812874212685653246020) (leaf 43085619283))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 46734412161093)) (leaf 85218258313243)) (.fork (leaf 1228113899115946189564484649072) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 22541666164743)) (leaf 4260161)) (.fork (leaf 53332689936415) (leaf 39192829977))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 130304812884013)) (leaf 4506063)) (.fork (leaf 473846227747) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 52642485)) (leaf 56171187)) (.fork (leaf 457201197817) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 58039191)) (leaf 14844816416771)) (.fork (leaf 123709085196433) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 53332287299657)) (leaf 136905372803301)) (.fork (leaf 439213826761) (leaf 4505999))) (.fork (.fork (.fork (leaf 55614063) (leaf 1262776220732490710621275799678)) (leaf 742796666782183246296282071052)) (.fork (leaf 434515632827) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 95118829920301)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 53565813) (leaf 48933166964745)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4227425) (leaf 673482905652448238364382052364)) (leaf 111610833232003)) (.fork (leaf 22541129293829) (leaf 136905775554793)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 57072417)) (leaf 1143928535060736335292688089166)) (.fork (leaf 53795217) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 54352341) (leaf 61027123585063)) (leaf 792339655980340863884071403552)) (.fork (leaf 4497955) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 861672761804897222335639683100)) (leaf 132507192058031)) (.fork (leaf 4473317) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 137996964618331)) (leaf 871577492225609516479488393296)) (.fork (leaf 141303956250817) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4374835)) (leaf 4391289)) (.fork (leaf 911196409186092210184164016208) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4292987) (leaf 1158785629363652716749034913876)) (leaf 476799378221)) (.fork (leaf 4424149) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 478275953455)) (leaf 62129453998121)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4489665)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 30239724216359)) (leaf 95115071070253)) (.fork (leaf 130303739076653) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1257824460501553204927940493436)) (leaf 4530727)) (.fork (leaf 4292907) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 464584073995)) (leaf 4391281)) (.fork (leaf 51132727140365) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 58384753)) (leaf 70926889607285)) (.fork (leaf 1010214688548219814063071363096) (leaf 58384695))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53332287234073)) (leaf 5218380)) (.fork (leaf 655) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 454113813233)) (leaf 141304224555201)) (.fork (leaf 4235779) (leaf 470624609051))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 51129505521691)) (leaf 51132458688525)) (.fork (leaf 4309265) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53385567)) (leaf 5014110)) (.fork (.fork (leaf 123709622493337) (leaf 30239724199943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4538837) (leaf 96211495673871)) (leaf 4571547)) (.fork (leaf 4506093) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4538765)) (leaf 127008023060679)) (.fork (leaf 140203907735727) (leaf 54483429))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332555702301)) (leaf 4268551)) (.fork (leaf 55530505150469) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 47830836387863)) (leaf 48934106603603)) (.fork (leaf 4358513) (leaf 4473289))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 134705544192197)) (leaf 473980461859)) (.fork (leaf 100617059360903) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4227369)) (leaf 663578176264681548157429039108)) (.fork (leaf 56187573) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 66528305913909)) (leaf 136905641074869)) (.fork (leaf 1228113899115955198964373258352) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 55974555)) (leaf 827006209981051255601953816590)) (.fork (leaf 130303739125805) (leaf 4235779))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4522395)) (leaf 911196409186092209084383756336)) (.fork (leaf 631) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1084509830141125496230477217846)) (leaf 4292939)) (.fork (leaf 95115071037453) (leaf 926053502972490749277473914934))) (.fork (.fork (.fork (leaf 450892194535) (leaf 737863646672391243276268879882)) (leaf 4243739)) (.fork (leaf 665) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 134702859460661)) (leaf 911196408632676376074215096368)) (.fork (leaf 44535388905489) (leaf 53401953))) (.fork (.fork (.fork (leaf 4407727) (leaf 46173003905)) (leaf 136903762026697)) (.fork (leaf 56908557) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 469148033815)) (leaf 62128917192777)) (.fork (leaf 53823291506) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 4440533) (leaf 931005867666333557036501762104)) (leaf 4309291)) (.fork (leaf 1119166712108040132263515553860) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 135805324288227)) (leaf 141304358772929)) (.fork (.fork (leaf 132503030849709) (leaf 657)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750395921)) (leaf 99513654485013)) (.fork (leaf 136904298930329) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 114912455614661)) (leaf 58006419)) (.fork (leaf 57662313) (leaf 133))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 69827109511223)) (leaf 4301323)) (.fork (leaf 140204713140347) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 708149458509379421723259224078)) (leaf 4391267)) (.fork (leaf 767577834835412069279418597398) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4260137) (leaf 4342101)) (leaf 1143928535577245169356555534414)) (.fork (leaf 1188499817268455153417153937504) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4211019)) (leaf 1158785629363639204299945443412)) (.fork (leaf 35737416622125) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 49796268086) (leaf 118207768879239)) (leaf 55827081)) (.fork (leaf 35737953558581) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 27 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 85214097530899)) (leaf 645)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4456849)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 53598585) (leaf 40134926082057)) (leaf 4571537)) (.fork (leaf 4424133) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66528037642341)) (leaf 4456961)) (.fork (leaf 58384725) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47380054034)) (leaf 851768033450220264447797690392)) (.fork (leaf 85214231748619) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 50064736314)) (leaf 53332690001951)) (.fork (leaf 42686259806) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 68726792429613)) (leaf 470758843163)) (.fork (leaf 99517816021045) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1178586625400023222798062420060)) (leaf 140200686117039)) (.fork (leaf 4211071) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 1105924)) (leaf 57731139264581)) (.fork (leaf 54532587) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 136904298930391)) (leaf 58186665)) (.fork (.fork (leaf 56548065) (leaf 585)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4571575)) (leaf 42336097181701)) (.fork (leaf 4325697) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 57990033)) (leaf 639)) (.fork (leaf 64328477483107) (leaf 478410187567))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 18144022454287)) (leaf 41877512257)) (.fork (leaf 593) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 133605898084451)) (leaf 4227413)) (.fork (leaf 141304224751841) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4325757) (leaf 53025075)) (leaf 139105067180253)) (.fork (leaf 85214097530891) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4440571)) (leaf 53330676293649)) (.fork (leaf 443643552467) (leaf 437737251523))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4276569)) (leaf 68725718491165)) (.fork (leaf 80823433846787) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 441898509007)) (leaf 68725718556749)) (.fork (leaf 4243837) (leaf 55777923))) (.fork (.fork (.fork (leaf 4292893) (leaf 64328745918563)) (leaf 70926889394241)) (.fork (leaf 68727597867061) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4489713)) (leaf 46843117578)) (.fork (leaf 1079557465668652625655670014100) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58384705)) (leaf 54335955)) (.fork (leaf 141302345244833) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 109411541508227)) (leaf 70926620958785)) (.fork (leaf 4473239) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4325659) (leaf 140204310323383)) (leaf 463241732871)) (.fork (leaf 46734143692805) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 16084304263614980227)) (leaf 85214231765019)) (.fork (leaf 31339638497305) (leaf 4456929))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 53332287348761)) (leaf 4325717)) (.fork (leaf 4571527) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1158785629216065251710269030484)) (leaf 39033266823171)) (.fork (.fork (leaf 4424177) (leaf 106115288703129)) (leaf 5021748))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 2163392811492445440261135065858036871672676356)) (leaf 926053502972486242928262037558)) (.fork (leaf 53332555767837) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1163730740281207899548793618518)) (leaf 136905775440087)) (.fork (leaf 136905641205941) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 66524279119897)) (leaf 54680061)) (.fork (leaf 130) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 762606125262424593148619816980)) (leaf 464718308107)) (.fork (leaf 42334217707533) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384737)) (leaf 69823350956087)) (.fork (leaf 18143888236565) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 107212249784323)) (leaf 130304007577645)) (.fork (leaf 131403384741935) (leaf 4456897))) (.fork (.fork (.fork (leaf 4571585) (leaf 4473285)) (leaf 15976151900248694787)) (.fork (leaf 52883652708) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 48934106603545)) (leaf 136905372803303)) (.fork (.fork (leaf 4489697) (leaf 55531042086981)) (leaf 4342113))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 139104664461493)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 48932092846089)) (leaf 106114751766673)) (.fork (leaf 4243795) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4440523) (leaf 4571583)) (leaf 57269049)) (.fork (leaf 4432411) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 139105067032699)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 62125695688749)) (leaf 4260129)) (.fork (leaf 1030033819615609698666218127392) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 625)) (leaf 4473241)) (.fork (leaf 4489725) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 132507057823917)) (leaf 4489627)) (.fork (leaf 792339658304644129070137081888) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332555735117)) (leaf 4407759)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 473711993635)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 15971647750865510403)) (leaf 30238650343447)) (.fork (leaf 464449839883) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 62127843434573)) (leaf 4407783)) (.fork (leaf 464852542219) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 43756789853) (leaf 99509896421429)) (leaf 55433817)) (.fork (leaf 101716973494325) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 881482221023039860632889884708)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4374829) (leaf 4440501)) (leaf 4440493)) (.fork (leaf 11545476112387) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 58384671)) (leaf 4210999)) (.fork (leaf 45636067449) (leaf 4522489))) (.fork (.fork (.fork (leaf 4325685) (leaf 1228113899115955198962762645616)) (leaf 472369652513)) (.fork (leaf 4243763) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 70925010280481)) (leaf 57645927)) (.fork (leaf 4292909) (leaf 4506087))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4325653)) (leaf 53332287332425)) (.fork (leaf 110511187435657) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 140202833862863)) (leaf 4407743)) (.fork (leaf 50601672770) (leaf 57826173))) (.fork (.fork (.fork (leaf 58384741) (leaf 137997098901595)) (leaf 123709622067353)) (.fork (leaf 123710025212113) (leaf 4292961))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4374837)) (leaf 105015105675311)) (.fork (leaf 96214716899367) (leaf 4243789))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 443777786579)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424129) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 62126769446957)) (leaf 140204578889919)) (.fork (leaf 25840603750407) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4587973) (leaf 127005338427527)) (leaf 58384727)) (.fork (leaf 615) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4260151)) (leaf 68726792233005)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 980510172086854270676569718796)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821)) (leaf 52231030431771)) (.fork (leaf 4374813) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 45099130993)) (leaf 4587989)) (.fork (leaf 4530727) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 57629541)) (leaf 72018749874179)) (.fork (leaf 47830836371463) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 51132727140421)) (leaf 132505178546321)) (.fork (leaf 53205321) (leaf 4440451))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 97318389293101)) (leaf 140204444672231)) (.fork (leaf 931005867408065628105368862776) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 46574649350)) (leaf 51944013910)) (.fork (leaf 68727060930605) (leaf 4424081))) (.fork (.fork (.fork (leaf 4506083) (leaf 633)) (leaf 85221614641283)) (.fork (leaf 68727329169461) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 16084238292916330507)) (leaf 53778831)) (.fork (.fork (leaf 4276601) (leaf 841863304062557166928214392852)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 470893077275) (leaf 99509359386645)) (leaf 599)) (.fork (leaf 128108608643271) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 127008828350631)) (leaf 955748349207967563039883952259)) (.fork (leaf 4276565) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 125909316690019)) (leaf 35737416605713)) (.fork (leaf 458812007165) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 4588003)) (leaf 52822711)) (.fork (leaf 113811198697607) (leaf 4227341))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 106115557138605)) (leaf 67626341195803)) (.fork (leaf 101716972740661) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 67627817787491)) (leaf 985462536780692576485103419406)) (.fork (leaf 127007083520135) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 54499815)) (leaf 990414902064898750246649135120)) (.fork (leaf 72019286728707) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 2698708711537573147103288501221146424141955106)) (leaf 141304358985975)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 109410601984131)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 455724622579) (leaf 649)) (leaf 4456953)) (.fork (leaf 137997098901619) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4489645)) (leaf 114912455172233)) (.fork (leaf 127008828317795) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140203907735783)) (leaf 110510650499207)) (.fork (leaf 138003407855771) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 451026428647)) (leaf 95111849811981)) (.fork (leaf 4210971) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 55450203) (leaf 4260209)) (leaf 455590388467)) (.fork (leaf 458543538941) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 43435608825863)) (leaf 822024830477183337389646970892)) (.fork (leaf 136905775308983) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 57056031) (leaf 99517815234611)) (leaf 99513654550581)) (.fork (leaf 69826572574767) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 926053502751125314043747418166)) (leaf 99509627953173)) (.fork (leaf 51407077454) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4243787) (leaf 990414902064898750246649167888)) (leaf 56138415)) (.fork (leaf 4506031) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 67626072694811)) (leaf 4588001)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 141304224768237)) (leaf 62128917192781)) (.fork (leaf 1059748007188411278803332268172) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 35736342749209)) (leaf 45501833335)) (.fork (leaf 647) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4456857) (leaf 4268551)) (leaf 125909315919971)) (.fork (leaf 55073325) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 4424089)) (leaf 55958169)) (.fork (leaf 4588017) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 70926889590881)) (leaf 68727732084845)) (.fork (leaf 35736342732817) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24bc5e34c23978a177c5e34c21978a1dac5e34c1f978e10fc5e24c1d978a03245e34c1b978a265c5e34c19978a192c5e34c17978a0c245e34c15978a277c5e34c13978a0a141564c11978a1d641564a8f951e2f12607cbc505322f1a606c4491789302e06a8bc4981326945e24c078cae2f12602c3191789300e3f98bc498031f4c15b4bff80222ff61c184e6976f2edc5d989f9006a154c17082f304ea062434d8bba97f71eb45e28ab715662f225e9c8ad0caa14545fa8b6f16da2da42b5843717a62ecc4fc8bb716de2db413a818917e61a6c1968bbb088e0bcc1b9855308ea0a2c0978bfa97a70b8401a83bd05160bcc0978ac1078e2f4c0fc4bfb89c207e25fac88316da2fd25fcc27f0ea62d5c5ad888697ef220c5fac8f303f12fce5d989f915da2ba413a81890d362ee25f8c98917df15944e84bed976221f44f58a7914ee018c1f288cf097626ac3ce83cd11da0ff25f5ca4f04552fa62d3856b086e2b0401a83bd05160bcc0978b6b09c207e25f3c92d0bba0a825f2c95b17ca28cc51a88cf0976020c2374be5976221f4077879d0106233c51c84ba97c72ecc4fc827503121a6c5df4be197b2141405d8be114d20a725f0c641107617b25efc64117b3080c5eec813049e256c5ed8bdd146a28e45ec4bdd97ba0afc38f88130672093c4d58083162212ea5eec0ef08de21f45d88a33119e2c2c58684bb1356182419c871e97b728dc51d8bd993d62ec44678bd78f3a21f25eac2e1077a10da5e9c4e10f452f2e44185a711e61e8c5e54bd18bda29a414e4bcf87fa12ea5e6c17108ea183c2708bcb878e2d940fc4bc984a201925e3c95917852f163038bc38e6e104a5e0c5ed14d20a725dfcb9517322ef62128ae50e912eee5738aeb177310945c98748976f25f45dac90d176727e41aa4bb18d1616025d7c4f70a412eb60c58520975724442904ba9883e14825d3c55b0a412e961e08520974700e42904ba1937e14825cfc2350a412e76290894d03712e6e29082b103712e66290845d03712e5e290886703712e5629081bd03712e4e290838b03712e4629084350f0d2e3e29080bd0f0d2e36290898d0f0d2e2e29086430f0d2e2637a85f8970f017c2fc4b8593ce17e25c1c8af0f0d2e060fd878696ff01043c34b7d93921e1a5bdc66b0f0d2de6197878696ef202c3c34b7592a61e1a5b9c0e70f0d2dc6366878696df1e1c42d845896db1e1c14f845896d71e1c3bd845896d31e1c4d7845896cf1e1c32f845896cb1e1c3fc845896c714840ec80e296c314841cf80e296bf148400b80e296bb148450e80e296b71e1c3c6838696b31e1c232838696af1e1c072838696ab1e1c434838696a725bc2fc4b51860a17e25a7c7e50bf12d3625385f89697082c2fc4b498dce17e25a3c3d50bf12d161df85f8968717e401b82ac968317e44de82ac967f17e419182ac967b17e440182ac967717e426382ac967317e411982ac966f17e438382ac966b11140714b3381c626844324b3181c60c544324b2f81c61e441c34b2d81c6119c1c34b2b81c603a41c34b2981c621c41c34b27870e140c0714b25870e066c0714b23870e24840714b21870e173c0714b1f90f60e1a58ec1db070d2c6e00c83869633287c1c34b1790920e1a58ac387118e0002589c387042a0002588c38707b60002587c38700b60002586c3870d020002585c387068a0002584c49103712c1e08a81b8960b07d40dc4b03938a06e2580c66703712bfe19481b895fb17fc0dc4afb856a06e257cc78b03712bde23181b895eb06e4516852095e706e436a852095e30e040dc4aef8372250c2904aed83720a942904aeb837211442904ae9837226dc2904ae783720c7c2904ae583721ffc2904ae38372205422c4ae18372137422c4adf837205b422c4add837223bc22c4adb881e0ab256cc09105592b5e4b582ac95ab187c1564ad3859e0ab2568c7b105592b3e49d8458959b17ac22c4acb85361162564c77708b12b1e22c84b90f0d2b1622c857f0f0d2b0e1108458958311641348786957f06e40998864957b06e445f8864957706e42b78864957306e41068864956f28341564ab582ee0ab2559c8f705592ac62d782ac955f09741564aad8e560ab2555c40d05592aa64b382ac954f185c1564aa585960ab2551c7ab05592a8615680730bf12a7e156894f0bf12a762fe82ac95370ab415985f895330ab422f85f8952f0ab429185f8952b0ab40df85f895270ab436985f895230ab406d85f8951f10c41564a8d8a1e2192545c0cd10c92a264cd8864950f19444324a858dda2192541c9e310c92a06341886494ff0d1c4324a7d90ca1cc40714a7b8c36219253cc8650f5e038a53bc86501fa038a53ac8650a7a038a539c8650756038a538c8650046038a537c8651402038a536c86506b6038a535c8651056038a534c86509f6038a533c865096a0002532c86502820002531c8650afa0002530c2ad066217e252fc1610559297647282ac94b716641564a59848e0ab252bc71305592956000895510c9294e00082b910c929462038000949f022c0004a4d92c20002525c6110001292600e8000948f1a740004a4586ae0002521c82500012906000889d070d28fe0008555070d28f60008801070d28ee00088d9070d28e6000858f070d28de00083ef070d28d60008071070d28ce0008949070d) (q (ReplayFast.packedGroup 6 0xc6a684cd0910c136d668380089b67120466185ec9adf2ff45114d179582345a5f4cbe91add36c62c582ae9a9f22b45ce856b1a9e10da6d7c74f023d36b61d380b49a9f2e6c6a74dab98a623143114d4f9a9e2b94573874905e63314691c3bd04ea0b826a7cd4f1a4536a66258a2e9b4f122c20d85c310462ef26d2c6e304ad368e39a810097972f2c28a4da185c6001c5784d9f91061452671c56319c536765aa8b570ddd366e65483889b332b0468b83730caa111c28a832d1a9e2f2a6cbcca9145d365650b80be9b272b0c57886590b16070a6c8c50d038d363e268878e9b1b2fd428a4d399a720ada6c5ccbb0e7d36262dc87b5047d35266a488ac9b0f21ac3c9851c9b0b02b42128bb30c55360e03383bb13d936062dc847d016228143864bcd89161d24411841a977f13d413a82e10d6e0ef424582f30836170c4118bbe9adf11d45f185a7078e2d9c6b74d6b9992169c23a83730caa111c28a832d110635ac3934d639952358a688c52d1a212f7e0d98bde9a7734ec00d4bb7976e175a68bcd17179934f669e829697c72f8c3074d7f9a2e13826b2cd65113535f64c78a1705e535ee15b8d798abe1c426bbcb8b171e0c9a6bac3830ab934c635484ad1a6135ce0588833111a1cd44f487f1126a077c0448b97173a35ac21282f3115a1c9c2e1805511060c0428a885106d2195401f87c507c202b42dc84ad08fa354a581ccb30d562c0c0f34d71882e0e9c1f44d6f85e622b41de8d489adb32fc2b84d6b972e2e7421282f3115a170c371848b142e263a69cc3e11a7135a641984289acf13a43da4d658e92208c3a14d6395ba2b840014b2f994e2cba6b0c3830ca5353e5758b97173610943a48d4f1159357e3a1898f113621025ddc4f50836170c4118bba9773122c20d85c310462ee26aecca10de532164a88c849a9b0e0c4b44c5196423142664ccc905e62e54456856b1a9a10926adc7610fa1356616d86b09aaf057403b84e904fa11f43544d23973a348c1794d0d89d211f2642cc55190a20c46864d558f8e1bea6a9c6a91a613546147899c9a9f33142b58d4d8b8610dc24586b69a971b8c3934d49886e15aa678ccf11281351e63988a29a8b0e9c1664d4385b6052403485ba978b32545e24d419956043a5e3c9a313d12f161fc8719178a04dc5e34d3f995607ba69eca211a770b145f1c1711a2f345c1458bb7806a2edc5f182e09a7316e408f847d1a6f1aa43a74d299a5216ea69ac6a907c234ce2dc847c97ef2fdc428803e9a6309f403b4bb5877a2ed40564d2f92621f82696c50d0d0934ae4e18c630cc934a6034886b02921e4c28e844c9a4f11340a480689a4b0e9c0b94d23972e10945eac8ad17662f542b54b2f965e2d6c5b08b8f0381348607a89349a3f2ff41134d1d9282346e39c80d90b0e27ba68cc7a30a29345e09788ac9a2b0e9c1bb4d0d80f62794686870e9a2732e42394d118be22f7e4d882290d2610545ef4d0f93d6233a686c7c70621342e66f86c69a130e0c45d4d07894604b2682c2671a0721ac0e5879310bd340657983f099ff220454b82c299fb31545b483770d8e0c344cc87eb0aae313c5908b25168933ee5f084810e7227bc2c380d9128203ac4354cf999a226aa67bc73910d627bc07585871282036267acb0b097533ce2b28757053933c6075886a99df0e440a388d097b732e447a85e513ad2f3e51e8bcf17b52f061b286730aca26243ab86b117812f0e45a8bc299db2c3c5898be499d724c40e84ce9874e105a673c93107213396286852a99c71e645e14ce18622337e3e381f299bb07cc3e3851e99b7194c1c1801099b30e54251800899af0e0c5114bf194d229ac2f689ab0d622fc266ac9890ac9334e5ec8505090206b2668c9d1049d2f7e0d68895033a2f7a667c42505e62ecc666c2e10779332e6628748999309d417083bd086e15ac4564cc78916170c2124cc593f21a6a5d9cbb303112ed65da80a2998720ec5ef4bd981762f625eec8b917b933063458906978709ac5e14cbf813625ca65ec62905ad32ee3dc847e997304144474cb78a8a07a265ac3b3005532ce50586ac99630d8c41c4caf8a02065a656c91f0b9932ae13f8752995310ac05c4ca7930a18f2652c2f90fb5328e24d812499430f240244c9f939e19c264ec3331019326e26a81629933239c2cd4c9784921c5a64ac3f70101324e29781d499230e6c0094c8f94361af2646c36d1089322e49685dc99130a343b44c87887a031a642c509178d320e0d08bc69903249c5e34c7f8ba62f1a63ec287178d31ee3af8bc698f31a2c2ca4c778d1608f263ac68b07e531ce5e384110bf12d4e5a98bc698e315045e34c6f804e2f1a636ca07178d31ae1b08bc698d320d45e34c6783262f1a632c2bb178d318e5e38795178931865e384691789317e5e38873178931765e381d31789316e5e38397178931665e386bb1789315e5e3836b178931565e387410bf1314e3008bc698a31a2c5074c4f8d1612bc1c34c4d8dbe2f12625c3cf178931260278bc4988f274c5e24c458cea2f12621c33b178931065e2802d05592ade55b8bc4987f2f1435782ac987b261c5e24c3b8c7e2f1261cc2fb178930de3ee8bc4986b12745e24c33824e2f12618c1ff178930be1e58bc4985b2f1c35f8bc498572f1c1b78bc49853211c5e24c27978a142c5e34c25978a) (ReplayFast.packedGroup 6 0x3bd62f08c4e9de721044c74ef183be24d2777c83301613bb6217812a9dd313647744eeb91da3ba61fe8bd69c1732e47054dc9993e37226b9cd731af135566598d54977b32e45de4dfd997237f26c1ccb31b0536ae6478daa9b5332a46d44cab99562282773ccab0ab13b9665480029dc732e44eb4ee199721b8276fccb90cf13b7665c83d29db732fc1074ed99966019a76bccb30695328e65182dc9dab328c2414ed399461efa768cc910d693b3e645893e9d9b322c2f74ecb99162172764caa111993b1e65a86209d8b29842694ec3981e1dca760cca500d93afe65685aa9d7b32b412c4ebb992a048a75ccc9100653ade64a88b29d6b32542b04eb3997a13c2758cca909953abe65e87829d5b32a44034eab99520562754cca9064d3a9e659868e9d4b32cc4104ea3991e0252750ccb309d93a7e65989ec9d3b32ac4434e9b995603e274cccab03c53a5e64f83dc9d2b327c4f24e93993e0862748cc9f00b93a3e64786229d1b327c2bb4a3f947e11b2745ccbd13e53a2664a824a9d0f32540b24e85997e1862741ccb510593a0665e85f49cff32f406f4e7d9922285273dcc9106cd39e66598a089cef323c1764e759966079a739ccb30a8539c665983b09cdf32a40dd4e6d997a0d3a735cca3086539a665c80f29ccf32e42994e65997e2302731ccb30d55398665980289cbf327c2da4e5d99721e8272dcac510ad396664589029caf2bd43e54e5599461d72729cc5500f5394664f86ee9c9f32e40294e4d991606c2725caf513f938e661f8e389c932d7465788ea9c1f2d4c7074e4796be32c43aa4cc39932330a722cab7042d367664f8d9c9b7f327c6df4dc1993237026bbcca91aed2fee64c8bfa9a5732a46954dcf997a373a6ffcc8f1bfd34066208d0099ff32e467f4d6b9b3235aa70ace1507c9390e5a98c6d1c1d390665c833c9b9b2a3c61c8dcc9c7f0574480888c9c7b128c2de4e3b95e631cc0f9855d0f8e0e0c36382e71c1e2cec4514e3999320194136858297d3314c5f44cc5979e159466282db035938de64a87d69a87325424c4bc196a2322c20282c70bdd384e2f38b1516262cd2713ce2706fe1df43fd83eb030606b44bb8bcf0aca29b4539829d1c2617b26bccd1d0e2221ac0fe855f0b2e35e43c9824f0a3a2f042268d430359335e66b88609c6b34146664e33944638c61c187509c5f0ebc13e4e2d91222a946e54e2b899e223437b87349bc3313c1d387ea9a1f328c0844cf58c120afc2378cf5147228d46874cf599ea37826ddc77d0ff60fac6dd4e29804a386e1698bb38302345e10d8d3d9a7a034c1b98d1705c22ecc23a8e1b0b4d389e5fa860310d53446688886a9c4b0dcc2234d1d90d634746694e238d0e388604b8e1f8a7e387627f8c018c762ec25fac15f148329045fa8cc91801386e664832c9483353c5fa4bb1808a1c445f84cfb99f61c442af8b15056d2f865f081ac99f733ec0d64bbb8d6e2eec2454d7999da0ada668ccd11af22ec2668cb13056d2f862408be0976333ec0d64bd797ae2ec26cccae715de366270cce1919a2290451a8e169c3328f470a89aa9c2f27ac5f24e159c2a385c07188fb070d385e70b8865105e038a70bc001122e0e1a70ace151c2e00042e383869c2f21941ae80e29c2b038c0be83869c2700bc3ab4e11997a0aa25e7cced049e2c54589867313a223b45e789aa9c1f32642f44e0d9946152a5f4cca916b62d5409c8c7f100d345e23a8d1717d222b2705cb511916004445d85ef058e014a704c60306fd33265778aed15d23322703cc9511d1381665f872e97b32f6414e4b2596462c942d44bd1991e098a661cc3f020e2a941124dd19ba206b42408cc30bda29a414e4cd3835a12046698cc317a1380e1ef84729b6f2a9461f882907be1e841128db708012f7e0758bde9c0334bc0e84dff8e66316c4b64dfd95a61a8c45585329bf732440264df9957e2ae456a851b09bd37de4e885a09beb061c56a82549be725fc3848a9c9be3018c1f289eb198137be46984c105c6107412f87f7044a01945458a8114f537b62c584c09bd732542ce4de98fe227a26f3c73511193796547822a976b2ed41794de399462d5c5ac82dc97eb169c23a837301a6086c0c082d3004a172c45887d30e9e0adc3548bf508fa14542dc865507c13786077846f10fa233c5198bb09bbf32f440c84871b9d37765608cc99992376e5ea8cca977f2aa4431815118261254115827708e52eee5dd8bbe9bb31c8c1f14dd78abe0912693cd270b75375664f89e5163215da6afc4250e92208c6af4cc586ca1d5c14e4bbd95a60ea40794ccd96a6326442a4bf395de2fcc66682f297df07f42cb4bf199f606b25e0cb3316620d945e08bf111da0a745e7875717de26aa5d9cb9b172e09d45d98cc5177934760758d1c9ba7128c1ca4dd197b2141424081ac97932adc64c8aa5186e11ec5e44dcf88aa31744a24dcb993230fc6e54dcd97d626441114dcb90fe30d42c14d159a2a105a6e4cdbf19b62f9a675c39119d62f9a6e3cc8f149a0bb26aacca916b62d5469589ed1aaa07ca5e1c79917853716471878e9b8709d43154dc196a617a40a188549b7f2d545ab82189b7b0c345148b709b77060c4bb4d3587062182600c32d1a7a086c0c082d3004a172c4588c010e9e2f4c69a4bd597262e642128bd505e536e61f18db78e46))) (q (q (ReplayFast.packedGroup 6 0x2ae455d8e750dba39ca825ca6f1f9a2f6281ac1fd1af6165c6949034a07f40fc667504994de2f6481d8a751f8a33cc5e78d371ab2411e2cb8d28a073349c69b9038a08b2ca45958bd0a0872bb457490419b86361481fcb9319952c4681d8a7714ea29bc58882891f8a33cc6fb4b11a07629d4537903c9bef37dc588865b0ce605a2588cb0d16222f9281ecfc517b940ee7048dbaa073165c6c3503782de2a6c478503594de3312819cfcf19e540c653c8a771c2a33061118cc0a05f2bb457484f5177140b68168a751ab140b65378bd8a05733e470b4ee980c612ec46789ab0cb60a0c3ef86db1dd133064f58063198132165628b8519093bae03184bb119e26ac1e68eeaa053018c25d88cf0cb6012c7745027987e32641da858297b72e1c5a58bda9cb7304c391800b1cb52a4654887230be626ca812ca530e46011c76250239826162c5128e5aa04330542c586e90cf9351e57981471302351a764c4a306263b2280fcc1501ae230c33e501d982a18cc02b867ca037304c2c986c91cb5406660a859307ae19f280bcaf30f8e12346a3501597221f1c3b280c2a027304c0e48e5aa023304c1bc8e5aa01f304c0db8e5aa01b3054108867ca0172a4415189b29d87298c49b8ec2a013294c3378ec4a00f2bcc0528d46a00b2bcc3188d469bbf109c40d8dde9bf31cf452e8df8a0072cac64682f4a0032cac646811c9fff2cac64686389ffb2e3465d85c09b172e346c54beb951e2faa7fdcc9b10d9357655f8d5c9ff32b7c65d86b29fef2ae465788429feb2b7c65d85069fe730fc64c86f89fe330fc64c80649fdf30fc64c83e69fdb30fc64c82249fd730fc64c85829fd3324c2a44fe799322d4c28c4fe599322d4c49c4fe3992e087a7f0ccb116be0a027efccb116be10b27eecc89164613ba7edccaf16ba09327eccb5d195e1c6a650cb5919422d8c1484ca7994e299c4dc4fd780c612ec46786731dd53146530889318a131e664d8b5518f131d664d8b5518e931de64d8b5518ed2f5e4f588cf12b62f5a729cac5028e23847294fd5958a0e0c1218e529fa72b143e3870f1ca53f4656283f51ca52fd643581cb17ea180c3684bdf90d62f7c0e54e0990d62fd47044d59835a35642f64db39b6606b26ddcdbb03593f3e0d682db06c93f360d684810a093f2e14e87790ba212825eec29d0ef21d5c5ee4fc9853a17440954d9585e636543e84d239a460bca7e3c2f306d20c025f1c3c7007e1e8c4284e25878e0cb45f18e249a230f1c01f8be30d85346668c83c69a4334841e34e21865a133c71089a300c134ee196803f1a76111a6d7c32d08ea38925e3cbc70659388e71183170659359e0ae823f1a2e359a70ec15d047e387448081009c3f387c132815c9a1b057468b8d0c97672ecc312823e9b4708fc6d18e1c9c370adc3868e1b075e36ba714c2b700ee38a448c811e9baf0adc3c78dd71a2134de15b8d37023d3f1601785ec9f87109405685c30f8935966b284249b87370c0564d3d9a7a15ec2674fc18dee133a717c70d00ee386c7174bb18e1a01dc5d88a0508513efe3868a0501613006600835f0e1935a603b8d69176136964568da503f12ede45687d1176e15aa6a5cd4b11593ef6456805501113eee47981f89aff35fc0fc4fb9807e11d43614d8f807e220c4284a419482363a561c72313522b0a54ec7230b222a727dbc72308013ed639180509f671c8c3fe4c298b160e746144fb18b1608ba7d7c58b13b53eb62c580789f57162c19a4fa98b1602825cfc147100a2e7a5b8c1470a522dc27d3c1470c913e960a38a309f47051c4fa4fa1894618dc08d4f9f8946073c5b84c4f89461db46274f9d894621327cdc4a300793e66251833e9f2f128c37e4c65870601f46324f958706032c6274f93870609827c8c383138d3e3e1c1827a9f1b035c43b8c289f17035c0ab8a9c9c8b035c1878e449f13035c4d64f8781ae19827c2c0d7043934064b884cd1a013e0e4b884e49f0325c41294f7f92e219727bec97106392cd62938513166928fe29383fb147d3dee29381a5189d3de629389a69eef149c3e14f758a4e06427b9c52712353dc629389d89c970e9c00f8e4a9edf0e9c24b811a9edb0e9c3b88b349ed70e9c3cd8a3e9ed30e9c0cc4f67874e12da72bc63305d6395a7b2c6330fea2b0a7b1c63306e2212a53dc63304be29ea7b0c63300613d7e31988ca9ebb18cc3c04f5b8c66135a7acc6330a712bc62c9838d15e13d5e2c9801518513d562c985b314f53d4e2c9823b1a013d462c988c91c893d3e2c987889e9b164c1534f4b8b2619da7a4c593027d3d1e3bc828305f93d163bc842f09413d0e3bc898917b933d64d5865b079a05a26fbc9ab0cb637dc67a4f418f8e236c5cf4f3f8f8e003c5b84f3d8f8e255c6324f3b8f8e0a5459a4f398f8e193c6274f378f8e204279ac7c708c13cce3e381a69e631f1c3344f2f84f2395a796c0a91cad3cae2108e569e5320246804f2791ba3402792c15b1a013c8e3858d009e431b646804f1f83862bc278ec52515e13c6e2258ac29e33075c6144f17864230a278ac23715393c4e2628a9c9e23235c4254f0f82763912786c7ed1c893c2e2ba8e449e1316347224f0782f629ea782c155173d3c0e1928b9e9e0313245cf4eff815e046a77ec86f16e12d1644f8b449df706a459a4ef98bce2cd277bc9331669) (ReplayFast.packedGroup 6 0x3842888ce091b762f4c1f08d33195a2f3c5b78b151626361c84c85970512068c0fe8ef721fe3bbc6a88de7178e434c4b1808d1aa644445da5127a24e2a945e151279a9238246dd8bbb13762f3c8938caf22463fc47f78c21183e3c8454d8adb1e12338c67988911f89449e6a48d4f1992449c1be9129177626ec7778de7178e434c29d8c331fe144a60fe85971b0e349c884512796de35246918ae5199638246dd8bbb1376353c5e983e1195a2f3c58a8b5b16262d548939129177626ec29d8c331fe144a686985d522123db487f8d2707860fa461a8d871a563fc42cb8cbf03fa3b6477782011bce38fc4138fc0a24f353c6648bc71bce3bbc0fe85971b0e349c88451258bb64462891cd491c1236ec5dd8d4f19922f3c29d91231c1236ec5e983e11a6626ec5e791091a4e361c2cb81fd1f7e44646798fc51c5a2f0a891d1091a4e361c2cb81fd1dde379c5e39117a1a6442e2ea90fea23732b485e90b7179e2dbc5ad8b551b1a417c32a8d7d07c234cc88d8d8d0caa0f84699910b16ba41248848bc71a4e379c77781fd0b2e361a88dd0c106fa17540d190492212349c88d8e09213236ec87f8d87186a165c0fe8eef1bce2f1c5af8b971736369c4dd911f1996331c88e8ff1197e008476c8dc30b0a1bec6a88cdf1a5638fc3d38ca721da0eb488b51218876312c790511f986a38e488ecaa51785445e5b790bd216e445c6be511ba212349c32a83e11a6641245ae8bc71bce3bbc0fe85971b0d44666018a5f1e11445e7f88e391996348c66381e51ab544562478eaca2272b6c7904e9b917a26441114a8d95563fc2888c3ad21d9442e88581fd1dde379c6c6865507c234cc5b790bd216e417c6be9049178e2e5c5cd8da7221607f47778de71b1a19541f08d3320922f1c7048dbb17362e5c5af910716de42f485b905f1afa32b45e78b5b16aa2c3c8888cf31f8a2a3488581fd1dde379c6c6865507c234cc8248bc71c1236ec5e7911119e63f144dd8b6f20be2e6c5cb91091a4e42f485b8d7d15ca3ffc144909921ea43dc5e14a8d9996331c5468a41051243fc07b89fb011a38fc7e08e9b1b852a364dd8b9b172e43d454690f70c8e338a7ffcde71b1a19541f08d3320922f1c7048dbb172e2d7c5b790bd216e417c6be8cad179e2d6c5aa8b0f21fe03dc4fd808d1c7e3f046c28e9b9a56123c1e18f751a8a3a6c5fc82df1ffd444688581fd1dde379c6c6865507c234cc8248bc71c1236ec8838b6f217a42dc82f8d7d179e43e4520828921fe300c87d8fbea1f326ec5cd8b9721ea43e2887cb9b172e44368808d22a217165c8848d871a4d44068808ccea2132f3c8828cd4a20f2f3c66a8d871a4e44166ac8a692105440e6c28dc322032b9466550ff94223f2c7a290fd94d23f1287dca5f13263c2287cd0f91fde3fcc54a8aa5183e3c244c98ce2a1f343d44dd90f921ea251c4dd8a5f13263c247308c27183e2c247f88ccb152e42a466350f999c62a940838ff11996308460f8cc7018a3c2454d8f20a1ef2a944488fee951b43d44a389bb1cc218145468ccb1fde3fcc6638a9718423c8287ac53b06b243ce6658cc6a1e32b5473350ef96da2da486b50ed96ae2d5474b849f1d1943ae0a88ded21ca1fdc7f850e9875a425a873cad50de2344a670cce11d25439627a853b06b22ee2871cd8d16da2da429d83591bba35fc68c50e194b23efa86fcd271f9d292e5258eeaa1bb2c546768b0f205333d451b8a3b147a40a286dcfcf1b0e349a86ccac11afe2f8a86bcac121ab35fc68c50d396da4162868cd33219a29647df50cf9aa2321c6df50cd9a922eec38290c31785432e69390c99dde2fbc6c350c797a60f845f88e1f1c7e414e8298bc6a18b1b9477550c3954e048472c505fa17a2db45b4905ea18342f45b68fbb1b1d42fe55784231ccd42f65f88de91c46379c82950bb96b62d546418eb0a173371c0608222a16f3bc45b68da4a16b2fd4693902c9d372d6c5ab8e9aa1672d9468c50b1a07629d45378fc517b942be6cc8bd50b4d42b666485a6a15727ac0318e151ef542a6323853b1e413b966a48bbb10c62a846678ddd170e2f0c5db8aa90e7a04647014a6794ce298c77250a789d63f9a852cb651afd428e08c9064a1432dac6bf509f94de29d46ac8bd8a13b30ac6368c6921322fd4552909b876a3fb284cca411b0d425e73f8d091c8142565a585e51c9d424e2f28ee2a12320a40f28dda994f35a46f38655178e0f846bc8d331aa53af66cb8ee51d7a114c1a08f5d194d3af66cb8ee508a63af26abcd5917b1345e68b81cd0d96355a847cfcf17b942366be8d4aa11732b475150579896415a844c46b1ce1421e71f8d68a10b181473850839f9e33ca840cad51e2541fe23883ff20f141f66998eef1f7e003471f507b94d629c483ccfc519e541d67e79074a0ef36cc7e68a6917b141d65ee906d1e8541ce7768a111f8a29a47e45071946e28ec837c9eb1fad41b65348d589c4737a47118de720d73bbc6bc50699156403a833c5db1a014196626900ea0c71d9c52f8402a0c30ea47904da789ea369a82fcac120bb3eec690505b998e2bac66550599afe3ee282bcee51b52114c653505599e2346a829ceef206941464dd84f51f12331c6e1802118863ca2827c7cd1d393e067c083d09de7352c817d02f15de2bb45748ef31afa2e545cc8d64a09b)) (q (ReplayFast.packedGroup 6 0x2f4c1f08d33227628445e78b151626420c6798fc91dee3db469390dd1aa207b46c38eb90b2e16dc0fe90cd194a321c50c9142a19b363489d90cca29730dc71c8ff1199600845ea5111a21244448648d26a22344448a59127219d44465b790bd216e35f48848d27225e444488d865507c2452c893914914de44ec5e78eef1bce441c5e390e114822d7486082891ffe43fc8928d80a22307f42cb8d86a237452c893914914de446c6c690ef1a9e35245e983e11a66433c86991091a4e44446c38bb70b2e16fc7df81fca19f068c84c8d272211452e8a590c91a4e44228a5d1492236452c86791091a4e29a4535913b162a33b47e28eed19ea453c0fe85971b0d387e5e38d8722ab379c8aa8596a29f19541f08d331dde379c87090c112163efa867d14b16de42f485b8d7d224e45245348a6b14de446c6528cad22762fc45e78b1516b62d5467691091f8a349c776912f19ea295c867914f1482441a867c1fd1af237145e389291bce43fc6018f09195e1ecc65390cf114a300469587671c3d455677781fca29736346a7914914d2446c89d91091a4e361c2cb81fd1f8a452c8aa514d921645328aaceed21b9449e89390c91a4e4422893d12703fa165c8848d871a4d449e8a48a6f224e446c8aa90cb2182065432a83e11a662dbc85e90b71afa3bbc6f38bc7172e2e6c6d389bb223e307c88e8ff0a23f43ec7df50cba24e43846f390cb22114556893865507c234cc8aa8b6f217a42dc6be914914de442c8848d27225e361c4dd859703fa3bbc6f38bc7172e2e6c88f8ccb198e44947df5127a2aa452488d8b6f1b1a35248938bbb1a462f5454d89bb1996442c8698195016e44a460f8cc3178544a687d8f0919c62a54894510ba276442c5e75155a292455488d915903fa165c8848d871a4d456e6f38c00a1bf3bb46c390dea2b319541f08b6f14d229ac5378cad22762c546768eef1bce2f1c5af910f1f8a3bb467a87b3194e454e6998fbf1dde329485e90b7030e042c6ad8d8916ae2d542f28de304e235846438e92a2af354c0fe5155a2aa36346a78bd307c234cc8a48a6d14d229ac88d8ca5195a44ec5ab8b1516262d546768fc51dee3bb46a88cf5226e354c6438e92a2ab07f42cb8d871a4e44228a8cd49177626ec5b78d2314d62f3c58a8ced1dda3d1467a8c03186a2ac452b8f091fe238e457d8ddaa293446c5e790831a4e4524864915122aa363432a83e11a66412488d9149179e420c69390c922a245548ab9149179e420c69390c922a2068c5209152a2af43048ab88fd22aa3634653865507c22dbc85e90b7179e420c69390c91afa32b489d8a1116b62d548838bc714822d745cd8d79221e0a247778fcb1ffe03dc0468ae51c7e36046658d2b0b7e370c0898d5b18de0d0c63f8fa5075a39fa8abcde71dde07f42cb8d86a2ab2f3c8418d27219233246a78d491b0e2f4c88890990b2e0f845db81a303fa34cc7778de7178e434c2df8fbea2a72f3c8418d871a4d45468a88bcf2106349c5b790bd216e35f489789bb227633cc88d8fc522a644ec5e78cf31f8a2dbc8418d27217a42dc6be912f137628448a485d51f9638b45e15153a182065487b8bc2a2a344ec5089149179e420c693911b194a32b45ab8b1516262d546648d4f1b0e449c5e9859715360f840fe8fcb1a663bbc2ea81291bce3bdc5e38d5121a63a4c47e8d52a193417c87790e11bce43228a7ceef1bce19541f08d33194a0eec8248bc716ba2d7c76c8585219e3efc1398ca6a29b2f4c1f08d331f7d452e5e983e11a6632946568b1516263bdc8678d5304e63efa8a4d13b14223f245e78cf321ba44ec89e8fc4a28f20a48a2c1e521e5450e6df8d52a2472dbc85e90b7224635f486e8ab114961c148978d27221145066318e7ea27f44ec5088fc9179e33cc7e2913d94e629c458a8b0f04120c0c77550e19992353c5e350cd9a9e2f4c1f08d331f8a4384866513b9c1236ea89ccbc71bcd44de2b686450445446e88d9109179e389c7048dbb142244dc7048dbb16de42f485b911b224635f4693912f0e0a29a47e28eed21ba292c5538bc2a26f33cc7e48fc521ba29c41048303044544d65e78b15161e24a47e290ff14e229cc862c7e3218944ce2f28ed4a26313e41d488892081445e3788e68a25f42f485b8bbb205e35246c38d8d0b2e07f47778de7178e2e5c5cd8da6a2472bbc82f90ef1a9e2f1c6f38eef03fa165c6c38d272211292e52b8a6d14d62c545878e590606292a88dd11b1992353c89190ef178e379c77781fd0b2e361c6939108a247446c6a48e091b76353c5e983e11a662eec4318cc9195a2f3c5b78b151626348c8918bd5199644246938d870b2e07f47778de7178e44bc88d8cc91a9e448c8848d271b0e165c0fe8eef1bce2f1c7048dbb179e2a6c88b911b1992353c6a48b6f2246348c5ea8ccb2212349c6c3859703fa3bbc6f38bc7177626ec871912b178544be84c91110512068c5db8ef721fe434c6a889631aa643b45e18fbf196a0f7c554912d95aa344a895caa52253041c7f74a9b9a922dbc6918bd519962eec4dd8c351c722a945e1512396de446c6a48d231a9e33245728ccb224e448c6939108a24738246dd8bd307c232b45e78b6f162a2c4c6c390990b2e0a240d181fd1df643fc7778fa51bce2f1c86980f713f6023471f8fc1176a31fc44c8c6f0c2a) (ReplayFast.packedGroup 6 0x3b3c23b8fe495372a6c5e0911c95372d4465c8be716860cf288ecb431dc5447e56a8d8d1a922eec4318b6d16d22aa46bf8d19115631148078e671cba213c1ef8f211bb9432e6238ad50876453e3518f209b5324f46d44ced9b1a35245dd89bb154a22446198fea96b32eb47524c899b1a2edc5e18aa915aa35245dd886316da2da439e8c891afe346408c81af1c06403c57b8ddc95632f0c6c68d4f17a60f846998d491776218c5b68b691dde354c6c486f11afe452468c4e718efe2d443f483371b9136065a89133013e06146728ecea22344446c0913b142239c47e4876321b939c66c690ef21a644446c3859703fa353c5e983e11a6635245dd8863227628445e78b6f16ae2db45aa8b6919e63f247e590dd1ce232fc5588bb715aa2ad40c38e67191232d46438d531afe1fa474b8d19062222ac5da82c904b63d02738ca591b1a39c45db818716b136066c68d4f17a60f846998d870b2e3efc0fe4a97952e348a59acd8d1a9e2c545898b349fff316c707514995a204646894b09968e383a54bc40b09c64402558cd8d1a922eec4dd8b6f21de348c4ee881921322ed4558914a9fe717143518dda991336346a48bbb10c62db45b48e67023243525accd8d1a922eec382913b1786430c7e24e7194b236346c3859703fa3bbc6a78bd307c234cc6a48bbb0e0a2c545898bc3154e39c45ac8e5904e6321c6a987e91b7e2cd42204b5996962a9c6c68d870b2e07f47778d49177626ec6a78bd307c2456c5ab8b591912244c3e487d51b12179476a8185121236446978e431dc642645508c3f1fd630747894e71954e329437f8e590faa3622895c49521a944465e78d272105414e6c88e0ea217361c2cb81fd1dde379c5e38b97173643ca862c7971b113ae66c3859703fa3bbc6f38bc7172e2e6c88d506b818a2b4c79050cf89f20ea46ed515ba2b6433c5368a6b1d35433e86791091a4e41ac8ad90cf1d72442469390c5220e2dbc85e90b7219235f488591552182414c89789bb21f6307c7f88aa5178541ae32a83e11a66361c2cb8fbf03f9368e6d18d8920d5414e5378d870b2e07f47778de7178e2e5c82950cfa2b636346a78d4917a62eec1f08d33219e444460190fb2256361c2cb8fbf03f944ae6939108a223433c6c68d4f17a60f846998d491776251c4dd8b6f21de348c8ad8eb9222244246938d870b2e07f4862909921c644ac7388fbf137643ec6138c1f1fe23fcc54b8b092152376a862d13b179e0a2487f50cf9b1a353c5e983e11a6635245dd89bb04622dbc8778d2322b629b45348a6b1d7244445e78cd521a6442c8678d59180630d46938bc31b8e361c55282230b2e38e452d81fd19963c247df85db17a9456e5e78eb922b6441c89d8cf31f8a284414490c51f95446e27c83a921e5454e04781750686440a862ca7314e23a6a891ca7314e204c40608222a2b72f3c89d8cf31f8a456c5528bc2a2b72f3c8418bc31a4e2dbc85e90b7219235f489789bb112230cc7f55053973643d270fd10f1c3d368e32a83e117e2368c6c49052a29b05147bf86271cf2398c30286471b4144ce5ab8b59013e44ca89fcaa5186a3fc275cceb9227e29bc8a6915b14de19541f08d331bce2f1c7df8d78a2b73bbc6bc8bc722b544fe89a913f21b9449e60587671e113ae675c8a6d14d229ac8a6913b179e33547e28d591dda349c86e9155224e3ae45348bcf19aa356489d8fc51dda43745368a6b229a448c86282731a4e43248aa890b218216dc8a981fd0b2e361a862d0c521fd449e88391271216430449490c521fd449e5348bcf19aa35646938b6f217a42dc8648d7d225e1c1489d8fc51dda2ab45255143822643367d28e7ea2a729bc653865507c22dbc7778de7178e2d7c8879152998b12a46cb4eb9a29a44d486e8eb904e6042c4858ca50caa0f84699913b14222f3c5ab8b1516262d546629155218233cc8248fc5194e29c45398c87218a3f2c2db8e9308821fbc67490cd1dde35e459a4cc59a4e3312866c65507c22d5c5ac8de71b122f1c5af8ed30d22328a75cceb91dde07f42cb8d87179e349c8414eb9a29a44d486e8a59227642f485b8bcf16de379c8708eb920be349c6be912f0e0a33cc7e290c317853ae68418bcea20f29048835155a1c245546c35135a27628447e4514da29a44d45348d8d1a9e2f4c1f08d33179e33546ac8d271b0e165c7df81fca2a336242428d52a29b453465291351b1a353c5e983e11a922eec877913b179e2dbc58a8b1322a24374485810b030e434c5db8eb912520eec77b8efb21fe341c88c9125195e1d9c6678bdb170e351c6418e1c9d733ae484c8d2722114546534913b1f8a3bb2868cc0321f5453689a914d226a29a489d90dd1f8a3bb28a6ca691b1a35245dd870522763f147768a4b154e2f0a89ad13521a636346a7913b14222f3c8848cf31f92349c86e8d870b2e07f48a68d8d2212349c6c3859703fa44ec7e28d4f17a60f848684e339c663ad2862cb15161e431289aceb9227628445e7910919e63f2469390dd226a4262895c0c513262f54671912b19953ae664c8d8d1a9e2f4c1f08d3321de44ec5e78cd5162a2c4c75c8a6b14d229b47e28d591dee3db477691511a4e35440f6912321ba361c73d8ca50b2e16dc0fe91371aa6321c6df4eb9993236346a78b1516263ae47b681ed1cf53ae664c8d8d1a9e)))) (q (q (ReplayFast.packedGroup 6 0x35245dd81511a9e2f4c1f08bf1179e371484c81fd1a4e3bbc7e78e3f1e8a31fc5f48c710272044c7d28e7f196a33b65518beaa1bf3a846c68de321722edc7748d4f17a60f846998d4917760e148778b6f1a46456c5e78b6d16d2420c6938d872132165c0fe8eef21be329420c854d1aa636248a58bb5223e30ec5ea8d7f1996346448a82f1188a3acc6568ced166a110286fcd8d21de2f3c8418d271b0e165c0fe8eef1d4242646f190b9176e3ba45a88d4f17a60f845b78d491a462eec8ad90df1b1a353c5898b151bc642e45db8ee916a2456c7508bcf2106349c84c8c6f1c1e3cec36350df976a447c5ea8ccf19962e1c86f8caf095238fc6418d47200e044c6c88fff2175452e5a88c6f1c1e002471e9132a1bf378c48a8d8d179e33cc6a48bbb128e44ec73086051f892ac6622900e9d43378c5b790ef1b1a35246918bbb154a438c750911d020e30846658bd50c8e444a774cd8d1bc642e45db8d4f17a60f846a48bbb22b644ec5088ee921f6264c8938c0f183e300c88e8ab121be3d1c2cb8a4118da07f47778e3f22962d3c6854ab19bc636346a48bbb0e0a2ac48ac4ee99b1a378c6a48bbb0e0a44ec5088bcf19e63f2486e8a591216430c7e24d0b9a16383a8a5cde31b1a353c5e983e11a6635245dd894716de43bc6918b5b16aa2fa45da911f17aa333c6658c831d5a32b44628b030832354a558c90b21b944766f18d8d1a922eec4dd8aa521c63fc285ccd8d1a922eec4318b6f21de348c5b68b690b7e433c5548ad51cd2399c1ef8d7f199634645ea8acb0c8e3c82750cde31b1a35245dd89bb21c63fba8aecfc51dd9447e3238adb13fe447a888d1111a45447e6218f20a29f310c8a74ff396de43bc6c68d491a463fcc88f512999ca12fa865d0dd04e645626f1d0d31b1a353c5e983e11a662dbc8778d491a462fc45e18de3197e2a5c8658dc503fa3efc6ed8bb7223e44445da4de39b1a353c5e983e11a66378c7df81fd0b2e361c6939108a2230b2412d91009bb7376c6914de39bc62d245e1911121a636346a48bbb1a9e2f4c1f08b6f21de348c8ad912722522edc8ae8ea121722cd488e8bc31552434c652822d01ba2ac40fe85971b0e349c884511da23a2d0c8a58d8d1a9243bc5b786eb1dd22ed466786a3223d452e71f8eef03fa165c6c38d2722113a866c68d49177644448948bb715aa449c52f90d31a9e2f4c1f0915b1d4236348948bb717862aa46f190d3194a08b406e8ab103fa165c6c38d2722113a8659a848f097e3a846578f09184e303c8a58caf1b1a35245dd90ef16de2d6c5aa88791d5a333c63f8f210d462ed28a5ce3f1dde07f42cb8d871a4e44228aecbc3155226ec612909117aa3fbc0838ccaa25336346a48bbb2222449c6f18b491786434c8ad877f225245746c68d49177644448938bc321a626ec6a78bd307c22dbc8778d23179e2a94612914b17aa2ed466586eb061638e471f8c351dde411c7a2515da1722cd488e82ff16863b8c3d282c71fca00246e98c871d9944a68698de30efe36346a48bbb2222449c5a48bc31a9e2f4c1f0915b179e2dbc89490d31bc61dfc8888a5f178636346a48bbb13762dbc8778d2322b62a94612914b17aa333c5da8ccb170e31ec71c8c1f1e1232bc8ae5129a2522cd488e84bf05fe2d0c7508ee322be32bc14991191e063d1443c8a4a9dd300ec6419006a17332b48888a6d14d6434c6c68d4f17a60f846998d49177608c48778bf1179e2dbc84c8dc51a4e07f47e78eef1c7e1bac10983d9176a3d146a98c3d180642e2823c1fd208e3f3a525cfcf1c7e349c7778bef97de361a894d0991a4e44228aecea11a8e23426f1cd8d1a9e2f4c1f08d331bc63efc0fe85971b0e349c8844de3978644445348d8d1a922eec382913b1bc645745e1911121a636348948a4b225232b46c68d49177644448938a6d14d6434c6a78bd307c234cc11890ef227628445b78b15161e437c2cb81fd1dde38fc375821307b22ed47a38d53180630f43b18ee8949743745538a4b166a2f6a6f1cbb71bc63f147764de3a1ba061c8ac4a4b9a922eec89387051a9e2f4c1f090dd1496042c1398d891c3a0f646b44bdb85fe06146c68d4f16de17945ed8de3116e3c0a894cb4b225236346a48bbb22224574869915b22762f3c8b08b35097e457c7508caf223243fa8b0d0991a4e44228afcd8d1a9e456c58a8b131c863cec363515da22232946c68d4917761c145e19159227629a47e28eec9dd3371c0608ee8a24f297c8935159a1ba2a9c52551299b1a35245b790ef177626ec6918bc3154a44446128bd5199630cc71c4c2594be2f0c5528ab71376176c56d8f09184a307c78981111fd5292e52590dca223434c8778d8d16de35245e791112106349c8948a972132432c5e151299b1a2f3c8418d271b0e165c0fe8d4f17a60f8469991291f7d376e47a89652201432e65f8d8d1a922eec4dd8b6f21de348c552914b1fde2ed408382c9199544a66c69129176e43bc5e790831a4e361c2cb81fd1dde353c5e983e11a662dbc6a48d2317762f0c6448d5301ba2cd42208ced095a0f645da8e3f223e432c2e28dda99db321c6df51298efe2d445e790831a4e456c5e19129179e33cc5e1913b19da3f12894d099166a0bfc88e8b431dc639043d28fe50012374c6438bc0a23b36346a78b1516263bdc77d8dd319ce) (q (ReplayFast.packedGroup 6 0x2f0c8c5918c9b3b378c6ce8e9b066e3f2a6cecbc314962d348ad8dbf17ce3b346568b43058e39e465f8ee296073f146798a6b14da264c87d9119182e307c60490ff044631b458180091aa212946f183371b3a32d46764b039a4e198c0a88b4d22fa33348a98c9704ce447c5fa910b1316284c703516d94d22f0c6938ee9128e05445259171169a2dbc85e90b71afa456c89d8a11179e45f465f9153223e442c3028e7922e632b40468de31f9631b419b8ccd1b7e11dc2208ce51d9935565b78ee92212349c70f91550caa0f846999049179e44ec8c08863128e115c8b890bd216e35f45b68b691786355456a8eb922d935566ad8589089e368c6f18d550d8e462c8c68fc519e6264c52f8b0322162b6c20181af1f7634826aacee922e2113c6f19181128e292c5a68b6f217a42dc6be915b22762f3c6aa8a69128e292c8b88b4d16de42f485b8d7d1dd2456c89d8a11179e16242278da31bc60af48918fcb1c8632fc8bb91529aab3f146798993223243fc6aa8e42a31b3ba469389470f0a2dbc85e90b71afa29c453982bd1cea191c885915911be10e4111518b99be19541f08b5b16aa32b429b918b16ba35e46959188a3172c545898f3aa31338fc777518798823c4a8c2cbf5223b319c88e516d955242f45b68b691cd2399c3788fbb1b4634841f681191bc5460677491091a4e45548608b6f1c3e218c5259171169a42f485b8d7d22b62c545898bc322fe356c56a9149230646043638d91097e45b479d5183955242f45b68b69197e19ec20584e31cce440c455905ca303292c8ad90bd16da2da47078c2b177e3eec690514997862aa485e8b6d16d203741168de31b461bc48a4905ca2ff2f0c884815122e2292c8ad877f13ba45f43638d91097e2c4c58a915b0efe292c4ee916d1e7545f66938b4d1fca383c13384770f4a30ac5fa8923154637946438cb51c033b347008edea2b302cc38a813d1cd545c677490fd22e2456486e890b227145ee5a78e0f1b8205d46d35159a2b23ba489c517989f20ea46d04d55997e454c3098e629b4719541f08da2a2ef184c73c5159a1fa437452c8b6f217a42dc6be8bc321fa437489d8bcf2212349c897870522b2430c83c50cb89f20f7c73451738c26245473c51719dd243f486e9171179e33548b990c122aa349c89e8d58a26b102c2718da6a2e32dbc85e90b71afa45c48978d27221136d66da8e40a2e72dbc85e90b71afa43f486e9173194a1c147749139178619541f0915b22762f3c66a913514d2449c7e28d591dda432c6f1917716ba2d7c6bc8d551ddd45de6938a6f1dd22f1c6f38eef03fa165c6c35135a26a437489a913b179e33cc89e8fc4a2e744bc8b950fda2763bb487e9134a2eb35440044d559aaa38fa8b9cbcf19aa349c89e8d58a2e31c147749139178644ec5e79159226a437452c90c31f8a33ca8b7cab9157e09528aecc1d18363c4a8acd13b14d245748ac4a4b9dd2292c89c516d96ba2d7c76b51398caa0f846998fbf1af244e2525ca4b2192349c884516b94be2a947f88fef1842307c0838e451e1636848b4cadb1e513c367bf8f0ca0cf176c52f8c21183e419c7865167892a4172525cb6f217a42dc6be8a4b225e349c88451658ece302c7a8516392ca23d46d3516192ca23d48794e9396ae2d547494e1f97e6387a5edcd2d091d292e5b790bd216e35f45e18ee9220e4424693865507c234cc8248bcf227626ec5258fc519e630948a5910a9497441c55289bb112230cc7f54bb989ea07944148bb8a27319541f08d3317e23efc6009035227142a656d90a89aab0f646aa515f89ea2acc7f88e3903ca2ee270ec1e510523682749c7e91d25378e32a83e11a662fc46a99035194d414656d9050a07f348c1ac853b207d452e5558c331c713ba66c68b6f21de3524774914b208e2edc6f18cbf1d422ed470e8ce31552353c5e983e11a662eec4318d23179e2db45b48fbf03fa165c6c38d272106342c5ea8ccb07be35fc68c8ad111563972685cc4320d5411e6918175011e440288ec267199938766c68d4916de43bc774914b1bc642f485b8d7d1c3a2eec0ba911d22a538765db90b917853a8669186150b5a440288ed11f199d452e6c68d4f17a60f84699914b19c644747df81fca297452c7508bc2a297426469391089dd33ba45e150078f2e332a876c2bd1cc12c167e490dca1bf3f943d28ee2a2a334cc8a88eee97df2fbc6934ee99dd236346a78bd307c234cc7df81fd0b2e361c6939108a23b2fc46e28c3322393ba66f18d8d1a922eec5b790ef1a46456c85c8bb71dd23a8486f8a6b14da43ec8938c27181e307c6048c0304462c1465284190a9a43b46c68d4f17a60f845ab8b55200e452c6c48e1d1c2635a46b083ad208d43b65da911f17aa333c6658915170e2d446c68d4917760e146a78bd307c22d6c5aa8b35030a123c17f91331c82387465a8c831d6632b47564b05a1be378c6c68d49177643ec60f8c27132642e45db8ee9070a251c6a78bd307c22dbc8778d23160a437c5368a6b1bc636346a48bbb21f630241118c03183e449c75090b9176e3ba45a88d4f22b62c54589900718de383c79d86c6960b2ed488f8bd5199e332c5c389151606398465686130f2e2c147458cb5166a2d4422082ff21da39046858d68a08f15cc7464d0b8b1236227ffcb87217731ec80b50079b1a) (ReplayFast.packedGroup 6 0xbbc7b54b0595ba2b8c78b50dd9f9a2f6286ccfeb22771b747f65071a0e233e26fbd0711bed412e67b904a99db19541f08d3318023efc6f38d79178e412c68d8d7b19e140ee81d8a1114de3f2a5adcc5316b545b68b68ced22724604648913b179e2dbc58a8b131b1a43bc6a78d49221243fc77d8d2719ce43648778d8d1a924604648913b14222dbc5348fc921ba11c43cf8b04a1b33f147768cf321ba1c841ff8b04a17b42f45b68b6921b12c1684c90d3152e2d1c721516da30244ec5e7916d230244ec5088a690a622c128b6cfc51dda33cc30590dc99db33b48c086b92276284486e8eed1f8a29a47e44ceda2762f3c87f8bc319da43f486e8a5922da44ec85e90b716de44dc6f18bdb19da44dc6f190fd21ba45b48c0913b179e44f48aa8bf11f8a45bc5a58bf122763f148c08c9122b6441c63689dd1c1e00246a88c871d2545be860872119e544f687e90dd179e33546938d5921fa44f25edcbdb2192387c6be91551ab644bc56a818708ae218c8b7906117864604648879f08e243048838c8723062d1c74991751c8541867e29061030e2dbc85e90b7219235f48978ad510c645545e191811922456c8838b472306390c0048d51190e3a4a5edcd272211456e8c08bcf07fe33ca5f8d0fd227944de87e90dd227644da676d13b179e43fc5e18ced154e29646c68d4f17a60f846998d49177643bc5b78d2322da46046488bcf19aa2fc4676913b04e6456c7e28b6d16d22f6c6bf8d1897e32fc48c0913b179e455c5a58d8d1a9e3524877918119222dbc58a8b131bb6448c6368e0f1e761b1a891d18122762f3c891909908e23f141ff8cf2a2472f3c66a8d271f9e3564776913ca2af434c3cf87211f8a33ca5f8cbb71fe62b5485c8187176a434c8888c7117e235646938d870b2e07f46a98f4721322d1c70780091aa2321c7494f4790c626ec5e190911cd20ba40c6915d1fd933b689d8a1121ba3bb47e28a691f9145de31a90d4a2db45b489d8a11179e45dc6c68d4f17a60f846999181227628445e78ced1e8e33b45a58d8d1a9e35245b790ef2302324458a8b1322ae448c8238e431e761b1a8abd13b142243747768fc514d23f227a3cf471e8a43747e78fc51a4e1e7c6c390d322ae165a8bbd177194a32245b790ef1b1a35245e18bb72172434c7f98bb522222aa456a8d4f17a60f846998bbb10c6348c8c08c91179e33545ab8b55061631c48c78bf11ab2349c6c3859703fa3bbc6a989f11b121bc46898e69190e32d48488e972132414c220518fa276284486e8eed1f8a29a47e451779e8e3d1486e913d1f8945b687e90dd17862964652913b217a42dc5e78cd516de45b46f1917721fa44f28bbcfc51ab2349c8648e1f1afa4554897845722ee349c8aa9181179e26d4860872119e545de6ad8ad522de41846938b6f217a42dc8648d7d225e218c8aa8bc3154e32944f88da30de2292c6895061a0c243028b6d13b226f456c7e28bcf19e629ac5369136a0a72d1c8294bf198e246046488b1516262fc45a38e0f1e761b1a5f8d18108e242646939108a24736346a78bd307c234cc8c08bcf19aa448c6c68d4f17a60f84699918117e21e7c23890d322ae3712891cd591a4e361c84c859709b607f486989b51aa5455e4da915699db44ec5088bcf19da36348778d491696353c8c08c9116de2c545899123208e390c79d86c6a24744ec8918fcf1f8a349c8b69098a2473bb486e8ca516da2da45ed8d7f1a3133b67a38f4521ba456c7e2518d94a2397a6cec7cf1d372b64807516da2762844534918108e23f2486e518995b610ec201515b94e6456a5edca591b1a35245dd845723022f3c56c81af08062a0c6794b5ba30232445ad8b5504263a3c5ed8d2aa2b729c489b5171897e3b5a8c0d1812192349c8844a4ba17a2db45b49166a29332948a4511995b241928bfd0bd16da2da431a905c9dd342f485b8d491ab61dfc8605181a3023ba489c518196de42f485b8d7d1dd244ec5e791812212349c8aa912f22fe430440b91191dd246048848d2722aa45fc860854d1b4610646f18b6f1c3e42f485b85bf1ab6205c6be912f0caa0f846999049179e44ec6528a4b22e2456c58a8b1318da0cdc8c48e3d2265462640e80091b5646248b88337149631b45b790bd216e35f48978947169a3ba432a83e122b6390c65f9153223e361c8858597210a07f465688851dde36fc71f916d088146267e28ef719e635e48939188a23343fc88c8cf31f8a29c45398e9aa2db34b46d5517f96de42f485b91091a4e3ba470f9181194a292c8b88b4d22b644ec5e7917f1ab61cf444b8de31b462c0c87f916d1f8a33cc5358a6d1d3545b65398a711d352c0e19b87e91b7e1104672809f1d9945fe5b790bd216e35f48848d2722fe44ba675cb4d1c860cdc675518196de42f485b8d7d230244bc69391089aab046482e518196de42f485b8d7d1dd219541f08d33230241248848d2722aa387c6aa8d5b1786418656a8863217a2db45b48aa92196442c32390611f7631246904d559aaa3ba432a83e11a6641248848bcf227646040a8917116de42f485b8d7d1496456c5e18b031aaa3ba4884865507c234cc8248bcf227646044a39171142229c45348a7322da00246e98d071aa238f48998da3057a367477491711aaa460432a83e11a664124884916d001238f48998da30d8e))) (q (q (ReplayFast.packedGroup 6 0xd0c3cb8fc3110a3a725bacdc5236e2dd47a884bd22d53c2e4c98a6f19220a247a88f0b1b8a12f48e9916a9eff19541f08d331a6e165c6c38d27132241d28eed1dd1dde379c8cf8f7f178542fe56a873d217d467e6f48aef233e2f1a7bfc65507c234cc8248f7f23a247747778de70caa0f846998d370b2e468c63291cd2396379c5e38b5f16ba2d248948439194d472e8ee8eef1bce2f1c5ec865507c234cc69b85971b0e349c6ac8b9d1bd23bc47de8fc7172e369c8e691a318ca3dfc8e8919d19da46448e591cd23ba3bbc6f38bc723222f6432a83e11a6634dc2cb8d871a4e35648d18c651efe47446768c6d1dde379c5e38b9d172e2d8c5af871d0caa315c54e89230f761ef45518b4d18da3bbc6f38de91de23ef47e38da70e3a297427a83e11b4a475c367801103a233a45fe8ce71b56390c6668e3f20fa32fc1d287a50952343c6c4854d057a43b45438f811b2a0d0c7da8d651f8604f44c58bc51f563cb2876c0b30f7643b40818f6317e207148f04a9d8872329a8e5cdc5236e2dd487b831b1f6e22446f38bc71bd23bc47de8b9d0caa472c6ca8a9d089e10e46534a9d8f7a2d240a2871d1bce0f848eb86cf002233a45fe91b11b121534059914d17e232b46ff51298e3a1fa489451b196c62d7c8d84e9d89ea12a47da8e731aca3f0c081813d1316395a7dacadb2312312c7da8f249f032b5437884031f0239a26d2caa31afa352c6f38de91de23ef4652844f07da36546c48ad50de245e48dc84951a422d946d2517991a63e1c8bc85a31cd13dfe32a83e11a6634dc2cb8d871a4e264483a512981ba3a7c89491d6a3a347747778de70caa0f846998d370b2e468c63291d11785319632a83e11a6641245e38b311666478e8388be4a3a347747778de7233a37a4778865507c234cc69b8597239a474414490490baa37145ec8bc723222e5c5ce919f1b4e361c6938fbd1ab23f1c5ba91e30caa0f846998d371bce46741448dc5192243dc18d8fb7028a41245e38de91de23ef45ce8d7d1a962a946768c651b2a3dfc4fb8da4a3c710e465351d18caa0f846998d370b2e361c693899120e9472e5528ad50b7e472c1748e68a113191c8b44f7f889e19541f08d331a6e379c8ce82891b8a324487b8f7f0c4e41245e38b6316be1c743de8ced2112113c32a83e11a6634dc6f3919d0512371464890f7063605144489049178e2e745cb8b6116be2d745528c3f0baa1c743de8b4919da32b48e88ce51a5a39345a191e3195a327c6488de71bd233b452e8c110caa0f8474e8fc1121e38fc6428d211b7a2b6489b8a9d0f922fc28f1c207078604d48f18fc1121e38fc6298ea918ba31fc8458edb212636228e8ccad089e1754144871d0f7a2d246f383e1091e1cb48e88cad193e379c1f086cf0022074474e8fc1121e38fc6298c851d522dc462e8c6118be31643a582ef1f2147467268b4323a2265417f848f193e314c6428ea91dfa31fc2218edb1dc5474671f890f23a142268a6854d102e362484481171f823b4c0c291e393961f3451f51e19f821f347b551d99b1e47648464c6595aa16fc73384951ec92dd61ac853b1ac93e467c88d611d2239445ba80ff18c92dd611c8b7518e9477e56a85bf1cd1422e0a2854d1ec64534646908aa1db153487651dd9af641527b1c0b3057a3d8a8edc5bf1ccd47665b58bf6a3af1ef476651cda39a475c8e68a6d0caa0f846998d370b2e468c1818df6a3af455c77791a71bcd47560b387e91bfd47368e68eef1bce469c51a865507c234cc69b859723460c0c6fb51d386b214ec6d051d19f82272c82751cf88d6243c73a51cd9af641528e5cc3f14ba304456a87ad1be612f47f74aa7954e22442388feaa39335ec8c751c79af6463a664ccc91a9e2f1c6f38eef22ae35ec82a51c595b63c4a5e8cc6917a137066368dc0a38732b43268d97188e440a8e0d1991376332c8488cc2a0b72b9c82d51bf98e2440c0c791bd804243ca5e8c66d17a1430e23890c2a0bb0bc482e4d93954e369c43186972236399c67f8ad315a20f7c6c951b9986246e28ddcaed15d245828dcc9231bc946de12882c11aad46d623883ff1aad46ce3cf87211ea946c62f28d0ea35f110c7274bf1991a272c7b1846b1f81467e5cd8b971abf2b9c5758d5f233d315e5a38cd31a36340c682911d1ade288c62b8e3117e1467e7788ac11b4a352c8cf51ad81e2021483c51ab9f8a25746794fdf8b2e34a483a519197362e5c6d390279bd2363c5ce90e11a9635f45edcac117b544ee1da913b204d3a767b48d4513961f3474e91911d322eb47ef51a998ae3a8a597cb2f1d51469e32a83e11a6646945e38b311666385c83891a31a6e165a838d071147a33e28d2d02d1a4e361c69b8596a34733548d18a691b0e349c6ac51a39b0e349c81951a19a52420a8cfcb651a41467667b8cd2a33704446f9513793ee44da8cccbbb1a91465e6a88e96a32b0a247658dd318da00246665193998e00846e14eeb894a10e477550159bfe2c7c74851239af6448c7a1515794d235ec8ab4bf18cda2fc26b7cb4718da099c3368ccd1ade2f4260acc152029464608b826f1ed5415682a90dca0a733dc86e518f99aa448e82a8fcca2af33dc6d9518393d63baa830cc5304263a3a8adc18f179945be617902697e30d4c71b513d9f0e130a5edcd8f0b4e3eec5b28be2a26f) (ReplayFast.packedGroup 6 0x2b04846503994da40e48194f0999e234dc6e251d99f7234442d38495176d3a1e3dd8e869a2334447dc8c2596ca35fa8b8cce522e13c2e6348bde9dc73b8c6f28cbf014e3fb2824c6f123bd41e6160825120f1448656d9120a2532a3c0a88ad522ce332678981f11bc93ef656d8af72035456e27a91931b862e4c8ad4ced9fce1e9476f50078a9a251c65f900722a535565e188631ab62b5439e8d551552380c7338ccb1f76331c6908af7035e403a803d11f1cf2401c6635145956638e48a28ff0985f30d44dd8aa51c5a3f14679895d224a38e487951ab90fe46aa84dcc2f21353af66b18ebc9beb29646fa519d8f52369a8c8d191233a19541f08d33173646945e3513b985e44ea6e0cb471b8133de67b8f42a323379c77791571af64152719d11d18ce38ca8e4c43b20ad37ae5458dea9a3f37fc68f8e9e9c7738ec7554bff82ea356a786cf0d1fd5475606e91d517fe475a8d3c6a71cfd33de67b8fcc9d772e345c88ebaa33b46748d38de71dde334467d8e17239241c2632cadb15f6100a8d1c2411cd5477656c8f129eff2a948b7507d938237928ced19d178546f68818c371fe238e48de519d8caa0f84699919d1af641f47bf91dd0caa0f846998d370b2e468c63291910e3a46746bd8eef1bd233b47de86631992169c5a49129233a37a42cb8c11137619541f08d3319220a242ea90491b8a2f1c61f8aa5172e452c6198ccb1fd622447858c09184a43ec5828cc723b144a68248bc716ba2d7c5b08b97173a334c8948d1b1b0e349c7848bdb1e12477432a83e11a6641245e38cd31a36464469b8597234631947bf8b5d16922d7c8948b97233a35ec7778ced1f7a33240068fa3181a00345e38cd31a362d745a48b5f22522e5c3de871d233a37a42cb8c11150e2a2c62b8c0d001a2f1c64f8a5d0556198c32a8c3112463a1c5e28c1915c6405465689e11b2e3f04254843b124a1d6c6658d72a02b054455191b9196a2f1c5ae8b5f22521c7480a8cbb178e2e5c5b0871d0f0a115c32a83e1194a0fb48c48d89204e331c665892522b23f0464e89cb1d3236946ff5027978e2e7432a83e1204d315e681866d18ae2a2c551871d055626ec61f8c3305823fb458291d91b1e470c3de88ff226e3eea8e1cdff0c9a470c881843b031e43ca62bcc6918ae37127d1cf0b156e2a0c7d182ab181a358c1f08d331a6e165c6c38d2720921ef464f871d1bd230cc8db91d91b1e470c78887bd0e3a19b46ff88ff226e3eea788cd0312460ed47888dff11fe44dc7dd4fa39b8a31b4676800d055630346b18aa3178e2d745a48b5f22522e745cb8b61193e1c748ce8d7b1dde19541f08d331a6e165c331815118ae32546188923237232d47d18c1114ba2a8c5e38b9d172e2d2432a83e1192e044416c8ccd1e26332c0048adb1ba6331c81391d69f473c447d18cad13c2365c7e08c191c0e01d47434fa38f7a2d2438e8dff103a0d2447f8dd319ce3e8c7d28fa71a8a44dc8eb8e43209e36f46c5844f16e92f6e71f8c53118a2f6c629871d1cc92f6e6e28c33236e2f6c8ec8d8f221e352c5e88b49103a05fc6e98cdf23ae34ac652844f12a2356c5f18ad5177d2f465e88dab1bfe340c6388c8d1396248c1da9103178a1d6c7e0507d8872354a788c2ab1ac6323c3318c8d13963a1c5e28fc118321d6c75e890f1b2d3696696872ca04f36948134f09a3ba19541f08d3320922f1c8c88d370b2e468c6328f7f16ba2d245af9129172e2d84676871d233a35ec7778de914ba3ef44dd8cc9148a3c248ee865507c234cc8248bc723223dfc69b8597234631948ce8fbd137633b48938f0b1e223714636865507c234cc69b919d1af61c746768a45148e2a8c5ae8b4916be44a45ce8b9716c2327c77785970556198c0a88c57192a30c449191b90f7632d483e8cad13c23f040e28bc51d0e2b7c492875b1832332c6cb84a9087635ca784ce3f18a623147848aa316ba2d245af9129173a2e5c5b0871d0b2e26ec0a88f111b8a31b462b8d6f23721eec65a907c9e133c2c87d8f0917b647642ed8cc71996452c6e28e6598da36ac40e817f0692374c66f8ce71f4e475c7e38e43089e3992788caa3186622447f5507d8f7a2d2438e90150f7a2d2438e83e1089e0fb46c480b320fa32344e58f1100fe3f0283ecdff069223fc6738fa31f4a3e9c6a291371c86413c6de8d8b16e94056766801117fa358480a4b759cca31f47574f0b97b234a46ac51918caa0f846998d370b2e468c51a83031bed467e6818d1a9eff19541f08d331a6e165c6c38d27132241d288bcad51552445a769c3ed1da53f1e2b98c7f1d5147766f38eef1af6455c82a4fbd9f7a19541f08d331a6e165c8ee8fc71efe467c6f38eef22ad3dfe7bf8bc29f8f455c7778de7234631927ded1a71bce3bbc6688cfb23923bc68388e16a39b30cc5464f7f9efe477432a83e11a6634dc67691cd22ae29bc7778de7178e2d7c5ae8b491de217548948439194d3bc65378eef1bce2f1c5ce8e231de23ef47e38b970b2e361c6938a691b66346c6788c0914ba46444c98f0b16ea3bbc6f38bc723222e745cb8b6316be1c7432a83e118da315c63687bd1692388c7788fbd1f8e369c777871d14ba13d46998aa30872354c6d291d70d9e00440e88ce917fa339c6d58e43199a38fc83e8cbf192e1e946878d890a9a3e047da8d951aca)) (q (ReplayFast.packedGroup 6 0x2ccc5988d27226e3f5c67c909d1c2d428e85b8d4f2322475c5e18b9d199a443c6ad8d731abe2ccc59890a30b2e361c69391371fae33e484e8e16a1472b446af8d371c3638a4686893d214545be85b8d4f2322475c5ce8ccd221e356c5688bc31ae635f46af8b9b172e2ccc598911b222e165c6c38d27226e3f5c67c8e17213b2b44554886302a2125472e827705d23794521915ca22f42dc5cb8b9b173a353c8c88ccd1afa446c5e18aa91abe218c69b8e1b1a1a16fc89090cb21e5475e6a78bcb23213a7e06e8b5f16ba2ccc5988e9f0b0a374c627859f23ad451e5cd8b97228d3bc65af8b5d034630646778ea6a28742dc5ce8d4f232233346be8b9b172e440c5e58d45a16e2e746a79191199a443c6ad8bc3155235f46af886317362e5c6098ad1188a363c4558d4522862f0c5548d5f10c62ccc5988c410d463c8472e884f05d2386c7898597150a29248d08ef0a287331c6658d6d8b8a360e1ef8e5c9a8b22ac5688aa91abe218c5cd8b971c0637f48794b17998e17146654ecf9d9e2c5c5f34b779c222ddc73f4d739ae62b146a28b6116ba2ccc5988d832322353c2d38d6d216e35146b98ac5228605fc5ce8d4f232233346be8d7917362e5c5998b31222e42744528c4f13d645bc5988b33213a2294627843913d545be71783931da6440c637916f1fbd35b67dc8d451ae62b148a184ab0df605fc5158b4913d635b44f58fdf0baa31c438e90609adb3f7c5cd8b9716be2d742ea8c850e3a3a9c830877f18da35b26c1cc4f1bc222941958d82a2df0a24629871d1d1d42766a28d73158a2d845ae8b33166234ac63b81f71ef627ac21c90b71a9e2ccc5988d73158a35145ae8b611a5631dc0fb8f7b13d6326c5ce9191199a35f46bc8b9b172e38bc769910318fe3aa46298fde9da7357c62282f11d35450e5b08b5d1e62337c6c1cc771a5536960d78e9aa22f42dc6b98d45173a353c8c88ccd1afa357c5cd8b97222e38a470d81af1b4a42dc6a78b9d232233346be91171a8a38a46cf8fbb221e2e6c5cb8b6116ba2ccc5988c7f1b0632fc87a911b2132356c6938427226e3f5c67c8e17018241d46298c7122863aa26c1d0b718fe353c6a28b9d232233346be91171c52386c20c8bc31abe26ec5b08b5d16662cc46c19099154a33847698c53213a3aa4452848f189e34b438e8e8f1d463244336916f17e9360e85b8d4f1a8a2e748c88ccd1afa445c7148b331662349c89b8fd719f210e470b4da5a20631146ce51179786357c4dd8d1d17362e5c2cb8dc51b0e43d45528d27236e30cc7f84d739a9e2f2c8c85069a16e2e746a79191199a35f48a98d5f17362e5c7148e1b0c26401a84ad095013e081c67491b0a07b2d34144871d1d9943e627e8c711cfd3b4e7048d5f137641d469390991da643e487b903c9da738241288ed299c305ac89f4ed3858240f27efc439132238a47ef51bd9abe26ec5cd8b972379321638e85d523ad46f655291bca04f357c4dd8b9b172e30cc8a24d45a322357c4dd8d4f0b4e2e6c5cb8b6116be2d7464f8d45204e03746428d4f2322367c7dd90b701ba353c69b91911b3e169c5ce8b9b172e2d8c5af8b5d16ca3464560908d221e369c4dd8863204e167c1778ed3216e353c8c88d9f1f762b045ce910f188a167c6708c9b1c362d243de8ad91d3641a465a8d5b1d22110c22080cf19ca34bc6b94ed3a2062f0c70d85c90f7a3a443f78d5119d216147698ed9176632fc40c91171ab532162cf8c85216e167c06e8b9d1a9e33346be8d9f1abe26ec68e8b5f16ba3eec1778ce1193636947488b4908823544672858523ae360c76c8c911b8a32fc8e64c859a3225446428d2b114a044c66f8d511f4e1bec6ea8d83193a3b626a2d0b7173a353c8c88ccd1afa443c6af88630b4e35e45cd8b971f72351465283ed089e2f0c6ad911b15523a645688e67219639a45658ccb0de2331c5d98f210c8e3efa74ccd4f179535168c88d4f0b4e367c6af8b9d17362e5c5b08b5d16662cc46a290b70b3e46446a785a71b3e2e745cd8b971d32326c4a88d1916921ef4560908d1f76443c17789f71b4a3a442208311019e3dc46728f7719be34bc7d291d71c9a2cdc5a191af16c22d7463f8fc718b6314c73f8eaf1da21dd48e151afa206363c8d78d5a9a8b3ce46278ef5062215a428f88a51a56326c4a88d1916e22d248468da51e22440c63f8fc718b63abc5c08c871d2133365608bca9e2342dc5ce8ac1221e357c6228d8f1ab6110c7278aa105e2403a89bd10519a9357e6f490b7173a2e6c5cb8da71abe35f28e1cb7d0b51363e5688c4520d1369685b8b9d1582443c5cd8b97196a17243a591031ab63114568900e9d3346446cf8d4f19c20bbc7dd4c9d8d4e35b288bc897222d409e70480dd16be2d745998b311e722f9437d90711d3e360c76c8cd51922175465f90ff178644fc52090992342349c8364d739c9a2d0c7274ce196c22d746708d2aa02b2a8c17891b8983331bc33d8e0ea14f2d1c8534df79c3237da62bccd51e12346c7e64fa39b5e35242d34a3d9f722dac6bf504ba2ae35ec82a503599a233ec5f290711af6463a6a5cac1217a34448c84d219bd2367c8c88b691a4142de6f490b72322352c6cf4e239c1241ca6ddca111c1338246dd4de99bd2379c7778e23206a412a7ebca3b146e27ac51e8fd697b7334467d8ef0a11b) (ReplayFast.packedGroup 6 0x2ecc70d8bc317ca41c42b486c71bc22d448a18b9d232233346be8d9f1abe2e6c5cb8c79083234cc6568d5f128e2e6c5cb916f223e331c66587971dce36ec7048419195a357c4a38785027a1e5c7399173132646b48d14ee79dce39ca63cd1031d9e31e409c90ff235a30bc84c906918de33b27e8ce090a9a32b46af894717362e5c8b7911f198e332c3cb8e791ce646b425490ff118a3432773c4a91a1946c604f91b0a05742dc6dd8e091a9e361c2cb8e1b17862cc459990df17ca41c469b8d33228632b45ce9191199a35f46af89470f0a169c5cd8b97194a1dfc22785891f7238a45d9902b216e38246a78d870b2e34dc2c48bb3089e38a48c885a70efe3ee46528e1b17862cc459990df17ca41c479c851f1bc234cc8a18cad173a33346be8d9f1abe251c2fb8b9b172e3b3c63c813911f231fc87f8d3d235a30bc43a82411cf2426473a8cbf18de264c7408cf319763f144298ee6a057440c8b7911f198e332c09e87971ce645cc2548993235a34348d1ccf31f963f140bc80b3234634f263cd1911b3e3b3c1958d4f0b4e343463c902b1a322e1463e8fd0a1bf42dc6a78d870b2e34dc8a18b9d232233346be85a713d6437c652877f089e16247dc8e291766386c5588bcaa1bf437c5e14ab194ba357c060851b178634cc65682ab08ae2e6c5cb8ad922e2100c68689930c8e331c665813d0f2e2ac47048d5f0f0a04e447c8bdd1a7a3f1405991a29563440c3e78ab0a1bf361c2cb8e1b216e27ac8c88d4f0b4e2e746668d7d1abe2e6c5cb90df216e27ac52e91911a9e169c6b98fb91822361c2cb8b9d199a35f465e9095197e454c84c8c33238942568c88d9f1a9e3b3c3de8b51212a2d0c7dd84431dbe0bfc6728e9f0b3e393284ad1911b3e353c69b8ecf13d6450c84a8bb30a9a3f7c5e550dfa206437c6a791911b3e2d947dd50df9a3231141c982f11d3545c61c98c0d095231346cb4fdf94ba357c22b8ad90726100c2548d0d0ae604e47ef4ecf9a9e3b3a6b9d0b713d6353c6c3859722862e748c88ccd1afa2f0c70d8d73095a0c2c7ef4d7393d629746088b5116be2d748de8d73213227748b88ed71686161425f8d071b22437a6b9cb9b172e440c61b91c5031e332c8c951c5954a30fc6af89bb17362e5c6618fed199604448e28cc69d9f109c7dd517196be2d748b88ecea37b32440d191bd2131450e8a18d731a9e46446cf8fbb08862d446bc8b331662386c2cb8d871a4e44dc7eb8cf917ca3b4c717874b089e475c1778e4f1686336a769cb331a4e44dc7eb8b3119f210e470b4d73a28635cc6a791910b4e2ccc5988ed3194a1dfc2278fb923422d9468c8a672056343469b85971b0e349c89b8fd719f210e470b51a1a322353c7dd8d9ea05706bc56c8d5f0c6a4192533cad91abe0aac22b8d7916662cc46a98e291a1a165c62684a9144e299c201906314ba46848154ed3a16e450c6b98b9d1a9e46446668d7d1b3e357c6bc8b9b172e2f2c7dd8ad91da632d43a584272146440a769d1911a9e367c7dd914308863b4c6a791911b3e3eec5e5914316a235cc78890b71c1246446a785a71da63ee45e58ac51b3e3eec8a18b511ae62e746668d7d1abe26ec5cd8b9716662cc48eb8edf1c9e32fc5a18bc31d1a0bbc4548f3917ca37841889071065644dc63a8d271d2a361c19b859721fe34dc8d68ce11a1a2ecc84c80f7200d3a368a18b511ae62ccc5988cdb1e723784188832b18ea3a32788cf1113d640f44f5914316a22e6c5c08b83163e2c7458c8f7113d6450c5a88b9b172e2ce45a18e4d0d9e00440e88dad1a4a3d9c5fe8d2f1f4e16a476f8fdf1bfe0a2476d8fe318e246a27b8ce4f05fe3dcc6968f7119ca3de47268ecd1fbe2cdc14485a91fc631a48d4503da07a2ce45a189f71d3e0bfc0378eff1dbe3f7c3de8b5117361c7472686cf1a4a3d9c7b585a90cda272c7f183431ff940f64f5914316a22e6c72782ff1ee233947bc87bd13ee3f7c38e903d1c9a28fc59b866d1fc616a2788d0b71c1246446a785a71f722e746668d7d1abe251c5998b311e722f942b490711dbe44dc65f8d271b0e165c69b8e291a1a24f420c853709523c44731915320f24262851cc45201e369451390a29d3f1ef44f58ce51c9a1c747ef51a9a3523ada66dc59f0f7a3a4466d8e4ca3af2ccc59891d69da742dc8a18b511da63a7c0d18c911a9e46446cf8fbb17362e5c5ce8ccd1afa42748818bcb15b235cc6af8cd31a362f0c8de8f091a1a289c1789064a3af0bfc45d8f7b1ac2475a769d0b71a9e46445e58b9b172e2e746668d7d22862d446cf8fbb213a440c6b98d7916662cc476990b715b22e746a79191199a35f46af8b9b172e2d7c5ae8d371c52343449e9065196a1f3c77891029da7165c6c38d27226e3f5c67c8e171a2e3b4a84ecb5f16ba109c778c8191db216141138d071a6a3b7c5be8dcea14734346a94cc5981a0034662516f9abe2e6c5cb8915223e43ca662cc47110a33128ebc59f1a3b0bbc7485143a16e450c5ce8d4f232233348878d5b1ae635f46af85a719a6346c68e8b4923ae2b448b78fb9214632fc8a38ef11b8a3c2470d8d0d144e125483250a3a16e38248c88d4f0b4e45bc7dc91d716922f0c5ce8ccd221e356c6b98d5f1376428c74f8c910346175484e8d872132165c89f90f71a6e386c7e28d0d224e2f7284ecbc31abe))))) (q (q (q (ReplayFast.packedGroup 6 0x440c6c989eb1c2e313c83888a5226e349c6c385971a6e2f2c62282f11c36357c5b08b5d1d36326c5138fc69b27450c1818a471bee44dc6938d4f1b0e165c8c88d93179541961338fe699bb31141788393201d364e62282f11b253f1e6958d0c99f333e46a791911f8e2f2a67cd1431c1233e44c890fe9f8f450c5b08b5d18e23f1c85b8e0919ba32fc8a18b9d1a9e4644666910f1abe26ec2d391bd1ab60d0c40c8fb9069a0c0c34a8df7226e349c83290989f8f10e467c91371a4e361c2cb8d371c52364c6268d0d18a63f1c2478d2d18a628dc6af81511c462ccc5988c87060633d45f28ea30cda2f0c5fa8d1d954646e26c9cd5f1d36386a66ed14319ba0c0c6fb4cdda26e349c6c3859719ba382489b8d27132243fc85b8d870b2e31c46a78d93173a4644666910f1a3a356c8de911b1afa357c43181510b4e2d7c5ae8bc31c3646e456a8d4523be2fd472e8fb9234e19b48a381671a3d337621c8e289a3f347c4949098a23742dc6a78d37173a46446668d7d1abe218c2d38b9b172e329488d91911b3e353c5b28fbaa23734645688e671a26446c7dc89f117661bc45e14d1da16e353c6c385971a6e31c45478b9d232233346be8d9f0b4e2e6c5cb8ecf1786386c5a58a5d1a3a32944da8fb919ba31f45c290f90dae00146838d911dba1e947f39099186643d48e24cdd94ba31c46cf8d5f08ae353c2d38b6116ba34641c98ad91f76100c2548d0d18fe314c5bb8cdd1f8d34765a591911b3e3b3c6a78fbb1a3a110c76f507f98fa2e1484b4d1d96662cc417f88bb1ef635840b38d1c9b272a8c5e14de1a16e382489b8d27155a2e746a78ccd221e357c4dd85a7197e378485b8e09197e44dc6938aad173a353c6668d7d0b4e46f46c98fb90cf6426483f90269bc3356c1a1881921323ee4832d0791fe1364e85b8b9d1afa357c4318a7d17362e5c6c950f1a16e2cc45998e1720e244dc693914320522ab44f58b9d1a9e46446668d7d221e357c43185a714fa2e6c5cb8c3118662fd484c90f1216e2ccc5988d4f1e72147c77a8b9d232233348878cb5237a41946ad50f1a1e22cc459989eb1e72147c77a91911b3e2e747679064a1e3356c8d38cbf0cf63ee46c9cd930d2e43c467151a796662cc479c851f1dea2e7486f8b7118fa469a86fc7c10b92373a832c3431cfe373c63e87c116e135c685b8e0917362e5c5ce8d4f232233346be8d712206450c67c91371a4e361c2cb9065205210e486f5065a28633e489b8d271b0e41942cb4cf996662cc47eb8cf91bee0c0c70b50df932238a432690fea053388c5998b3113d640a470b50659c122ccc59887630bb20c0c7148e170c9a43fc8384d71a16e38246569143173a353c8c88ccd1afa357c1c285a71c462ccc5988d71195a41926b8c9eb1c2e41c481491371a4e361c61d85971a6e1d8c2ec90ff1c521fa44628fb91a1a311c6b890df1d6535c65cd8b97122a27fc87950df85e22f2a832d0b7173a353c8c88ccd1afa41945e55143a16e2e746a79191199a35f45cd8b9716662cc48a18cad21be349c89b8fd719f2385c6b891031796419661d8d5f070a2e6c5cb8c4505e23acc7368aff1996331c57c8a47201d35c66a791911796437c8a18d710c6a464459990df1a4e44dc7eb8b3119f2385c8a18d7920ca437c6938de1228541968328b33226e3f5c5988cf91c2e32b46af82ab1a9e169c4c89075061604e47dc91711a1941964c88d530c9a41d26b8cd27166644dc7eb8b3119f2385c6af8d791ae22b641c98439132241d409c864d1aa641946864d71966644dc7eb8b3119f2385c21c8de1966644dc7eb8b3119f2385c6bc899120ea19347175117948e363a6a2d0b715aa2e746a78ccd1afa357c5cd8b9707be2f2c6658393198e312480751bd892a2f2a5b1c1a31c1d477e5cb8b9b22362f0c5548c111abe218c52e85bf23be432c1748ccb1e26310466350dfa16e450c5ce8d4f232233346be910f0b4e2e6c5cb8d870b2e437c6ad8e1b15aa2d8c8de8e291a8a440c2568573222d2d8e85b8b9d1a9e4644666910f21be356c6c385971c362b545e18aa91a6e450c6be8d5f10c6169c5cd8b9716c62d7c5ae8de1197e446c8a38fb92132068c6b890b72322353c2d38b9d199a443c86f8d5b172e2e6c6be911b1f72451c84c81a3197e2d246c385971c3634dc5af8b5d16662cc4652873d112e3b5c7148bb30b0a027c6e98c4f0b3e3b326b8cd13196e1bc45d9822d013e3b5c6b88d0ea22f445c7dc4d459a9e46446a28bcaa37b04645e54de1a16e2e746a79191199a443c6ad8e1b15aa2f0c5548d7d1abe218c2d38b9b172e399c39e85bf179638a47dc8d45095a440a8d8cc4d15a2216408c900e962f1a8c58b502b8d96363a86fd0b71c122cc459990df17ca41c46a78f390e76361c2cb8d371a66450c6568b9d232233346be8d5f128e169c5cd8b971c3640ac8d88bb31bc242dc704902b1a9e361c2cb8e1b17862cc459990df17ca41c479c85690df63bd45a88d3722862e748c88ccd1afa357c4dd8b9b172e2d7c5ae91bd2322367c5ce88191d9e390476f8b8508862dc28ded103237a3b5c65f89dd213230dc6178cc321fe332c1098cc7224234326f0cfb91bc215347e891030ae6193433f8d0d21fe34f425491ad10ea39d26f0d0b71c12353c6c385971c5234dc5998b3121be3ce439d902b2362) (q (ReplayFast.packedGroup 6 0x441c8848d2716de43246be912f02a22da45b68ff322aa459c5578bc3237246125f6d0b7176e417c6c68e1f1a4e442287ed0fd1bc610e42528bed23362f1c6938de71dde07f42cb8d869fe7321c5e983e11a662dbc8778d8d1a92361c2cb81fd1fe63efc8878bb51912434c6a984ad166a11046df5185a302324458a8b1322123db4693837723093e4e643918119222d5c5b68b5516d22f9c6e480111ac23e4c72884b11d8d46ae5b68b69235644ac6f14b5ba3022d6c5e751ad9b0e165c8d681fc96b322ec6838d350b0a2d646e7509798f62e1c84b4daf96da2da417890d4a2ef2db45b49176a33732cc71382229bdf37b43fb814b187e37bc8cd8fec9a9f353c5608daf214244347d151879a9e36bc7d190af230e2eea83ccd4f1f4538267049078a0bb41746f450739c1241ca8b3d1671bd12fde5fb8de89b33353c6d78d990b4e42845508d491776429471281af1dca312431a900ea18f353c8634d3b9a9e195469d90ad1f71356e6a78e2497c72f8c6f450b79ab642da817d02f216d384e6a78e129def353c77b4f6d9a9e3db27e2ce091f893be66a78ef8973f353c5cf4f019a9e3c02782cd4f1e093c0e6a78f029e83353c7a04efb9a9e3bea7e4cdbb1f9138866a78e209e77353c79d4d5f9a9e36ba7e5cdbb1f9535f66be90b6978f353c5e34bd39a9e2f4a713cbcf14d640ca659cbcf14da40ca8d5d17f08462eda8d6cd4f17a60f846998fbe96b709448194bffa16e2eec5ff8da6a0b742dc6be91531ab63a845da5047a08e05d4047905a9d632f3c86d8f44a21f353c5e983e11a662f0c85c8fbe973b2b5472e50ff95ce2bac8204ff39a9e2f4c1f08d3317863fcc7df507ba3022f3c04290329ae3298c5328f169a9f353c6b88d8d227237a46b88d4f16da2da483d91671c12353c6b89181179e43fc85b8de91c122e746a78d7120be443c6ad907b23022f3c5b68bc31d622d6c883907917ed43fe87f91ad235632cc86051ab9c1235c48c091ab179d41ee704907b1ae2389c6a79181179e357c0a88dcd1bd238248a48ca51a9e35c46c6916d23022f3c5b68eb9178629f465c8b5b17ee41e42a691071b4634ac68a91329b9b43fc8d690c11b9a2abc5558cb39966441a83dce091ae241ec5e74b5b9ae245b45a48cb316b6441a53ecde9216e35c48b68b49229232946a78d8d173a417c6be910f230232445b68b691abe29f45cd8b971ab635542df8897194e43045818da29d732a8c5e151499bd2382485b8d4f1ae22e7482f910f23022f3c5b6914917ee46b483c90ff220e3ae46ad8eb11af22a8c5e14d799bd2382485b8b9d1a9e35c482f8d8d179e46045b6914917ee41e488391ad21fe19541f08d7d1abe35e47778b9b172e34ac3638b6119be45bc8818ea91c7e44647dd8d2096c337a470490b7173a353c6b8905f221e3ae46ad8bcf23022db48a48bf7235a43fc8848d8d0caa0f846938d7d22da357c4a38d791dde29f43638cdf16c238fc2549121221635342278589194e368c8c58b5c9a9b37a485b8b9d1a9e35c482f910f1d72356c5b6914917ee12a47048a231a9a002471e8d71179e46048d690ff2212349c6a78d8d0caa45b46af894702a235e47778de716be2f0c89991b91b462fd43cb8e73195a243c7e0804317f13ac685b8de91ae245b45a68b9d1a9e417c6be9181192236345ab8b6d16aa2da453e8cb522fe329c22783371ca2110482e8d9122a6390a88cca27223134ae6b8916d169a442469391811922357c0a88bc3223a46e45fa4b5d8f2e39ca5b0d0b7173a353c6b8905f1afa2d546af838517362e5c5b08b5d17d2314c6958eb1220632b46168c3b1d653ae685b8de91ae22db45b48d4f22922fdc8848d27173a417c6be8d8d1abe218c53e8aaf15aa459c75c8e66a29342dc6f48d71173a353c82f8d7d230232446c6916d16da2da46af886317362e5c5af8b5d229242dc6b88b9d1a9e417c887916d162e42dc6f48d7115562e746a7905f1afa2db45b48d5f10c62b548b391471ccd2c5e6ad8bc316a22d6a8a4d107169a32cc5578ad522ce45247338cbf162e3b5c6779102996742dc6598b9d1a9e35c482f910f23023244884916d1abe05445af8b5d1ab63ba44ee8ed7097e2f0c6c8917c96b72a3c6198aab16b6471485b8e09173a353c6b8905f1afa2f3c6af8b9b172e2f0c61791bf21fd471685b8e09173a353c6b8905f1afa46045e78d5f13763fb45458fc519e6297c8e28bc296b7321c85b8e091ae22f3c6af8b9d1a9e417c6be8b9b172e30bc87f8d8d0caa0f848848d27137635e47778a7d16ba2d6c71f8a9b197e330c890910a953742dc6598d7122da2e746a7905f221e3ba46ad918119222d7c5ae8ed70b0a374c6838a9b17cd3aa65b08b5d18a631fc09c8ea8962f2e6c5cb8b1699df33bc60c514f95a6453a6b8d0b71ae22e746a79191199a35f45cd8b9716662cc46c98d712286291c67c51439c1235c48a18b331662385c814907117962cc45998e1720e244dc6938d870b2e450c8148fc7216e31c45988b331c2e41c489b8d271a9e27ac8a19029155a2e748c88ccd221e357c0a890f11bc2469c5fa91bd16622ccc70b907113d631c48c89143205243c46f091a71e72147c0bf874d1dea367c5ce8ecf1cfe373c6318c7d16e2121c8008c871d4546f66ad91bd23722f0a7e3c5d91c512f2e3b190fe9b27) (ReplayFast.packedGroup 6 0x2d661648b58a12f1ca484b5195969a4652675c28919d5432e55490ca96c72d345b1506795b6419a685c8891a1541ae1d4906aa1372a9484d5047a08e1ada88ecb472239459652f91649fff1ca47ff506f9c3241ba5d5cbd30c9a1ea45cc8bab16762e141498edf0ad222ec79f8d35219d2eae5e98c710c9a1ea45cc90d3175636f45a5907ea19f153c6e74bab8f52081c0da8ee11756373a869c7a9133e153c7708d091b9d2db631a8da4a3332d6476f5105a20a335271bcb2b165a38da612cd5f184a356a86ad19116ce2dac86a50a19abe169c8508ccf1a91363627a902f1ad53db65918dff16563db2877cd9f23232f4c8c850c9944634d473f4bed986e063c6614da9887636a28b6cc371fd9477660991dc97a72f4c8b64b6f830e399a5e9cbd307c22dbc5f68ca5219243bc6c691991a92218c6918bc316da037422783ed21a62edc86790b918023624378912b19fd2db65b68bd307c234cc58a8b0f17623efc0fe85971b0e349c7e78cb31c4e3baa5b6cb6d16d243245ea8ad91afe34625eacbc3154643245b68b6917aa2f4c1f08d33162a2c3c87090c917da36348d58bb70efe434c5e18b6f21de35245e7919908ae32945e983e11a6641ec8649177035e304c8648d8d23322c545878e9b1842308c6248a551bba2d6c86490ef1b1a35245b79199035e3a6c6228bb522322fb43bf90d3179e115c0708ca517a60f848c0891d106e100c72f8a8114ba29448cd8d271b0e24ac70985971aea07f47778e3f17d23f2a5adcb5b21922fb43bf90d30b122f0c6c69199194a2f4c1f08d890f2e04f44a3878502a237940f887451e2639ac72a8a030bc639ca5adceef03fa165c6c38d271f9e389c5ad507b9aa635a40fe85971b0e349c7e7907b22ce3d145da8e131aea2fa471f8a2720c6420a870cbb11f7e07f42cb8d871a4e3f3c6598e271dd52f566bf8d189dd73bb477551ab97862dbc86490ef1b1a3524691919910c62fb46528bd307c22db45b48cb9155246ac5ea90c916da2da45688d7f1a312f566898e671c061bc48678ccb1afe434c5ea8d19045a2bdc6c48d691b4a30025adceed1dd543265f690c916b643846f38eef03fa165c6c38d2722112d6e5ad9107169a2db482f917f1bc6037424f8b5717ed417e82f8b5b16de387c8978aaf194a218c87e83ed1b462f0c8739138a25f2dbc82f8d7d225e349c8844e1fa16e387c693910896ab308c6f94b57a0be46046488bcf16de2d5c5b68b5516d232d452590b71c3e349c82e8fcf20f6416c5da8c6f1e8a383c326919700112d6e22790fca1932fb48648b5b2122430422790fca1832fb48648b5b21222aac6529181179e43045f690c916b6424406e90fca183430485e8bb720662a045b78d491a46466489c8ad51e8d42466c690d321221dfc5db50c997da2f4c1f08d3316de349c8648c33155635f48978151137645546c690911b0e2edc2cb877f089e07f45e190d31aa6438c8bb91b8a2ab2dbc8648d7d225e218c55591551c3e43f406e844f07da430485b8da3178644e43d69048a3733fb40538de497db2f3c5f691b91c423e4c5a88bed23722aac6198c87230232445e78b6f16da39c45a18bc32212382469390c922aa43f46be8bf7225e3a4c0a889bb0882033c6b08ce51a5e382c65a8bc11dc539c67c98bed2372321c87e918119222d445f380111ac22d5c5b68b5516d239c46e48e51195a23144f08cb5218e44e46c08da3209a349c5ad90c1233244646bf8be29c43388481d918110fe3f1281dd03b178e379c77781fd0b2e3ac2710d181179e3d144ae8cf2a09b46045b78b6d219245546be8bf7225e1b74254854d128e413473988751c413e4e8dc8b6f1f2642dc5db905f1c3e349c8844a619f8a33ca7c9d1b921fa2d245f691b9155630cc61f8f9314c237a469391089bd344e45e18b6f16da2da486491551afa44bc8948de8a3732fb46c691b9176e42466c690ef16de352469190911566466443189bb02a230cc7f6912b1bca47045ea8ad31cba260c5e1512b96da2da489551c1956646644dd90911fda218c66591c1160e2e7467151b99b1a35248778bed16de46e48808daf176946e65f68c331b1a46644dd8d4921de2dbc8dc8ff315f243bc6c68d4916de3fcc5728ccf170e31ec5558c33151e2d448cc8151187e2f4c1f08b6d16d22f0c5898d2f1a8e390443c8cb5075a2fac6f281f11afe34647f28a8f1b1a46645298cb31e26349c56c91ac9fcb3f945678c4d1e2638fc5218eef17de466a7f2cb6916da36348cc81511afe34645f58a8f17a60f846998d7104463f9421c8ad917612be6869903f19862f0a8dccb6f21de36346a48bed1b5e2ed27f9caab18662a3c5b790ef1b1a35246919199187e332c5ea8ff3196a46e457c8af7230946e65558d8d233226ec6198fed02a237940538bc2a30b3f9452aca5514a63c4a7f2cd8d23322a3c6b8815117d62db45b48223148e403c6bf8d189fe72d4458982931a5e3b7a6d7cd8d233205446198aab1b5e37944dd8b6d16d22f0c0538d7f1fda3464010818f1bb92fb65f69107190e3fca880cd230f521ca48805167954636348cc815116da2da461d8daf17d635fc8cd8d1919bb2b6466e4ff39626339c5a8918119222dbc7f98ecd178611dc8b38fe496272c545898efaa2cf05d40478b9e9fe72c545898dd31ded2fb65b78bed1692))) (q (q (ReplayFast.packedGroup 6 0x34dc2cb8d871a4e41d26decbd315fa0f846998d370b2e361c6938fcf1dda41fc45e8dbca357291c8c150e197a62bf41f08d331a6e165c6c38d2708e20ffc5ec4bd59a922da62a78da69dd72f4c57e83e11a6634dc2cb8d871a4e2fca713c2c121ed32ce5e98cd119f6471c8f14bb1823234e28cec72923392ffe65c8bbb23a642e40478bfe961f0bc486a50fb9812094487d4b1596d63eea662ccc51c7d30968958c24a16742cc8c8512ba3222ba48594d39a3222eec80c8f3f1a312bbe5e98aef1582361c6128d3899ff3f245ee8cf3117a264470c9182980322f46dec99123052bf65dd902f20f12c1e5e98d331b063c2468d90769b0717543f4833701ba2d346758e4316421b1c5118f3b17fa2cac6ff506d9f9e3d0c8368bdc9e4b29ac5388bd89a7334e42cb4d7d8d6e474c6be505997a63c228cccbd3197e2e545c985c90d4e352486b8d23199613e4414919920b23c946378b631f3e0022792cbd31a92356c1f08d331e12346c83b5059a0b246428ccc5c90d4e35245c98b9521ae348c6658bbb10c62b5465a91990b9235245ca81871e4a2bcc5c98bbb10c62ba465a8d5f1ad6332c6bf8c250e96172456c8da121de17145e18aa91b053c961f08f24a333380c5e14d5b95d22b5c6ad50d7a1ae4642792cd3314b6165c6c38d27220a37da52dcbd31a6d2fce8828df695db2f4c56a8aaf1a26061c62b8df695d31adc5748aed17e62e545cc90f295af1adc6bf8d5f17e62e545cc8a649b4342dc8678bf31abd34a66949104a2bf2f4c6bd918f17b537be5758af521d72eec6d390b89e2b464456a8ad9219e34625eccd5917b1402e8058f14a1a72eec2138d48a33f467c7e64d8d96963b727c3cbd3232205445dd8f3f205e41e41f08d3323a642e46f687f71f0e234c5558c331b1a34dc2cb8d871a4e352478d90d317b641bc8758fb91bde452c8af8ff1179a368485b915b15ae31242138a5b117a41d252dc151177640bc83c83e11a663e1c5d58d530c6a404c0d78fbe9bdf2f4c8c8815117763cfc8758fb921a635248e9902f20f20f846998d370b2e361c69390b91bda1fdc27a91b51bee37bc540895d20ea296c8c88bd321a605445dd91d3205e41e41f08d331a6e165c6c38d271bde257483a8a83236a37dc6488f3f21d63ee47c38f1b1a9242e427a8fb31726331c56b8c491e4a32fc8ad8bb9061642dc5a8877f084e466252dcbcd1b4e296c0a88bbb23a63e1c78d8c33155642e46f680870fee2ee456884951fda2c1c72e4a5ba16e296c5f68dc318e20c2c5a8877f084e425a52dcaab151e054483f8ded029630fc8058a5b1be537be8c88bd321a6054483f8bbb23a640bc83c83e11a6634dc2cb8d871a4e46d46fb8c911e7e43ac7dc8fd71a923f3c6198aab217237b43fb88d314f62a2c43f8fed17ba32fc8ad8bb918e20c2c85b8b510efe109c84b8da72333267c8cc50eb97a605445dd91d3205e41e41f08d331a6e165c6c38d2718662aac85c91b721d5434e5e98cd502a22eec817907907c234cc69b85971b0e349c8418a691ab1464e12d8c7b18e20c2c5bb501997762d946a4507f97a62eec817907907c234cc81c8e189c3b40cc7eb4a5ba322338c0a88bbb15b23cfc68c8b651a9136360a88bbb23a62f0c8c88bd31b1a05445dd902f09ea372c85c8bcd087241e479f83e11a66296c7dc8e1d216e41fc8b1901923260c2c6a4899f0a9e109c6e78bab0dae354c68391c71e1e434c59d8edea03305445dd90b91b1a372c27a8cc7205e28dc51a8c3315562a3c6f687f71f66052c61f8fed2136224480c8f0718123d5c57e8deea3a7464456090b39e7e42cc6a44f0f9a66354c67d877f20e12eae4da8baa9c3b05446c68dcb09ea2eec85c8cc71f0e2ee470e8f1a94b728dc51a8c33155605448178fb321d60b041288f06a0ff2f4c0a88bbb205e363485c907907c234cc69b85971b0e349c6e584f5198e28dc51a8fb31bda41fc70e8afb14b62f4c0a88bbb205e41e41f08d331a6e165c6c38d271bda1fdc716907494b73c1c6048a5b1e1e257483a4e1d95ae28dc51a8c33151e05448178deea0ff3e1c78d50b9a17235f26e5cb93172a2f346be4d8d98662aac6f687f702a22b9471c81071b1a372c1f0907f2322054427a8ded0fee2fb45758bbb15ca42e46be8dc311a640bc6198cc31c3a42dc6638d49084e474c79f8fb918f636341f08cbf087231c41858e7f1a1236f285ccb6b1a9141fe5e98d331a6e165c6c38d2720e9372e51b8a351bda1fdc0a8902f1f66372c4ae8f069b7b2f4c5a58b871a6639044da877f1aa633ec8e39070976f2ba488f8bbb20f12c9e55c8abf09bd29966a7908d95d22bb487950efa1de2dac64c908d15822ed48219078a0af1d9c6058d96993346445b58b651a32356c5f98f3e94c329bc53a8a6097af2d1c5b584431e822e1c0ba8edca0e337dc838830304122f5a6f8cbd31b0e349c8828fd71c3237dc18182091be13e864fb82ef1f4137be5528c991bdd453653a914c9b6f326465c8db6a3932b9c57491c89c672d1c1338e32a3ab175438e91d49ac7358c57490569c072aa465c8e029b3b31140d78d9ca2772a9489d51839c2a460a80fcae3203d40865329020a0332b8c80c500d95c6403280eca65203930565968c1499432c9c6504fbba1de2edc7dd4d49a1de35247dd50cf976e169a79fcd490b4d) (ReplayFast.packedGroup 6 0x361c6938fcf1dda41fc8838d310b463e247358ad515fe2a9461f8c1114ba37cc5528f87186645dc83e8feca20f3c9488391829a632a9457e83e11a6634dc2cb8d871a4e3f3c776907f1a6239ac56a8aa520ce0f7c8bb8e5ca0cf291c57f902f1776474c578917720cd34c679291831f0e441e619917717d5448e57e83e11776474c85c8e6b09ea30b463f8c7b1c7e331c21d8f52a0cf39ac56a8aff1a72312480d4aff897a2eec8e990b915fe42dc5dc8aa520ce22446198feca0cf2bf41f08d3320ce34dc2cb8d871a4e355a52bcbbb23a642e4164825b1b4d2da65dd8b691a912bfe57f919d21a62bf41f08d331a6e165c6c38d2720ce295c4488d5694af30cc52b9067097a2a945dd91d315fa0f846998d370b2e361c6938f3f21723fac7868fed192243947dc91231c5a2a9c8cf910723022fca891cafd07c234cc69b85971b0e349c6ab4aff95fa0f846998d370b2e361c6939067097a2a9478688911aad467e57e83e11a6634dc2cb8c7118d6467a72ac5d517e546061858bbb23a642e45a8877f1caa4602786cbbb23a642e427a8dc322b645b252bd067097a2eec8e990b9213644ec7bf915b14ae2e1c6d38bbb19223cfc7dc8afd07c234cc69b85971b0e349c70e907b1b7a3c3457e83e11a6634dc2cb8d871a4e3f3c5ee4a5797763cfc25e913b1f72474c85c909b22b63dfc1da8afd07c234cc69b85971b0e349c8338e1d0ace203c7c38d1d1246295c83d8dbd1bf62a1c5e28cbb15fe35245e6899f1b1a22ec69a8b691b9e34c48914f0d9caa2fca833cbbb23a642e4833915b177242dc79f90e51f7229ac25e8aa515fa0f846998d370b2e361c6938c331e1a2eec8e990b922b62ee485b90d31e7e43947dc8cbf12ba1a3482f8a7f07fe25746488c3322ad417e6d38c7b170e441c1858c711cfe1b5c5a58d071dba110c6a44f0d9c723fac5e68f0d21a62eac6198aa51f0e029c6f28e5f20ed3c366de906c96d30c2c5dd91d32172464c5b48dce9cab0c2c8698bbb16a21dfc72a5157a1a639ac52f8bbb15fa0f846998d370b2e361c6938bf322ae41d45a8877f1dde3c3472acb591dbe267c6a4506794d612f461f8bbb23a642e473584f52136419c5418a7f1866330c6e58cc7151e407c6248d38a03f45a480f8f8ca0cf2a945dd91d3217239ac27a8ff11fde419c0838dcb198d45ae5dd91d31cd640bc4c9825122d52cbe63790a69e6b3cd466f8b2ea33734e473581af188a466c56c901b0e0237bc61d8f45154639526b6caa91ad92cb656c8b2c9bcf2bf41f08d331e12379a7a2ceb315fe39b2576cbeb230539565dd91d31b9639ac57e83e11a66395483b8d1b1e122fb425e8b2d1a71441e57e83e11a6634dc2cb8d871a4e41b272acbbb23a642e473990b71e7e184c7dc916308f210245c38b4f1caa315c57e83e11c1e1b1c8848e3f1dde10e48af5109990621e480b4c5795fa0f846998d370b2e361c6938c569cab2bf41f08d331a6e165c6c38d2718da41b25aacafd07c234cc69b859718da319c8cf4c57925241d2596cc45160f06bc80d5191988a0e4c80d4a7ba0fe40bc078808514f52fa65dd8be89b6f041c6db4a3d947a464281ccbd32071412e5e9904aa06b2f4c81a4d119a2246428ecd1d923213c265e98f08a38f2f4c8e351a597a646928abcbd322ad448e5e99122a1572f4c8554f7b97a63dea7cacbd31f29386e5e98e1a9f733ee48c84d3797a634da7cfcbd31f3d3bd65e98ef49a3334648c84c4f97a6313a714cbd31c513ce65e98f389af72f4c6bd4dd797a6375a739d19109ea2eec8e990b91b9639cc6e183df1cd62b5479f9167160e46445e984f51776474c85c8dcb1ce6370c54783df1cd62b5457e83e11a663cfc8178cbf165a096c72e8fb912be021c2d185bf22f23e246f28beb198607c462b8d3920de0e4c8118a5d16a92c1e5838bd3151e0f7c7358ad51776474c57e83e11a6634dc2cb8d871a4e3f3c776907f205e16fc865917912be021c6f28beb03e234e48848e54960f3ee45838bd3151e39ac5dd895f010e37b46f28beb03e234e46a49109232642ac0024b079a2639740c3873d17722c1c5858b0d220e2d1c4948c191e761b1a583cbbb23a642e45dc830b1cd62bf41f08d331966354c8cc8b071e8a2bb2883cbd31cd62bf41f08d331bae2bb45838d52a21329745238df31846408a6f3cd1b20ed3d1663d8c6f1cfe3bac0028d9116c5459e5e98afd07c234cc69b85971b0e349c7928dbd179d39ce5e983df1cd62b5457e83e11a6634dc2cb8d871a4e3f3c776907f0b8a39744af80871bda2fac69c8c452036291c72acf25230539ae57e83e11a663efc5e9904aa26b2eec8e991352171305660a8f3c97d317246a44d7597761d2c6a4519fa33e3d0a709cf571d16262c80e519d9776474c8ce90b8a3371f3c69c4e5f97a62bf41f08d331a3633c452b8d531af53c368c88afd07c22eec79f830b02723ee471f8251060e3c328c0d0971b4d295e31a8d38a1ef346c83b4e59811a24546228eb299fb315467e4f8585e234e2596cbbb23a642e430a85ad1b4d33f63638cfd16522cb479e50e197a643845528afd07c234cc69b85971b0e349c7c28f891cb243dc52b8bd896b722ac69c4ddd9f16404a8bbc4951a7141ee5e98afd07c234cc69b85971b0e349c7e78eed20fe0c0c1049182979f2f4c57e83e11a66)) (q (ReplayFast.packedGroup 6 0x39e40a98ebf16b625e473951b381ae07744254e619c3a2bf41f08d331a6e165c6c38d271f9e3bb483f8439152712948c14f599eb225d470e8afd07c234cc69b85971b0e349c7e78eed1cd641fc5498a5d23060bdc52781e0a2d739ac2df8aa915aa38745dd91d315fa0f846998d370b2e361c6938fcf1dda41fc817916b15e2432c1ef860d1eb239848d98a9314be29747aa918312ea2a240cf81e0a3673874817907f1cc246cc73585bf15aa2eec8e9916b15e2432c3068a7b192234e427a90b9198e2aa457f8afd07c234cc69b85971b0e349c7228e73184230ac80d8c9b035e0e4c513915f20da379c7778d531c7e320c4628c531dd62d3419b8e8f02fe0d2466f8ce71d562e8c7214e459cd616fc56a8d391e962b342014e619a7239ac2df8ad5205e2eec8e9916b15e2432c7db82d50b4613d485c8cc71e963d245548e1d20fe398430287971eaa357452f84df1c8a2b3460f8e72a2d739ac56a8f53189234e2872cd7b19e1456e5a68e0e975339fc5d48eae95ff2eec8e990b91cd640bc5528aff22b643948b5831b1f1242248a68f0d233a434c5dd91d32172456c8728aff1c3a2bf41f08d331a6e165c6c38d271cd641fc81784f51f1202647a88f89229a2eec8e990b922b6439457f8e6b205e45a48ad82c1112202648a68f0d233a434c5dd91d3217243946f790850c0a2e1c6568e61194a3cbc83f8aff1e92456c735854d1aba32947868def18f645348ce90d31e9632dc76f8d3911762b6469a8e7f1dc229741c987249e5f3cbc65d8dcf0dae341c5a58e40a2d32bc48b48c491a713d467aa8a5f04a23d448b28c27180630248b4906d22be3b846638af11dde2e1c63d8e3f027239fc36b8d071696390476e8ca50bca431473050899f6e42dc56a85bf2196399c5788d39159642228b5cbbb23a642e48ad90e515fe387483f902f1c4e45ac7aa514d9e1a46748698bbb23a642e48ad90e515fe387457e83e11a6634dc2cb8d871a4e39ac83f902f09ea32bc32388171326331c5788f55170e31ec7ff81070c0a389c160914d0ad2147c0a2831b195a39fc6e78dd91dc232ec52e8e57218632dc76e8b5117e53c365dd915b23a642e48728e1d1e1a2bfc81787f71f62051427a8dc31cd641443238e1315e141465dd91d32172456c8728e1d1e1a2bfc735902f20a22eec8ad91d32172439470e8f0d0fee3ec40a284f51c26370a828cdcb20a22bc28adce1d1776474c85c915b1776474c85c8bb9220d456e85b915b23022644825918115fe2eec79f8fb91b5247247a68c71179d3d367778f4d1812434c52b8e6b14be2bf41f08d331a6e165c6c38d271cfe147c7f78f5119220ffc5ac8bf2a2b7456c7c34fef9776474c85c8e6b09ea32bc2ed8fff198d460657f8bbb1e7e3ee46d491c91c3a2bf41f08d331a6e165c6c38d2722be3b84777918121a6295c7358a5f15fa0f845dd91d3217213d44ae8c0322ca3d4471f85db18fe331c73f8b871fdd4606836907b23013fbe884851ea3932bf41f08d331a6e165c6c38d271cd60c2c37591c90dd612b47f78e6b15fa0f844ae80c122ca421a7f7c4ad06162bf41f08d3319ee35ec21c8d52a393457c8368eef12ba459471f4da997763cfc7dc8da92392387483d51c9a3922eec8e990b922b62ee485b918115fa0f846998d370b2e361c693899120e936a670e8bbb1e7e3ee47c38da9060636a45dd9107216e46044c88feea3932eec8e990b922b62ee485b91811c3a2bf41f08d331a6e165c6c38d271f9e3bb483f9183117a41b27a6cf4d1e9e2bf41f08bbb23a642e473584f518fe31ec71f8cc7001a30348e44fef95fa0f846998d370b2e361c693907496b3434c8ce8bbb23a642e45a8877f212e35246d3899f16b23b7a8c0d0d3233a2bf41f08d331a6e165c6c38d2718e22fcc2ea91809b532eec88390b721a641fc70e8aff205e3d548e98afd07c234cc69b85971b0e349c7e78eed1cd6457c8c18eef1dc236a45dd907f1c3a474c57e83e11a6634dc2cb8d871a4e3f3c7769183220e42dc86990b91fde26d42568ee121a62d2c84b4fef9b4e2eac45e906c9b53354c6d48dcb1fde0bdc5dd9107216e2bf41f08d331a6e165c6c38d27194a1bfc3bf8d8917e6237c87083b922b13fbe7f78bf316a2425c185813120d936a67708bbb22be3bbc88390b715fe3d3c8e98afd07c234cc69b85971b0e349c85c8e6b09ea369c6638adb224636a46988ca50efe2fcc6198a59154e36e48614fef91222a9452c827308e2430c6dc8fee9b53457c7778afd07c234cc69b85971b0e349c7358cad06161bac8368e3f180e36a2698d0d3233a2eec73f86d71a0e3b7c4cf8d489dc341fc70e8afd07c234cc69b85971b0e349c7e78eed230631c445e906c9c3b2bf41f08d331a6e165c6c38d2714d638727c3ce6b1f0e2b6469c4f879e1a13d45dd91d32172370c57f902f1f0e1fdc7d88e1302893e1e5788c431f0e2bfc7358d3907260bc480d4f87986e2a947c38afd07c234cc69b85971b0e349c7e78eed20fe460c5f582f11a713b7e76f8b3b1dc1384e61b8aff154a3e1c61f8bbb23a62bf41f08d331a6e165c6c38d271f9e3bb483f8a8f1a720bc46228beb1c2629148c14f0d89ea2eec8e990b91b8630dc57f8aa51cd641fc8178f0d17da3fc44488af11eaa2b6c6218a831ea5441e5528f8715fa0f846998d370b2e) (ReplayFast.packedGroup 6 0x349c7e78eed20fe2a3c5518c3b1a3a2fac6f28d391a92460c6498c87148a291c622901120263d14745901d195a1a844428cbb1f1a2adc86e8d1b19e2340c6bd8eef1aa638ac71f8d7519fe124c0218c531d46110c7b788fe96ab34745aa4e59987a396469c4c5798ae375c5dd91d3238e42e48b590b722c6372c8cd8aff1c3a2bf41f08dbd16fe3c3c83d8c849baf35ec57f8dd71c3a31b46de8cf698af052c57f8e1d15fa0f846998d3718ae36f468e8b551b8a3c2c67b4c579776474c6e5919b15fa0f846998d5316ff2eec8b590b71aea474c85c91630e02052c5c38dcb15fe387457e83e11a6634dc2cb8d871a4e3f3c776907f151e2a8c61d8dbd1a3a2fac69c8d492306321c5228a47188a40448098f45203a32b47c68ab716fe002462b8dc520a9315e5dd91d32172315c8bd4b7f936a341c6a88d8d16fe3a428b5cbbb23a642e473584f515aa45ac4af8cd91b962d6c5dd91d319b2372c1ef916b12be2aa47358ad515fe387457e83e11a663cfc7de91771c0639742df873d1f72312c6a98dbd2331312e5dd8f3f1cd6474c66c8dcb15aa45ac4af91771c0616fc7dc83df1552397465f8187194a3ef457f8e1d1b7a32125adcdc316b635b266cd16b12be2aa47358ad51776474c79f90b920fe13d46638cd90876312c5de86a316b643225decdc3177a412c5d8916b12be2aa47358ad515fa0f846998eef1aa63c8c65289f11b121bc48bb8d129e472bf41f08eef22d6257c5548e6b15aa3c8c57e83e11a662ec46a98be9095a295c66c8ca91776474c85c8da71eba2eec8e990b91b4e22dc2568a570a3e3e9479b88d11fb23b627aecdcf0a9e3522791cd89112e1bc48bb8d12977b3ee42df8bbd07521bc48648f231a0234e47af83d1159a357481b4bb189ea2eec8e990b9198e33646258e6b087645ac0a58aa915aa387457e83e11a6634dc2cb8d871a4e3f3c776907f176224f469c90111cb63d742fd8d63183e30345f5918299b313d45dd91d32172331c6d3916b12be2aa47358ad51e7e41fc66c8cbf07522bdc57d86a31f72370c8bb8d690e7a344c3788d39035e408c4ea84b31aba40da6b4ce6b155245ac4af8ad51ad2344c44b8187194a2bf41f0908702962bfc70e8d331b7a34748cf8c851dde354c71f8d8917d231fc45b8e7f1f4a23447528c571bcd336627a8bbb23a642e46639177219132166bd8cb31bae471c67b8df7169a2d8c66c8c849ad32bf41f0908722d6052c57f8bbb196e1bc46a4854f1ad21b5c0028f9d1c7a36447948d331dde354c6c488b713e222a46508ca29e53375c6378cfb1bae471c5b190709ad32bfc70e8afd07c234cc6e78be91ad2354c6de8d1d1c7e375c5aa8c7f16ed4326620916b12be2aa47358ad51cce397469c8c13189243247948f2720461b041748f8aa193304c56a8aa91cce43241d1884f1bb945ae8bb8bbb1e7e45ac7dc8b07226a2aa47358ad51c3a474c57e83e11a6634dc2cb8d871a4e42e427a8ded1b8631bc5e68cc71ce6308460f8e611b7a3d4c7ac8b6917763cfc7dc84f523a642e46e18c6f226a3d3c70e8afd07c234cc69b85971b0e349c735902f001a406c75e907b1a3232bc5c490bb0d8e2d8c5f94b69a2be41b46a98be916d13d4e57e83e1210e31ec63791351c3a2eec6de8f5916ee35225e6cbcd189234e25e6cbbb23a642e45798da709ea37b46e18f3f22d63ee45839135179a39ac56a8afd07c23d4c657843b1a72406c1c981af22be421c7778b2f224631bc89a8e1d1446339c69a88d11c222eb47538dbd18ad37b65e68aa91cd62b545dd91d3205e37b45dd8aa923a642e427a8ff5179a2b927faccc7187639ca6f6ce671ada34e45788c492036213c7d8cc431ea52b966218ae5010e3ec46f6860d1ec230ec68e8e8b1d6618bc7fa4b0795fe379a864caa915aa0ba472e4fbd955230ac8bb8e72979b45dc7308bcd1bde2aa473984f51776474c85c85c51b863cfc8b58fb915fe30ac65f8afd07c234cc5dd8c392332354c6bd8dd719ee3d648c98d48a33331ec65f8e6b233212b473f8de71eb300146c88c57168e383a5e6ccbf17763cfc8b58fb915fe2bf41f08d3323a642e4735902f09ea2f3457886a31b863d6469c91771f7a0e4c513915f1bce3bbc6a98c6f1c7e2fa463f8afd07c234cc8af8de71aa62cbc25690c8a10f12b437590869eb32eec8e9902f15e239ac5d88d39035e3ef28b5cbbb23a640bc8b584f907522bc28b5ce6b15522b545dd91d3217213d48b58647198e3d645d88e7318422c1c69c4f59955239ac2df916b205e2eec8e9864715e241fc70e89931eaa0f7c56a90cb0c1a3d643028fb712ea3cac16a8f6109ea42e46638f4b1e923ebc0788e79011a27ec4538e731a72307456685171ec635742d24c1d95be32ec41f4faf955239ac2df907f1c3a40bc8b589931eaa2b545dd91d30c8e2bc486585a307be18340438f590c0a3edc4ba8f2b05aa3ebc27a90b9198e12a457e83e11a6634dc2cb8d871a4e3f3c8258eef1aa62f748bb8e73183a306c6f991b309ea2eec8e990b91cd645ac3238cc7155240bc578907f1c3a264c7aa86050b7e2b548658fb707be25d47958cbb09522bf41f08e3f15fe379c8bb8e7320ee346c8bc8c911d7e23146368c8315fa0f846998d370b2e2fa475780051a3a36445a38e349d7f30ec6e151b38f9239ac2df8aa92366)))) (q (q (q (ReplayFast.packedGroup 6 0x22f48c14a4f948a43728bdd0dd158230941f0917b21ca293c560830b1a2201648bd8cad21ba298c5778d271f9e3bb461283e11a7217dc56f8ae1180a38ac71f8c0d1a82355a602d0dd1dde35ec8c78a4517b5293e5278c05180e27ac71f8eef2069293e5778d2720d943965608c2507c2302c71f90771dde439468d517ba1ba45ec52289eaa2f704e486e8a6315de349c7038c0518062f648bd9034a1bb43747038991149d381e5778d2720e941965a39064a0ab2b0461283e11a6634dc6e29054949f2bbc6938f251f9e3bb45278bd914e6460c86e88bd20d9293e5778d2721ba41b45778d271e4a3f3c7768a6d117a460a744ca4f1d11366e5778d2717e539be1ba8e88a2f732b47778aef1a4e3f3c7768ac1184a0f846998d390bee2b7c5708a73230604c40d58d530cfe29446558e2aa1bb43747778aef1a4e3f3c7768ac1184a0f846998d390bee0aac56f8ae115ba45ec65680590616193409c8e2b1a22354c71f8e6f1b360c1c1bd8d571e4a3506539846b23060e3c6a0517b95de349c882917a98632b0461283e11a66346c6188f08a2f731c45608c2507c234cc83b8d1b186241645ea917b16162c3479d86c722b641c28bdd0771a3645ec5438df6a2b70a248ad4c31951e2b0469c8c3f18662c12543d07104120c0c70a4deb958234e43318ae315be2a1c6f5517b97aa31c45608c2507c234cc69b8597158e0a245a68e0f144636447188d3522f62a3c5778d27158234e46188b05156e2f647038bc2a2f7340c8bd8cfd18f62dec4828f0299fb288c69a8bd516a62ddc86b8b7319f9381e6188ac11a72198c5718adf12461eec7034b7b98b231f438190d716f6350a8bdcac71cfe373c63d810d1e0536ce2a782c91b9d43766bd8cf11a3643746d94bd5958e35f45758ae70c2a16b487950dd9af633c468d8a6921b9467627e842721ad45ae5608fbb219e2d9468c4e2d9ba226ec7164bbb98d604347404fe79a0a3f9a5b5cb6b184a466e56b8d4895fb2bf46128ac11b3a43bc6ad8d7f2172410c6af50af9abe35ac8578cca95ff17243538d5b1a91379e6e881511a3634746814f7f9ba226ec7bf4dd19ba22bfc6f34dd19ba2466c6378bbb22d642dc5a7919d23a642e45ea80051b223f9c8bd8bd7165e369a5ead19b18de2bf41f08d3317aa38748af919b0c9a2f3a70ecd531c3a2bf41f08d331a6e165c6c38d271f9e3bb483f8439152537466bd8cf11a3637428afcaff1bce457c5dd916b216e466c8ce91d321722d3c6378dcb233631bc5dd916b216e2d3c8ce90d30012288c6838d351cd62e1c63d8edd1d022df46a44e6ba33631bc5118d3517aa32b40048d0706ee2eec8b590b722be3bbc8ce90d3197a2bfc70e8afd07c23cfc8e990b91cd613d46d38def198e2b6c6e18e81185a31fc63e8e3f1a92346421d8c07133e289c76f8d97194a116c4a58db11f0634043db84eb1d0a392c53d8cb11ce9372e7f3917b17ae2cbc6d34bd7a33631bc5dd916b216e46748698b9318f635245eb8bbb1a92466c8b590b7170e474c6e58b9319222d3c777919d21a62bf41f08d331a6e165c79f8b7d090e1f045c08edd1c5615a41038d071e663cdc7ff8ce91ed22ebc657809d1c8e32b423b8fb920ee39246508e0d01da346c2b991511cea340c72f86271efa34725ebce810dae147c6838bd69b872eec8cd854f1a912f565dd916b216e466c8ce90d323a62f5485c515f9322457a5eace7f1b9e31ec5ea4bafa33631bc5dd916b216e2d3c8ce90d323a642e400486d71fce39fc6e78c7b175e369a8cdd19b029613d45dd91d32172370c72d8d38a33713d45dd91d32172370c735919b198e2b6c65989eb1f0a464469c4cb389ea2eec8e990b91b8632cc7778afd07c22eec79f8d331a6e165c8e98d872032346473584f52172466c6638c431f0a2b6c72d814b2036289c71f907f1c3a349c7e78eed2322460c0cf8c9b11a63d6c7d9916b216e2a8c5968d531aea369c6a48c3b151e2bfc6f38bff188240bc64388bd149a41ec5e78c6d118a3bac7aa8ec31eae40343dd8bc50eb638ac2498e97088236448534eeb9cd62b6c5dd8f3f0bb63bac7d88d8313fe3ee272dcf8518762a8c54784f51776474c85c919b198e310c7358adb1882387457e83e11a6634dc2cb8d871a4e3f3c776907f1a3a2fac8c18a45148e396c8068f18965b3e1461d8e1d15fa0f846998d370b2e361c6938fcf1dda39ac83f8b2d0872052c576519b9f0a39ac8cd8ad91a71466e5dd91d31b96466c8b590b7170e2bf41f08d331e7e39645a78bff18aa457c7778d531aea315c71f8d490886311c5dd91d31b96396462a8c8118da459a640c9151e7e466c57e83e11a66457c6a98eef18ae38fc6408d19188a45ac85b8b871a9230ec6ba8bff169e110c76e82ff1b222f8468d8bbb22d642dc5ff8b4f15fa0f846998d370b2e3f9c682898b1a3a44f47454c479dba3ee4884856898af315c5dd8f3f1cd6311c80c8d19144e406a62acc571cd6464469c50059a0e4012640cc8118aa2eec8b590b717fe2d3c5c38c731aea25447e98fd51ca615a47208edd089e1a7c6288b449cb32bfc6f34c579776474c6e58aff15fa0f846998d371e7e052c3808c571f7239648088b551b8a33dc6348d1d17bd40465dd91d31b961c0479f8c571f7224540a5919b22d642dc70e8afd07c234cc69b85971b0e) (ReplayFast.packedGroup 6 0x1cf47798e6715522f0a779c11921a944b65ca8b9921d6218c56a8ab3225a399c5808cc783ca332c66350a19ba226ec6918bb517da332a846cd370b2d333e5c98b99199d439e6e8886321cd42e684690b894cb299485c4d9f9582367c8508457164d367e32a8d9f09ea3bcc6b551019582440282dcac120b545168a290b8a37746ec85c503f958240fa881d103217144465609110a26344c485c4ea195823a8254bcac1152d454e8a990b89bb72b046ed4ccf9582333a6c2cd852171331e66390b89e372b0478d4ac395822b0a7b2cac11ec93c7e5608f1e9a472b0469150219582408280ecac120393c765608f1c95e32b045785041a08242e25dacac11769434604290d0a007206c8014c4398ce4192889c5db1886444a802d0051db9410e85c904321de35fc6af4d5d9786374422b8a5d182228d478984030e4a07c42bc8de51aba0e847af814d1d812b1e56090a0a1732b0435b90b8a1d743ac560cac113d628dc5638d7d14c643fc5778d271f9e30245638ac1161a2c2c8e990351d1645ac8238b4f1cde390c79d86c6981330ec6048cfe95832b1c6be8a6321fe2bbc6938fcf158234e41188f25236e381c8ce90d715de349c7928e07233a46dc745916b0efe471c57190351d1645ac5a791d3158e411c17f8e411afa298c87f8c3b170a2a8c5e150d79a22435c17f8ae3192239bc5278c3d011a371c6018cfea1af41dc68d8cf11af62b0461283e11a66435c56f8d52a1af474c56390351d1645ac8238b4f089e39043a5883121ad2b8e5638aef1a4e3c94703919d23a640d4745916b208e2d3c6c88e0f1c862b8c83a4e07958e35f45778d271e4a298c87f8fcf1c0e478c8db8ac1184a0f846998add23a62b1c81a8e8b22d6411c8f191b7158230941f08d331b0610e46a94add9a222b748e98ac7206a3a2c8b590471cde2d3c7218a2317fa31b47778d7d14c643fc5608c2507c234cc69c82ab066e36ac6628fbe95bb2b7c6a94e079c0e30f46048cfe95bf2b1c6be8a6321fe30ec5608d39070a2b7c56e87470c2639b2745d035158e35f453190ff158230941f08d3315de349c69c81511d16352c8db8aeb15ce3a2c6a58aeb206a46dc5a691c716162c344f590e51c863cec3634ae79e4a30ec55780ab17d646748f190e50872360c6a950e593222b1c6be8a6321fe2bbc6938fcf21ca2f72575d035158e35f45758ae7081643ca8e3d1c7206a2bbc69381a317e543ce27190f2a36f2b0461283e11a6634dc2cb91c71a5237da745cac71afa298c8988ac71afa298c87f8ac11a720e1456f8add187602ac74550e598763022527caef1a4e41d4737d1c7206a2bbc693828917e5471e5778d271e4a0c0c104919ca3c7334467d91c723c530266088ac1181234e2571d0771a362b1c6be8a6321fe30f481a8ac1184a0f846998d370b2e34e43318ae315be319c681883d1cdd40d65608c2507c234cc81a8f091a3641da81ad035149e2a945e14a4f958e35f453190ff186e2b0469c838515be2b745278aeb15ce2b1c6be8aef1a4e43948db8d4b22c22b1c6be8a6321fe30dc7eb8b05233a41dc5c28cd517b62bbc69391b51b361dfc6488d1b21ba2b1c6be8a6321fe2b0461283e11a6634dc2cb8aef1a4e34e40a88e4105fe34b46188beb181e29fc3a38d571aa637ac3f483371a0631a474750e5958e35f453190ff186e2b0469c89bb1fe22b1c6be8a6321fe11ec6a58cbf19aa2c145ed8eef20ee346c7eb919d186e43745608c2507c234cc69b859715de349c69c89bb02a23fac8728891178543966ab8c3117d6439465a87470426354c4da8e4105fe34b45e18f7f1a0631a45704a4fa2d603ec0558e8a970b2b0469c8151196a2faa720ce411dbe2e145274cd5960a3f5c8ce8aef1a4e22f48364a4f8886435a582cc3f158e35f453190ff186e2b0469c8c11148a2c1286ed0dd149e43745778d2719aa3f346189033158e35f453190ff186e2a7c5608d39137629fc7f880fb169645aa527cfd7158e35f453190ff186e2a7c5608d3902a2293c5638d7d14c643fc61b8c3f158234e46088a451609293e8ce8beb01562d2c8b550dd958230941f08d331e12346c83b4c09956e30245824a8b95163fc2531ca63148a4372531d0dd183e298c8ce8a4f158230941f08d331a6e165c83b8d1b1d12340a81acaef1a4e4412744cac11a72198c5718adf149a3a228cecaef1a4e3f3c7768ac1184a0f846998a32949f43745318aef1a4e3f3c7768ac1184a0f846998a4f233a40d2527ca4f22f631ac86e8c1f15d62b9c5638d7d158230941f08d331a7226ec6028cbf17aa2a3463f8ba91786332c663825b0e5234448b5905517f63c2468d9076a0ab2bbc6938ac11a7226ec5ec8e2720a92a365778d2721ba43945ec8ac1183e34e44dd8cbf17aa41545558a8b15193016527917b18d639fc6e78c7d180940d65228a33a30640e48374a8b95163fb28ced0dd183e2b0469c8151196a46748b58aaf17d5293e5e1800521ba293c52290aa949f00146968a4f22f631ac86e8ac1184a0f846998d37146641dc4f58d1b19e240d47778ea3000a36446358bd520c93a8e6e28ae1954a307c6078ac11a7217dc4dd8c2515be2b845288c87149a08247478ea31b36324402185d51fe238ac6888d3f0fb232aa602c7c121ad293e52790dd14c62bbc6938fcf1dda41b46018d5714e6)) (q (ReplayFast.packedGroup 6 0x9dc17483a9111237946678ac7187245746a48abb157a29bc8d28cfb206240b485a897b0d3234cc5268a510412349c7b0900894a734ec529915b158a43dc68e8c2b187630e482182c91532129464382091d9228cc1648ac521322fd46c390a70b2e00245118e291f3e34d425690de9d93349c816906d20f20c2c72a8d5b1d923fea54cc9eb1c2a018c6278ef694a737945f581f104ee40c470a91871cba2b1c5298a9915ee35c46604ffb903a1b5c7478c6316ed3b167628fad1ff53b1652989cd1d893d8684c8f61162238cc7fc80431a7e34f288eca4714ba2c9a847d15b19262abc24a8c3317d637946718bdb04ee40c472e81e5158d345e6e8864d027238a4668d1b11a193dee36b80051f323dcc5928e371ef52df624a8c24a22728cc6e88cbd2142333c01091129e0b28cc1498f0497b737445688ce31552304424a8a47201e290c567cc2118462b3a580cc931cce2c046894c1fa3b6308460f8d9699ef1fa47dc518f97023a42777ceef209542066e88c3f1566420254aca33152a3cfa664cf650d4a3a0a567cdd122b62b3c5658cc8a1b32e5486c4d7b94662ed479f503394de40ca8cac8ab184946366a78c24952b348c829cccf19952ade55b9052971b37446498b8d0232369461681af1c323f5c2df8ad9152a29747339183197e2ddc656918c964f2e2c5934e3fa1663cfc71f90b31e7e32b4375830b232a35ec8c78cf713222f6a71fca330dae36cc71f825b1e0138fe5198e3f13d61b5c6d98dcf0f822df46688a330dae34dc7808d332326345c1f04cd18b2e334436b8dcf0f8218d48474cd19e02423c8c98495216e33ec5a58b8720f23b741f085691a66354c6684d438f82350a5c8cc7b04b639fa68bccfb1abd423e83b8de7178538fe71f86d71b6610e47148d530b2e34cc1f08d5f14ca361c53791931a4e26448474e3f9af628cc36b8db313223c048c98cf6a32b465471f83e11abe46946868a2716a538fe6e88eef1a6638fc6a98635223146568ca8d1717223efa8caccfb20f20f846998fbe99f742c445e903096a734cc6868b5307c2301c8588d5e99a3334467d8f38972334346068b53a3b634cc68683e1189a357c55c8d96a1d70e146e84c9390c6374286ac9471ba132562fb8dd0a3b70aac6e84b8b88ae37425c6c0e11ba12e564dd8dd09733198c6e8515b82a237425b5c2311ba130a68108c289ba337445e150f794ca3092853c615214d28ce51990f716d60f846998d370b2e361c693906c9467264445e8b6b07c234cc51950f7a1ee41da636cc6d22b52dbe55a8ad516dd43de5e190f716d60f846998d1b19e235ec6a98d370b2e2e645ca8b8d1716321c8ed8b6b07c234cc69b8597192a43546498d050a6a43ac5a98c6917222e2c1449195223a2c8459e86c719ce3cf45948efaa1d72dac1f08d331a6e165c6c38d27220a2a1a649d0d521ee2dac1f08d3319e235ec6a98f09171a2e545cc8aa3192643ac0a88c331bca2c3c881864d171631a465a8eaf000a34b47b986d71ba62dac1f08d331a6e165c6c38d2713760b941a98535029e3aec8828b2b1ef641c45908ecb1c9a32442279144a3b7379c6818cb5161e440c638864d1d5e1b5c0028d351ba634b48ed8ef9000a34b436b8dd3036a2e545cc90eb1376426c89d8f7f198e28f46488b1501ba3db45a88ecc9df33c245a682891d962c8c5868ef8a3b72dac1f08d331a6e165c6f84a87950e37da8a2d145162943565518cf11af62e545cc90eb02a243546348aa321ee2dac1f08d3319e235ec6a98b8d171619348ed8c6917222e3436b80050a3e374c7b98d2d1a8643bc75b8b2b1e72325c8da8b4d05122c8a8dacb6b07c234cc69b85971b0e349c8829070992f2dac1f08d331a6e165c6c38d27220a325c5518b95173243ac4dd8f0918663fac3168c91236a3b2c6fb51db9c223abc65f8cb523b63c248a98a5aa1ab440c61d90d505e22fac52d8c4505e243dc5b583e11a66354c7778b95173243ac5c58b8f2232337474d8e3f2156326c62988c52229454e5c68b8b1d5e38440498b1515aa454a52dcb6b07c234cc6788fbf1af5476e5518b95173243ac4dd815118663fb40538de4a2a72e545cc90eb10c62e345c58cbd1c223abc65f867b22a632d451e91db162943be5c88b8d0cda3ada663cb99172a20a466350f7a1ee2dac1f08d331f7e35ec8c7843917b543de87b90ef16d60f846bd8eef1c7e2e545cc8a5b1de6440c6388c9f21d6218c5c68b8b18a604e45b38cdf1c2232fc04990bea1ef33c487b4cdf972a147c66f8f371fb635da5b3cc71171a2e2c5c78b6702723abc36b851f1f36337c63b8eac9de72e545cc90eb1b3a4352877d0d5172a2e6487586352231296e5ca8b9921d6296c18591031b3a435252dcb95173243ac52d91031b3a4352519cd370b2e361c6938fcf1dda3c945194a5b88722dac1f08d3318e2296c5b583e11a6643bc5a68b51162a1cf47798be1225a3d7a877c5d518e210e44f590ef0dae00146968c871d95296e52d8005215634dc2cb8d871a4e15b45f94a5b96d60f846998b95173243ac4318b8d17163abc7088cb5012632fc33d8b1515aa1cf48968e67156a296c6fb8dc5231d3d7e7848d1a9d973b2c5948e8ea1df31c45c68b8b21de384285fd0bf16293b2e6e98c4f16472c845918ecaa1df2e545cc90eb10c632fc40c8b1515aa) (ReplayFast.packedGroup 6 0x2bf47508c7f1a9e288c6738d3509122dda6a7cd371b4246c46868c1920f22b5c6af8da51d422cbc6a790af205621e469d90cb178540ae63f90170aa2147c5bb4afd95a22b146af8b6b20862bf46718aa9219635b48158dfd15292dde8128b771a2e39f2701cc251b4230646af8d271b0e165c69b907915ae46c46868e0319c62aa48658d3b152e2c245118cd11a6a2b1c8129043205637f61a88dfc9c0736845688c191abe2dac39e8c65152a380c5e15033a1d640c285cc4e3081642e2668c6c7215e442468691b11849306660c8cd12066349c6c38e1b0b2d33466d28df70c8a15b48184c199b4236946fc903114c215b46fb4da59b4a29846128d5f1b422dac5688c190e7a319454a8e031785306683c8ad71abe2d346458c9f19c6432c69d902b152e068c8218c6f1832288c69a902519a136965a68c8b1b42327c6d28da117162e947818b8920de2e948d29073169a322c6378b631a76383c39e8ad5144634d4612919b035e2e345934e0f9c1e04c45884da599c6369483c8d5f230e31bc75090cb1a76068c60c8a231a6a309456b8cd1204b31fc3758b76a1972dac27990cb15a23092865caa921963e3c542c3a91529461e6718aa916d6410c6128ad1205613cc8988f8ea05741e46918d5f19c62aa45b58c1320562b448d88d6d152a332c351914f1cba0ba48c38a85204a0e647fb4da59c36165c6c38d2720592e2630a85ad21713c0e8218d9d18492d8e6378b6b16c6288c6c88d351e061b1c5c4910917423092781cf03184a466c6d28b990a9e30b468686eb1c212e865cc8d0c974b1cf456a8b6b1abe2e945b58c6518492e9654a8e0317852e2e6d08b6b0e7a297428d8df91716357a632cc491b492e2e56a8bc31552380c7c78a95171631925b5c11918493efe71485969acf109c8cd50d58e521ea487b505794ea41e481f8e26a14331fc09c8b77233538568238175011e42e483c4e9b87263a6a55bcc3f1b8a2ada627c9eb00c6385462751aba08628cc0108cce94932b446718aa91822363c4558a491cba0ba47894d7198262a8c1788c3b21d629548078d7123553ace62288ab0d463aca5b7cc9316dd28ce51990a095172e54545516d972a45b26aed15b1ab943468688dd09adb324c6b6509b972a426a6d0ca331b412db65b68dd0a3b7476c82b4d719ae237428a7d14f1ba12fb65ca8bec9c4f2e5471350fba1f637428eed1dd1ba1295652a8dd0a20328cc8805121a24237428b8d1db22e13a6e74d8dd099bb33746e84b99a2323742815d02b1ba1445e88b8dd09b3b36746e84d8f9b1e37428d8d1b11ba140568ad90149d0f2e64743505b9466416a6d2cda51ba1411e51990469a3b456c68e51cd972a473289dcb952275473e86a91cea07f28cc81f515da2ba37428c4cb8b2311432e64990caa22328cc8884ea194663a8254bca33152d342e6858dd09d7b476c75e50a9a152374288fd11f1ba1449e8938dd09bb728cc6ed513f972a44fa892d1251ba1403e8078dd09ddf359c7774cc3972a330a71ccb951c71412e7df904a9c5f38bc8254b9f94662e7a780ca331e013c0e5198f029e8328cc7a04f9f94663e7a6c4cd891ddd354e6a9904a9a4728cc69150639716418a78bcf171ba13c867908dd09e273c4c6e84bb594662ed25e4cb95179137f66498dfc9c07324c7014de5a2b637926fccb8b1bf143ae8ad8bea9fe32e547f84eb3a1d63aca7f6cb951fd93fae5ca8feaa06f2e2c81b4d97a3b6365a73bcb6b1ced39a66498e689f1f324c7334bd39716100a72ecc931cb9344e6498d12958328cc5608bd3103d2f6e5ed8c24a15f42bc5198c9317163e3c69d8bc3170e30946d08aa9174a2e845d38af317262a8465c85bf1ab6432c64d8acd144e332c7338d6b22621eb455c8abf234a40b467d8df51a1a349c6478c7118a604e484c8b111c7532e65198b87184a32e46d04d5b99262e2c5e185bf2196332c6b58ab9157e40da7c7cb89215f28cc6e88bc3170e30946d08aa918262a845be8cb9148e403c52e8ace99a3412c6e88fbf19a238ba8cdd19b184936de6498aa907be20a472e4b899466456c5e18b871b422aa45798aa116fa2e246198beb1b6e40c48574b899466456c6e88bc3170e30946d08b7d1a3a32e45548ba517422e245749031205a35245f58d27184230ec6d28f8f20852e265198c9322b62f0c5c38b89184a36845be8d1d19722aa45d28ba115e62a8483c8d5f1b32356c54a8d6d1602410c65281871f1e349c7e78f252006374c5a18b3b220a2fcc83788bd20da321c72a8be6a0073bb436b919320da22f48c18a6d14e62f627c7d09917ea361c63390650f82165c5118e291a6a12b47084cb9a2b6324c24a8ac5155e2a846718bdb1a3a27ac83b8d1b19e232e45798ba1174a386c2cb8d871bce349c81690791abe356c54a86991ada0f7c8218e5d18d61f0427c88291a7637148328d05144638c47c78d351d6a38448c990029973456c6498dd117b6338c24a8aaf151e32e455090f7211e294c649915b1ba22a84847849519c634745ed8aaf153213cc34b88d51cba09dc1748de5184230ec61c915d201e3254790906b0fce3b1264acc9521ee2bd46678ac71a922aec55e8a6f234a33ec818902d216a25ec34c90091a6629345288f611a4d2a66649915b1ba2325487b8af51542423c24a8ce31a3a2f6c5578d131cce))) (q (q (ReplayFast.packedGroup 6 0x335c7404c0d981a2ae66b390d5195e2ae43f38ac7215e31ec8024f97a05638a47cb8e1a9a132d2c86a919b21ee110c8578c7b1dba342473f4f9795fe29248cd8bc31696110c7cb919b08862d2c5e18c2515b22bfc52490af18f63b742b488bb1ffe358469a8e7f1b9e437c6378b811eea26d42278d3b18b2349c7e78f7719362ad452c8a5f19e637da7bbcc871d2d3dd66438e909f2f43dc2a78dcf0dae00140da8d071f2e3e646a88fa11a5a36447ba8f771dba3b7c5978b3900d626d42278e7b1fba34ec8d8888b1ede1a6462c8d27220a2a1a8d8d1b11706124c30e85a90d1231648008d271bfe3d0c8828991117a41ba8d8cc871d2d449e128912698b3316484c4a49984a292469d90d51b4232fc56a85bf23623e3c5548bc29493292412d82c921ed2e265248ea1171241e28d8d0d51b4246c45548bc2a36332fc56691b1197e43546d085bf15aa39a481b8d5f152a0f7c5e15037a1aa36842df8ab9157e40da51accf11a353efe51b8d3307c240ac7df8a6a946f29ac69b859694d729c46c38d2694e329c45358d56947728ec51b90aaa07329b42cb8e191a660f848158e2894db29b46c38d269c3340e470c4a39947228d48554a49978629246af907921aa36848219195152e34ec8a78ad1184946568218a4920f243546d091951466426486a8da116ee349c7e78eed1abe43546d091951ada309454a8c45188235c28a7d0d51b422aa48ca8cbf20563e3c6b68c250d2e2a548a78d0b0fce02dc6c78eb296ef2b446124a3394662ddc5698cce949343546d09043149234ec85c8bc315fa349c8164afda32a361c84c859715fa2dda524cbc3208632fc86a8da1232a2aa45248d870b2e306c70d4a499a4e40b260dcad50b7e3e3a6c7cad11b1e306c5548f8f1cba16fc1748a491d8a457286ad0d5208638548809099186e2f0c55291bb1a7643640538c25176f0bc46f25101a202349c81651019a3646ec69d8e15197e33c483c9101176e338c5b58bc91c3637125e4d0431c4e2f246ab4b6b976e349c6c38e1b0b2d2ede83c9101208646ec69d8bb7199e38545b58d27213228cc5e14b6ba0f244048218cb71785376e8688d56996f3f3c7768c3b1546309466e82f114da43ac65b51bba376376c83c502ba0562dac6d08fc9083234ec79291bb164d3c965b58da11e4a359c6ce4f259e4a361c2cb8d3720563f240f58bb3194a2dac6d08f3316d636846838adb170e33a47804adb9a0e15a456d902b1f92106469d910919d23c02799cedf01a2466a674cf251b0e165c69b902b1f9207ac5d984191a7622dc5b58da10ede081c67485691e6609cc6528bc31942343c651809f08ee37dc7258a61170235fc6af4adba0563f247928d870b2e34dc6868c2505a22e627e4cfc915b6357c54a8b6d1e4a380c84c8bc31866330a56dcb6d20562b6c7928d870b2e34dc5b6902b224234347e48af3231a2dac6d08d9d1ace2c9c6cc86eb2336267c6d98d091b192b6e69d91b118492db67e4902b20f23c947019099207e2db45798adb15ee463483c8f251c06426481f8d3b16d636846ce8d67164e40ac6cc8d5f1b0e165c64f8c251afe267c6c688bb1a6a350c6d94b6d9a762dac6d08fc91b3a359c593902b1b32357c7928d870b2e34dc5638c251afe110c6c68569221234346268b6c9b3b40ac8218d9d18492c9e83c8b6b1b4240ac88090431b3a30927e4d02b1f92297428d8b2715b230927e4ca6f1f9229e453b84a523052dae7928e03213240ac5b58ad50e7a2abc5808f8f03ca2a546af8df9186640ca792c4391a4e3f3c7768f2514da12948c14f439f9e2f747a18a691ab129b65368a731aad40ae68d902b1a4e338c6a78da1184a2dac5688c1919e240b483c8d2314aa2e4c6658db71c36371252ad02b1a4e309421c902d19c6353c7928fcf1dda36845548ad118262b1c6208a55094a460a815cd871c36165a5bbcaa9186e03ec7f6818d1cb9316689d8bf49a9f353c6c38e1b0b2d350e3758d371c52343442c8635201d2eee34c8bbb18d61a2462c8d429a9f30946a7904321aa359c8cd84431696304c6718d2708723f3c7768f2516ee30fc552902b094a42aa815c2ff1dba2a8452a84a523052dde68d8e0319e2386c6e24d4f9c36346c7018c250f9e32f46718cf10b2e371461d8d87154a349c6f2902d014e41e48d5916c9ddf365c603906ca04b20a46614c65a1b2041c54a4cb79e4a460a606cc0d039a31346cb4efb96162c3477d4c01a0e629b45358c00a11b3f3c8468d269a37346c83b508da11a361a6c2cd7b1b0a138c7dc4ab5994a32bc5e94a8589f22a125cfc4431dbd39267248ffea3273e946d99193173d46c656c8c490c8e3c828b8cd3307c232b4256857322e12b5e2e4844f2202110c76f4afd95aa386a898c5bf22622b547c74d199a322d965b28fbaa1cf225c87351719a7645c46864e03887230947018c191c2a18d42528c4f00122f0c68e8bf518ce4192701cd271c0624ac8364e039a4e10e460c8e15094a17646278bf3001231b260ccda11832380c6378afd184936963518a949c0730947018c1920f2348c6af8da51b422dac5688ad723622bf47508bf3156a0d446898f8f160232dc54a8ccb18ca0ea459784eb0a9e338c69d8a2306ee392c3788d35116e40947774e03983241e46d28da11a4e361c2cb8d371c06309456b91b11a1a) (ReplayFast.packedGroup 6 0x165c6f386990f8231ac56a8a491a3a2d1c6828c4319ae00243638a2316f23e647ce8e3d1c6234d45928ca11c6e3ad47088f95163637444f58ed5215e405c1c98a43156937466e88c9322b6125455791191a1a1bac09c8d3b0b7e399c1d48ac7223a40c48588c3917d530fe6e28c3f1866379487581f12306290c789518f9ace36848c78ad11849463e68d9077231e30cc610911720862bfc6b38da116fa2f0c5548cf11f1e309468d8cbf231e30e46198c2b1842445c8218aff1786359c6d08b7d1a3a2aa4807919b1936344c8cd918f1856445c8218aff1ace368465288d51a7612b46438e95019e3e946d98b9121ed344e6898c870de242ac256864d1a7642c454250aba1561b5c0028d511b223a5c4548bb31a6e3c242cb8b471fcd3e3e7c78e5d194a1bc41748c2522ba403c64386c12336326c8258e1b1766165c6e288a91bce2e24728917518852a165428d5ea157466c6e78e7f0a9e31ec87b518fa22e410c57f8d671b422df45e18aa9231e359c6d08b7d17862aa48758de5215607c46128bdb14863a6c61191dca31f3794220800504ee321c6128ad12336344c72e8ca511aa32fc69d84ad231e373a88bcd671b422df45e18aa9187630946f290eb15a2445c13b90311ada39746d28d5e9acf359c5628c24988b25745ec4d679ace410c6128c4518262f0c5518c3b176e405453280a721aa30fc86c8feb22da46ac83c8a6f14ea40c44c88303148a37ec78b901d040943565e18d6720863094532901521aa32dc6938d8717ea42642cb8c671c36419466e8c4f001132de65b8a711d0132de65b919b088630946b3904321aa2f0c5d08d3b223e386c2cb8a6d14d6361c6938fcf1dda29948c18d1b0b2e31145a58bc319e22a8c61d8bb7202a0bc452380a71a06403c86c8c69154237148028edca23f32dc5d08d3b2336110c6128d6720862d2c5e18cdd2086447c86a8a39158e42bc76e82ff14ca42aa51cd03114cb2a8c61d819f176d32de8cd8d6720862f0c815874b1c5238bc2cb8d871a4e32da5d0cd1b1742466c2218c251ace410c86a8bc314ca26d476f82ff1a5a28e451d8e55184a410c5518c3b176e33740cf90aa9cab386c2cb8d871a4e3f3c5518c3b176e4054776819f1a06321c8c18c69060639548304a659ace410c5e1902b1c5238bc2cb8d871a4e32da5d0cc251ace410c8158ba10fd2354c7178d0d05e22e625d0d02b233630945d0844321aa29948158f311725299653290af1e6236325d0ccb50e96354c5d08e2e9e6315a445d8f311ac231d452c8d870b2e38a44da8c871d2929666b39043178640ac6938cb7190e38bc4da8e949727466c2218c25169643548158edd1dbe2a8465289b50efe354c7148e2f1a1a165c5138d871a4e2e4c52c8bf297272e4c8c48d9e9acf2d2c86a902b1ace32646388f752336309422190a10616464c6848f97078a044c2a78db31756165c36b851f036a354c7178c771b0e341c56c8d271dba3b7c59f8b41194a1dfc831830b18e231fc6298c151d561a241db8e4aa0c73434513906321062a1a850d19b088632646388d671696435485086d7000a147c6838f731e6e3b7459f8b41170e43dc7ed854f165e31fc6298139182a3cd434c868900863ad2597d0a1000a364486a919b0886359c5a586d71a0e3b745c390f7165e3b7c69d8c9920ae19342278f970b2e37c282bcd1b178633c48158d531c5238bc68685971b8a361c82b91271aad428668d8d3b2336110c6128c9918e2359c5a590d5178633c481590a11a7a346c64c90d518e2428469d919b1ace2f0c678902b05fe15a47b98d911c9243dc2a78b2f1776373c3268e290b2e371489d8d029a7b3b7476f8aa1170e329487b854f1b9e193402c8d531c5238bc6998d0d0b2e34f42548a271b0e2f4c8318d2717b2296482b91cf17e6371464885891b8213ac1bb8e4b1ed23f827bacac51849355e6938d56993340ac64c8e290b2e361c6938fcf1aa634cc7178fbf1eea34ec6b38cbd21aa466c6128b8105fe15a445d8d071ee634d471f8ddf15d234f47ff9077178636cc5dd8ccf195a1bac6f38c491a1a33fc56691da9fff29948578fff221232bc6868c4d144e3bbc4138bdd18163af25c0d19b21aa110c6b38f751a763b7c3bf902b193238a42cb8df09ddf31347774c999eea34ec6b390d5136a32646b38f751a7612b486a88bb1a6a373c6b089b523362e046438e9099333b7c221919a9eeb3dd48cd4e499e6e39227bacd1b1eea41cc6b38b4b21aa2f0c678902b1932110c5208a6d14d6361c69390df1a3629046c38d27088632647ba8b4b19e240ac6ed8dc51e1238a455c8f96a1bf38bc8258e1b1b8a44ec82b8d0318d61f0434c90df1a6632b433f85731a7a3434606918320da355c362895d180630d473b50df9a12437c34486d71f423dea6edcbc320ae376c8364ab98ae632b4686906d189a2ae45138c071b2d29062218c991eea2d2c5e1902b0b2e290469b8e291c363e5c5528cad0ae634346268ab9144e42a460f8c6516a53dd65a590d5178640ac637919b184a110c7ba85971a6e38a470d8f971a6632b433f857322e234f46868cfb189a2ae4513907923b6307c6cb8c17180e2f747e5906d20de349c7e2819f04120e3c6fb8e8715ae40145fa4f7594d6361c6938e80a00b0bfc6c890649d033f3c67f8c0120e9335e63787c120ca)) (q (ReplayFast.packedGroup 6 0x3374859912b1a462a2a69bd0731a6e37dc51a8dc519fe460c6a9907319fe460c65e8a651785354e2528d5294cb3f5c53288bd208e2b045a68f4299ff33fc6998cbc99ff10e46a94d33a0963f5c66e9047158234cc5a68cff1e852d362278b4d19d631b45a18db4997b2f0c8258fd7197a41cc5518d1921b633cc5ca8d5323063d0c66e90cf2262344454b8d829a333f5c05582f1219d37de6fb907304120c0c8c14ac18e9620c456050cfa19e3462691c021031e348a895cfd722562b0c85991131e0d348e8298d22a08f411c8594fd79fae34dc8468ab71a5232fc7848597239a361c6938c3315563fb45458a8f17b2427c5408a7f1506338c6198aab1fda2a3c84d8cc31b4247744e08de515963c5c78f8a37203d3c7e8108f1e9b432a3c6d0811115923792671cce315b2477470c8a911f5229bc6148547159643ac7f48de4985329bc53f854718512b265648f129faf3f5c69b85971e1234a465f8c331556361c6938a8b239a2f641288d11222242ca784d08d1e1134a65e1904b20e634dc2cb8d871a4e42346948a351b8a2aac6198f651af62ed478a8ab31e863ee46a48c11196a125456590b71a363a845a88d370b2e0cdc2278b9f05fe341c6978d2d19ca3bd45918c691dee340c595913b19ee37fa608d0eb1822460a7dccf651fad346e6bd85d51a363ee4854904095672acc82d4f65a09641cc69b908d1a5228d46e28ab71eca3eec78a4f65a09641cc69b908d146a37145558c33156e3d9482590731a6e423451a8dc5156e30d47418aab151e29744c88f4318e230cc64f864d16923324840902502223c740f28fec96932d245558a8f14ba30cc68e8de515863c6c52281f1014e403456a8f1321b23e345508d11185a03748748b649d07436c6a94f65a30643ac2528d370b2e361c6938aab18662a3c7b286a51d06409478e81e51fda2a2c0888bd914be2b527ddcfbb18de3d0c69b85971b0e349c5559075092a3fac448811117b2297c8ee4feb969232d419b864d18e22aac61990d91fd632448ec8e8f103a2ff4683844f212e3c1476f4fbba1b6354a747cc711d1d476665a8c7123b23eec7fd919306923b2a747cecb1d1e1b5c8a05075955630cc8758c1123053c568398df7186a08248c14b6596ca3c5261ac3031bed34a65e18d29186a2aac69b908d156e27ac8258a5d186641d421c91dd1aa6167c7008d2913d641d421c8d530b3e412c52e8c35155634dc8468ab723ba30cc5238c710c9a322c65a81111fd63e946488e8f1df6318c8664c8b982227aa523c9eb20ea10e4839904b18de297461a8aab1a6e423455b91dd15b2291c6948c8b1a6630cc5ee90fb02223fb47f58a831ab938065da8d49182232d424a90b716a2113c3de811108863fac6488e00a0eb27ac21c90751a5230d469b89eb2096165c6a98a87169242cc561912b1992379c33691d51a2240fc71390fb1e0d41d68398d370b2e361c6938b9520e92a1e4f58a5d155630cc5479081204a3c740f281111fd934a669b85971a522a1a7d2c4391aa61934638881d02fe0d247d28c11196a39fa78ecac322563c72537ca6f15063c746248f20986b42347844ab3956630d46228e391e7e3fc2622c87f18893bd659190451de9416e82d909f154a30d4716913f1c722f6489290d11c0a2bc42d8505b9c5a31126fbcd370b2e34a46fb4f3f83ca4102846d08d1e7e416c5858d85155e44c48254f3f9a6e165c8468d871a4e2ed479f8d49168e32d431a84951aa642dc69b85971d0237c4636844f0012341c5cf4b47978642345da8d49168e2aa469b8597154634746f38d051886319c34c80090d8e288c7cc8e311c6e3ce459284430a2242dc6c490e720953cfe8468fd69d4318d46a94c6f932231ba846d08d197e416c585867b1d422abc79f8c1b20954236554908c98df22f48c1508da0e642346a990db887212948c1508da11a34dc2cb8b4721b631bc7a18cff980233fa637cc6f18da0a2419b864d0012288c5fe8eca972b22f44c89182a11b34dc2cb8d29150d3a0651b8e809a6734cc8464d1b9a66346c5ca8c910512452c82c4de79bce41da70cce1920153c266998f091a352a4670c8a90a09734cc8254d379a6634da6c4cd671b11354e6998d52a307386451b91829a07340c68d500d946e4032783ce19146e3c1a682cd051a3536166bd8d851f722bcc20591029e7f3cfc7dc4f439a6634dc2cb8f431b0e349a554caa91616373c6998efb19ce31b44f58d370b2e26446c38d2720e92c2e585905a9b9f34cc69b85971a522a1a585c495161539fe73f8dcf18f631f47a0854f1f3d2c2e7eb8ea121652aa64f58aa91616416c5868f3b17852c36699904a955334cc69b859715522c3465f905b1b0e2dbc6938bf29e7732fc5578c1b18222a5a585cd331a6e165c5858d871a4d2b565578ad51e252c2e4f58efb19ce31b44c89074961b2f0c83b8d33161a2c2c69b85971bce310c79d86c698232a8c52e8c11159e3a6a554cd3320953f5e5da90b2952f42cc54b8d10946f34cc51b4e199c3234ce6998d679ace0f82679cc3b033e379267fccff19e63f5a6d0c0a719c5359e68d8bc31ace36845548cf120562a3c5be918f20723efc7148e2f0b2e2b546c38d271f9e3bb461f90771a36445c821902b231e354c7178d671b422df46128b991a1a31fc5e18aa921ce2ecc8cd85111c52) (ReplayFast.packedGroup 1 0xbc31fae34dc5558c3b20e633748c190eb05e22fb4825912b1516008478e512ba25634da66ecbc31a6e2aac7eb8c3b2096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081045000000000000440000000040400020400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081045000000000000440000000040400020400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [9,34,41,58,66,102,106,156,158,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b29,b33,b51,b53,b78,b79,b81,b84,b87,b93,b102,b117]) rfl
