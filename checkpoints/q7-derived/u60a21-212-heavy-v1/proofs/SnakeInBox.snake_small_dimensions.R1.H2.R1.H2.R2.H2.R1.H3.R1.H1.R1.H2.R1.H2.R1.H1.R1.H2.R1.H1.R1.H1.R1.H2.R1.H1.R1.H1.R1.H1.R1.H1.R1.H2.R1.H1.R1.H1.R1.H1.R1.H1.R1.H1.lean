import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 411293131515)) (leaf 408474215157)) (.fork (leaf 54663675) (leaf 55777923))) (.fork (.fork (.fork (leaf 414648984323) (leaf 4366867)) (leaf 56138415)) (.fork (leaf 105015642808479) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4555241)) (leaf 131407277777123)) (.fork (leaf 50601672770) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 136904835899561)) (leaf 54335955)) (.fork (leaf 1228113899115955198964373258352) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 127008828350631)) (leaf 4440573)) (.fork (leaf 457201197817) (leaf 4227345))) (.fork (.fork (.fork (leaf 435992208065) (leaf 125909316690019)) (leaf 125909315919971)) (.fork (leaf 49527799858) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4522395)) (leaf 53332689952847)) (.fork (leaf 439213826761) (leaf 53188935))) (.fork (.fork (leaf 18143082831881) (leaf 4309291)) (.fork (leaf 5014110) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 56154801)) (leaf 52822711)) (.fork (leaf 422031860505) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 140202699514015)) (leaf 455590388467)) (.fork (leaf 101716972740661) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 136904835915945)) (leaf 1188499817268446144018875940960)) (.fork (leaf 56187573) (leaf 4342033))) (.fork (.fork (.fork (leaf 4292987) (leaf 4456849)) (leaf 136905641074869)) (.fork (leaf 940910596906454227163330347068) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72019286745091)) (leaf 53332555767885)) (.fork (leaf 99515801968661) (leaf 44025258081))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 1228113899115955198962762645616)) (leaf 41877512257)) (.fork (leaf 123710025212113) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4440501)) (leaf 95115071070253)) (.fork (leaf 58384693) (leaf 476665144109))) (.fork (.fork (leaf 53565813) (leaf 467805692693)) (.fork (leaf 4506061) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(monoC true 19 6 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC false 25 51 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 35736342749209)) (leaf 411427365627)) (.fork (leaf 53205321) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 48682785) (leaf 4268551)) (leaf 140204444672231)) (.fork (leaf 70927023611969) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58219437)) (leaf 822024830477183337389646970892)) (.fork (leaf 57105189) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4424185) (leaf 585)) (leaf 50944053)) (.fork (leaf 4424161) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 22541666164743)) (leaf 140202833862815)) (.fork (leaf 68725718556701) (leaf 478410187567))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1158785629363652716749034913876)) (leaf 97318390243373)) (.fork (leaf 4432411) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1247920940039705221737177874552)) (leaf 4571547)) (.fork (leaf 136904298930329) (leaf 51517563))) (.fork (.fork (leaf 69827243728991) (leaf 452771472107)) (.fork (leaf 54494462076) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 140204444672215)) (leaf 51320931)) (.fork (leaf 444985893593) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 99509896421429)) (leaf 67626341195803)) (.fork (leaf 50026437) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 827006209981051255601953849414)) (leaf 96214716899343)) (.fork (leaf 96214716899371) (leaf 4243757))) (.fork (.fork (leaf 138003407790235) (leaf 428072395559)) (.fork (leaf 4309361) (leaf 4374811))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 767577834835439091427274276902)) (leaf 4588001)) (.fork (leaf 1049843277800734667185862017064) (leaf 39192829977))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 931005867666333557036501762104)) (leaf 1064700371882249584611865968782)) (.fork (leaf 52883652708) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 402433680099) (leaf 88521357615247)) (leaf 599)) (.fork (leaf 437334549187) (leaf 4538829))) (.fork (.fork (leaf 123709622493337) (leaf 681)) (.fork (leaf 47235773) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC false 29 58 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC false 2 5 1 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 85222151577731)) (leaf 98)) (.fork (leaf 1252872095844639916863203786938) (leaf 4424141))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4260135)) (leaf 69823350956087)) (.fork (leaf 405386830573) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 445120127705)) (leaf 436126442177)) (.fork (leaf 53008689) (leaf 58384765))) (.fork (.fork (.fork (leaf 4538779) (leaf 33538661785629)) (leaf 1242968575382764907674482425974)) (.fork (leaf 132507057627309) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 438945358537)) (leaf 1005271996146377638875499642902)) (.fork (leaf 4587981) (leaf 54483429))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 408339981045)) (leaf 54680061)) (.fork (leaf 593) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 990414902064898750246649167888)) (leaf 4596271)) (.fork (leaf 22541129293829) (leaf 851768033450251791294456725528))) (.fork (.fork (leaf 4424109) (leaf 172)) (.fork (leaf 99517413531813) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 123710025179345)) (leaf 105015105675311)) (.fork (leaf 106115691372719) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 4563499) (leaf 138005287166179)) (leaf 4456945)) (.fork (leaf 4227429) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 85221748859011)) (leaf 4407799)) (.fork (leaf 403507553001) (leaf 49649559))) (.fork (.fork (.fork (leaf 4538769) (leaf 841863304062557166928214392852)) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 51675545682)) (leaf 120407194820635)) (.fork (leaf 990414902064898750246514917392) (leaf 4260175))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 51129505521691)) (leaf 4391281)) (.fork (leaf 1059748007188411278803332268172) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 35736342732825)) (leaf 4555235)) (.fork (leaf 52212482138) (leaf 4473271))) (.fork (.fork (leaf 22541129293831) (leaf 698225385127853240133640929290)) (.fork (leaf 68725718556749) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 131403384938543)) (leaf 55253571)) (.fork (leaf 1064685864255900868649226977326) (leaf 56711925))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 54091759734)) (leaf 69827243728959)) (.fork (leaf 112711552868493) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 70927023808609)) (leaf 4342043)) (.fork (leaf 4407767) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 4571561) (leaf 112705378295877)) (leaf 43488321625)) (.fork (leaf 72019286728707) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 87421577420827)) (leaf 48699171)) (.fork (leaf 47421063) (leaf 4227433))) (.fork (.fork (.fork (leaf 56367819) (leaf 4292877)) (leaf 50403315)) (.fork (leaf 101716973658265) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 138005018534011)) (leaf 55056939)) (.fork (leaf 4325697) (leaf 54319569))) (.fork (.fork (leaf 55614063) (leaf 18143888220177)) (.fork (leaf 668530540958600925356459376646) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨(monoC false 3 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4522453)) (leaf 123710025179297)) (.fork (leaf 131403384971431) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 51809779796) (leaf 120406926254107)) (leaf 139104127393965)) (.fork (leaf 130) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 99509359386645)) (leaf 101717107974313)) (.fork (leaf 1005271995260933923337441165334) (leaf 24740957921293))) (.fork (.fork (leaf 57056031) (leaf 57731139264581)) (.fork (leaf 35737416605737) (leaf 49485699))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 469148033815)) (leaf 4522491)) (.fork (leaf 95115071037453) (leaf 4456897))) (.fork (.fork (.fork (leaf 53926305) (leaf 70926889590881)) (leaf 4506089)) (.fork (leaf 123710025162959) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 68726792429613)) (leaf 96218475782191)) (.fork (leaf 4506031) (leaf 472235418401))) (.fork (.fork (leaf 56548065) (leaf 475322802985)) (.fork (leaf 46732801122309) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 50064736314)) (leaf 128104447402121)) (.fork (leaf 49665945) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 455724622579) (leaf 113810124972175)) (leaf 136901614280857)) (.fork (leaf 132505178595533) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 673482905652448238364382052364)) (leaf 663578176264681548157429039108)) (.fork (leaf 1079557465668652625655670014100) (leaf 4522489))) (.fork (.fork (.fork (leaf 4571523) (leaf 871577492225609516479219892256)) (leaf 49436541)) (.fork (leaf 80823433846787) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 66524279136309)) (leaf 69827243532351)) (.fork (leaf 53795217) (leaf 133))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 737863646672391243276268879882)) (leaf 792339655980340863884071403552)) (.fork (leaf 4506001) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1109271653573455062323789299776)) (leaf 579)) (.fork (leaf 48731943) (leaf 4334095))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC false 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 45099130993)) (leaf 47978187)) (.fork (leaf 1010214688548219814063071363096) (leaf 408205746933))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4440525)) (leaf 5218380)) (.fork (leaf 56908557) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4571575)) (leaf 931005867666333555936184696888)) (.fork (leaf 443643552467) (leaf 4456929))) (.fork (.fork (.fork (leaf 4391269) (leaf 140204577906811)) (leaf 472369652513)) (.fork (leaf 55401045) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4440571)) (leaf 4325661)) (.fork (leaf 48051224604) (leaf 442032743119))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 99517815234611)) (leaf 435857973953)) (.fork (leaf 141302345244833) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 1158785629363652716749034520660) (leaf 54628696190))) (.fork (.fork (leaf 4424177) (leaf 141304358969537)) (.fork (leaf 57645927) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC false 16 33 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 112705378295821)) (leaf 134705812644067)) (.fork (leaf 48322293) (leaf 4440451))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 61027123585063)) (leaf 4440493)) (.fork (leaf 16079734143533146123) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53332287348821)) (leaf 4456879)) (.fork (leaf 141304358969569) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 58384741) (leaf 138003542139035)) (leaf 15976151900248694787)) (.fork (leaf 4227449) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 107212249784323)) (leaf 4342049)) (.fork (leaf 4530727) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 52480950366)) (leaf 4309293)) (.fork (leaf 419078710031) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58384737)) (leaf 1109271653573455062324326301760)) (.fork (leaf 120406926319643) (leaf 56335047))) (.fork (.fork (leaf 53017886822) (leaf 5021748)) (.fork (leaf 4407703) (leaf 49059663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC false 8 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 76424849481731)) (leaf 45501833335)) (.fork (leaf 58203051) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4374829) (leaf 426595820325)) (leaf 51894441)) (.fork (leaf 4424105) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 123708011454617)) (leaf 85214231765019)) (.fork (leaf 66527500738601) (leaf 4260119))) (.fork (.fork (leaf 112706183635021) (leaf 4489627)) (.fork (leaf 1064700371365736244199323451438) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 130306155323469)) (leaf 58384685)) (.fork (leaf 44) (leaf 390084141765))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53332287348761)) (leaf 35737416605713)) (.fork (leaf 455456154355) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304358904033)) (leaf 911196409186092209084383756336)) (.fork (leaf 1228113899115946189564484649072) (leaf 400420168417))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 49272681)) (.fork (leaf 1015176725534081272640691126410) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC false 13 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 40266702889)) (leaf 4440531)) (.fork (leaf 453979579121) (leaf 61028197523471))) (.fork (.fork (.fork (leaf 53598585) (leaf 53331750412305)) (leaf 402299445987)) (.fork (leaf 58399683) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 53331750395921)) (leaf 67627683438675)) (.fork (leaf 112713566101581) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 473711993635)) (leaf 96218744414255)) (.fork (leaf 80814775779332) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4489713)) (leaf 639)) (.fork (leaf 106113677861009) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4407727) (leaf 130304812884013)) (leaf 58384669)) (.fork (leaf 47797941) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4358443)) (leaf 47601309)) (.fork (leaf 53332555767837) (leaf 26941055115281))) (.fork (.fork (leaf 96210421899303) (leaf 50735906884)) (.fork (leaf 4301323) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC false 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1143928535577249675704961974350)) (leaf 123710025179351)) (.fork (leaf 42686259806) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 22541666164741)) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 69826975031351)) (leaf 58383297)) (.fork (leaf 4235779) (leaf 58384657))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4473257)) (leaf 99513654550581)) (.fork (leaf 35736342732817) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 42334217674757)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 57826173))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4260113)) (leaf 122606218076311)) (.fork (leaf 69827243729007) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 48158433)) (leaf 452368769771)) (.fork (leaf 95117218521101) (leaf 440556167885))) (.fork (.fork (leaf 67626206978075) (leaf 1010224360840251973481186525208)) (.fork (leaf 99509627953173) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1163730740281207899548793618518)) (leaf 40669405231)) (.fork (leaf 62125695672361) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4424193) (leaf 643)) (leaf 53152120936)) (.fork (leaf 99517816021045) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 891386950410702958152473182248)) (leaf 461765157637)) (.fork (leaf 68727060930605) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4489665)) (leaf 440690401997)) (.fork (leaf 4227373) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 792320313167227029817276104736)) (leaf 123705863954577)) (.fork (leaf 4440475) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 54352341) (leaf 112713163448397)) (leaf 55433817)) (.fork (leaf 665) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 47961801) (leaf 50870140998)) (leaf 1049843277800734667185996464168)) (.fork (leaf 137997098901619) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 31339772813353) (leaf 48142047)) (.fork (leaf 53778831) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 6 1 (by decide)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC false 7 1 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 66528037642341)) (leaf 1143928535060736335292688089166)) (.fork (leaf 132506789404841) (leaf 51714195))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 29139004465157)) (leaf 463241732871)) (.fork (leaf 140204713140347) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4563499)) (leaf 653)) (.fork (leaf 31339638497305) (leaf 41743278143))) (.fork (.fork (leaf 136905372803241) (leaf 990414902064898750246649135120)) (.fork (leaf 1010224360840251973481320841240) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 62126769446957)) (leaf 413038174977)) (.fork (leaf 411561599739) (leaf 4424081))) (.fork (.fork (.fork (leaf 400822870753) (leaf 85218258296859)) (leaf 5218911)) (.fork (leaf 68727329169461) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1010224360840251973481320742936)) (leaf 419212944143)) (.fork (leaf 141303956250817) (leaf 4440499))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4235779)) (.fork (leaf 4210987) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(incC false 18 36 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 124807791796355)) (leaf 1247920940039705215139034103928)) (.fork (leaf 732911281978543932467369525284) (leaf 43085619283))) (.fork (.fork (.fork (leaf 53420589164) (leaf 46173003905)) (leaf 26939175854089)) (.fork (leaf 1188499817268455153417153937504) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 461630923525)) (leaf 454248047345)) (.fork (leaf 14844279480323) (leaf 409816556279))) (.fork (.fork (.fork (leaf 38790127635) (leaf 106115288703129)) (leaf 4506063)) (.fork (leaf 106114751783085) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 55630449)) (leaf 4587989)) (.fork (leaf 647) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 54843921)) (leaf 46440415236)) (.fork (leaf 55530505150469) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 56875785)) (leaf 103915996995637)) (.fork (leaf 123709890896077) (leaf 53328528777233))) (.fork (.fork (leaf 136901614280873) (leaf 4276563)) (.fork (leaf 54303183) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 44531361898505)) (leaf 911196408632676376074215096368)) (.fork (leaf 4473321) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53762445)) (leaf 1084509830362490931463398277174)) (.fork (leaf 52615425) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 457335431929)) (leaf 445254361817)) (.fork (leaf 45636067449) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 4571585) (leaf 95115071037483)) (leaf 123705863905425)) (.fork (leaf 51138609226) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 103915728511021)) (leaf 955748349207967563039883952259)) (.fork (leaf 64328477483107) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 405118362349) (leaf 141303419248833)) (leaf 1178595087991454503742496538716)) (.fork (leaf 402165211875) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 69825364418639)) (leaf 4325755)) (.fork (leaf 4588027) (leaf 141304358985967))) (.fork (.fork (leaf 397735486167) (leaf 8246941245443)) (.fork (leaf 138005018599603) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 911196409186092210183895384112)) (leaf 124808194449539)) (.fork (leaf 53330676293661) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506097) (leaf 4555261)) (leaf 473980461859)) (.fork (leaf 85214097530891) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 105015105904783)) (leaf 469282267927)) (.fork (leaf 131403384741935) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4227381)) (leaf 1124119076506712518494186946630)) (.fork (leaf 54532587) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 97318390276241)) (leaf 439079592649)) (.fork (leaf 575) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4325659) (leaf 70927023824991)) (leaf 4407803)) (.fork (leaf 70926889525345) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1049843277800703140339202981928)) (leaf 56892171)) (.fork (leaf 4432411) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 50599947) (leaf 69825498701855)) (.fork (leaf 136905372803303) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 100617059377319) (leaf 53401953))) (.fork (.fork (.fork (leaf 4489723) (leaf 4465183)) (leaf 4358451)) (.fork (leaf 4497955) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 139104664461493)) (leaf 70927023743073)) (.fork (leaf 50763807) (leaf 50386929))) (.fork (.fork (leaf 52617515) (leaf 132507191861423)) (.fork (leaf 122606352326811) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53221707)) (leaf 4407719)) (.fork (leaf 58384725) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 7129)) (leaf 141304224751809)) (.fork (leaf 131407143526567) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 1064700371882249584611597336622)) (leaf 123709890928845)) (.fork (leaf 68727597867061) (leaf 66528440148023))) (.fork (.fork (leaf 107211712913411) (leaf 96217938927759)) (.fork (leaf 132507192058031) (leaf 409682322167))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 7 (by decide)),(monoC false 19 6 (by decide))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 134702859460661)) (leaf 140204578857083)) (.fork (leaf 51407077454) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 403641787113)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4473335) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4538831)) (leaf 53330676293649)) (.fork (leaf 53330676293663) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53975463)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1138976170440675999679115264076)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48895803) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 57285435) (leaf 58384705)) (leaf 4301323)) (.fork (leaf 138003407855771) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 55040553)) (leaf 52435179)) (.fork (leaf 132503030833297) (leaf 141304224751857))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 742796666782183246296282071052)) (.fork (leaf 58186665) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC false 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 443375084243)) (leaf 4588031)) (.fork (leaf 124802288099427) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 54696447) (leaf 57629541)) (leaf 106113677910169)) (.fork (leaf 48856629288) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 30239724216359)) (leaf 127005875314855)) (.fork (leaf 58022805) (leaf 1044890913106860332580175134758))) (.fork (.fork (.fork (leaf 55220799) (leaf 4555257)) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 454113813233)) (leaf 133605897429091)) (.fork (leaf 4292907) (leaf 4440565))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 56515293)) (leaf 48317141)) (.fork (leaf 4424149) (leaf 48715557)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 4260209)) (leaf 4571537)) (.fork (leaf 128108608643271) (leaf 43354087511))) (.fork (.fork (leaf 132503030849709) (leaf 62129722466349)) (.fork (leaf 569) (leaf 48722395174))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC false 8 17 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 66526963769429)) (leaf 134702322458677)) (.fork (leaf 141304224751841) (leaf 4276579))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4260167)) (leaf 414514750211)) (.fork (leaf 53959077) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 50960439)) (leaf 4473241)) (.fork (leaf 51353703) (leaf 51878055))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 56924943)) (leaf 85221614641283)) (.fork (leaf 103915460059181) (leaf 4260151))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 46574649350)) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 55990941))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 437468783299)) (leaf 51541311568)) (.fork (leaf 871577492225609516479488393248) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 97318389293101)) (leaf 4456953)) (.fork (leaf 123709085556881) (leaf 4456911))) (.fork (.fork (leaf 42682916941) (leaf 4227441)) (.fork (leaf 645) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(monoC false 27 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 69827243663455)) (leaf 443509318355)) (.fork (leaf 96214716899367) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 55450203) (leaf 464584073995)) (leaf 87421577486363)) (.fork (leaf 4555177) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141303956119769)) (leaf 53332287299617)) (.fork (leaf 641) (leaf 4555189))) (.fork (.fork (leaf 70926889525313) (leaf 48185458718)) (.fork (leaf 68726792233005) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 141304224686305)) (leaf 1158785629363639204299945443412)) (.fork (leaf 70926889607261) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 418944475919)) (leaf 56351433)) (.fork (leaf 437603017411) (leaf 52058301)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 1208304440598833875863278780520)) (leaf 70926889394241)) (.fork (leaf 4227417) (leaf 22541666230281))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4522493)) (.fork (leaf 54876693) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC false 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 802244385921482852506127581188)) (leaf 58384717)) (.fork (leaf 130303739125805) (leaf 53746059))) (.fork (.fork (.fork (leaf 42817151055) (leaf 443777786579)) (leaf 671)) (.fork (leaf 931005867408065628105368862776) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 2163392811492445440261135065858036871672676356)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 4456873))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 657)) (leaf 62128917192781)) (.fork (leaf 69826572574767) (leaf 46977351692))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 140202833862863)) (leaf 62129454227497)) (.fork (leaf 55528894341157) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 395990442709) (leaf 137997098901595)) (leaf 4522465)) (.fork (leaf 101716973494325) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 64328745918563)) (leaf 99513654485013)) (.fork (leaf 4588017) (leaf 57252663))) (.fork (.fork (leaf 44964896879) (leaf 1049843277800734667185996234792)) (.fork (leaf 49305453) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC false 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 35738356146207)) (leaf 57088803)) (.fork (leaf 461496689413) (leaf 58384695))) (.fork (.fork (.fork (leaf 4227393) (leaf 61029271330831)) (leaf 53582199)) (.fork (leaf 4424129) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 649)) (leaf 405252596461)) (.fork (leaf 1143928535577249675705230868558) (leaf 132506252353743))) (.fork (.fork (.fork (leaf 49796268086) (leaf 50042823)) (leaf 4522419)) (.fork (leaf 615) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4358445)) (leaf 906244044492244896076461097006)) (.fork (leaf 127008828317795) (leaf 49076049))) (.fork (.fork (.fork (leaf 476933612333) (leaf 423642669853)) (leaf 121510062301261)) (.fork (leaf 473846227747) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 53025075)) (leaf 49930502200)) (.fork (leaf 70927023825015) (leaf 55810695))) (.fork (.fork (leaf 88521357598865) (leaf 26941189365777)) (.fork (leaf 4407731) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 57072417)) (leaf 98416693764227)) (.fork (leaf 469013799703) (leaf 52074687))) (.fork (.fork (.fork (leaf 470893077275) (leaf 50780193)) (leaf 4473301)) (.fork (leaf 655) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 96211495673871)) (leaf 141304224555201)) (.fork (leaf 35737416622125) (leaf 4276531))) (.fork (.fork (.fork (leaf 122) (leaf 114912724082765)) (leaf 55827081)) (.fork (leaf 49633173) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4243741)) (leaf 1138976170883411369896697167948)) (.fork (leaf 52254933) (leaf 51140685))) (.fork (.fork (.fork (leaf 4588009) (leaf 135805726941411)) (leaf 4268551)) (.fork (leaf 85214231748619) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 72018481422339)) (leaf 48588161060)) (.fork (leaf 464449839883) (leaf 5014111))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 139103053717709)) (.fork (leaf 457066963705) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(monoC false 28 10 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(monoC false 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC false 29 10 (by decide)),(monoC false 23 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1257824460501553204927940493436)) (leaf 69823350956063)) (.fork (leaf 4334095) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 50419701) (leaf 140203907735783)) (leaf 4227357)) (.fork (leaf 58384761) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 577)) (leaf 55958169)) (.fork (leaf 53823291506) (leaf 55417431))) (.fork (.fork (leaf 4407791) (leaf 1109271653573446052925511303232)) (.fork (leaf 141304358772929) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 67627817787491)) (leaf 130304007577645)) (.fork (leaf 140204578660475) (leaf 466194883345))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1262776220732490710621275799678)) (leaf 51533949)) (.fork (leaf 35737953558581) (leaf 4489729)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 62125695688749)) (leaf 112707257376845)) (.fork (leaf 4407711) (leaf 139104933028021))) (.fork (.fork (leaf 130307497500845) (leaf 62128917192783)) (.fork (leaf 464718308107) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 52642485)) (leaf 70926889607285)) (.fork (leaf 623) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 58039191)) (leaf 53331750412365)) (.fork (leaf 11545476112387) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 127005338443943)) (leaf 396124676821)) (.fork (leaf 911196409186092210184164016208) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 4374827) (leaf 103916265447477)) (leaf 70927023808625)) (.fork (leaf 792339658304644129070137081888) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 123705863954585)) (leaf 35737953542169)) (.fork (leaf 57662313) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224768237)) (leaf 72018749874179)) (.fork (leaf 1223161534459014884902752075886) (leaf 49256295)))) (.fork (.fork (.fork (.fork (leaf 50198970428) (leaf 137996964618331)) (leaf 131407143362735)) (.fork (leaf 99509359501333) (leaf 4587991))) (.fork (.fork (leaf 4440533) (leaf 117110136316053)) (.fork (leaf 50796579) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 9 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 62127843434573)) (leaf 70926620958785)) (.fork (leaf 70927023349823) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 58384681) (leaf 53332555702301)) (leaf 106114751766697)) (.fork (leaf 935920755438411884356153589818) (leaf 130305886871629)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 400688636641)) (leaf 66526426882133)) (.fork (leaf 4489725) (leaf 95119232573485))) (.fork (.fork (leaf 40132468775) (leaf 4538755)) (.fork (leaf 114912724033613) (leaf 51697809))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 625)) (leaf 4260161)) (.fork (leaf 1247920940039705221736103870584) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 50976825) (leaf 54499815)) (leaf 57269049)) (.fork (leaf 414380516099) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 112707257475149)) (leaf 103915996749877)) (.fork (leaf 631) (leaf 29140078338053))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 460288582399)) (.fork (leaf 4497955) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(monoC true 10 4 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926621089889)) (leaf 139103322218701)) (.fork (leaf 123709622509781) (leaf 4358465))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 66524279119897)) (leaf 135805190037671)) (.fork (leaf 583) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 15971647750865510403)) (leaf 140200686117039)) (.fork (leaf 1208302022488926717672722595944) (leaf 463107498759))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 55531042086981)) (leaf 400554402529)) (.fork (leaf 134705007239381) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4538849)) (leaf 106114751766673)) (.fork (leaf 464852542219) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4587983) (leaf 48497367)) (leaf 24740957888517)) (.fork (leaf 35738356211759) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 23641312026627)) (leaf 250)) (.fork (leaf 408071512821) (leaf 125906229502117))) (.fork (.fork (leaf 140202833862871) (leaf 88521357615255)) (.fork (leaf 29140078370853) (leaf 47596229))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 53286355050)) (leaf 58006419)) (.fork (leaf 4473239) (leaf 56498907))) (.fork (.fork (.fork (leaf 42145980485) (leaf 47380054034)) (leaf 14844816416771)) (.fork (leaf 4555201) (leaf 51337317)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 112706183602251)) (leaf 53942691)) (.fork (leaf 122609976598687) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 119307280507017) (leaf 55024167)) (.fork (leaf 139100905971885) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 16084304263614980227)) (leaf 51944013910)) (.fork (leaf 688339998553290462583100424198) (leaf 451160662759))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4456903)) (leaf 113811198828687)) (.fork (leaf 397601252055) (leaf 906244044492249402425136169006)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 106115557138605)) (leaf 85218258313243)) (.fork (leaf 423508435741) (leaf 51132995575837))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53957525620)) (.fork (leaf 137997233119347) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 57 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d741404b83967a1e7c1ac87ef0bda003c5c0c33309352cb65968b2912e600cc28982ab056e08d40b3865116612dae39e8b3b1436285c59f4b69863629dc53a8b690dda24fc29389b916b618cc5b5846c96f72d7c5ac84bf0fa2248c054852712b62cda5bfc83f0c32134c5b98ae715ca2b8429683e516fe2ca44b98b2d15ce2b9411a816716e219441748b3107ee0adc1928513084e093c08b8b7a96ff0aac0198367049e0adc08b8b7d94462d4e1b88b5303a92dee24981d496e7205c5728b7296f3090c3758acf15a620725bbc58b087d2dd640b8b7390f207525b8cb2912e62934524823502ce19445974b6f92462db6293895a96d721cc1d549c7938e080a5b4cb59063602a437686650a4e16ec4ad8a8b042226d25b3c56f0a5a0f94511803306ce093c15b811715c62d9624981d496c722dc2d58268936b239c4da89af1362216c2368075084126d6593880f01ae1cb403a885b136a11b25a0cb2912e608d40b3865116692d865ac8b61097e02a45a089db04c92d0630384bf1246149c05487d116812d865ac84bf0152277c1324b5f8c0e2d660f08b5d8f4208444738b5b16ba26c44da8b5896bb2d7414486c10f420bc4108893f00ea29cc2364b5d81ae10844078b27135e216a5adc9b3136e2d66593885b16af1cb44074b5585560d9c1f24b5389261cd25a8c1ff0e412d2e1ee8a8d16952d3e41f861909a62d34019824f022e14b45a283e5064a0d9c1fb82b7162e0ba25a6c8170ade21e439a8b429697262c017859d169316ec4ed8264968f0eac2364b458296109c2f0849316870dc456e81d4968316ec59b8a8b12b611b41088074967f084c02d4b3d91ca2ce259dc5d516731b5c1e04b37966e276c1324b378b762a2413289dd127d2cd65878b1316670f4452286e49663291c5258b2f87a22c343724b2d921e2cae4488b2992e60c32593c6450a852c963e184de964705a426f4b218dc6137a58fc03709bd2c764a784de963718ac26f4b198412137a58bc4df11b2065a58ac4df04ee065a589c4df0816065a588c4df0ffa065a587c4df0336065a586c4df067a065a585c4df07c61c52584c4df015a1c52583c4df12521c52582c4df0c1e1c52581c5390b912c060fb85c895ff0e242e44afd80a6172257dc8410e292be628f871495ef0dcc38a4af592ae1c52579c6310e292bc6175871495df1e5c38a4aed89021c52575c4150e292ba633d871495cf1c543f6840895cb1c54133840895c71c54386840895c31c544a0840895bf1c54310840895bb1c543c4840895b7137c0d880ca95b3137c1a580ca95af137c00a80ca95ab137c4ca80ca95a71c5438f833895a31c542098338959f1c540668338959b1c544018338959723fc2e44ac985961722563c7730b912b1622f85c8958704642e44ac190a6172255fc52f0b912af60f585c895771a542e44ab98706172255bc04f0b912ad61b485c89567172401a8274956317244a68274955f17243148274955b172423b8274955717240988274955317244318274954f17242a88274954b17241038274954717243578274954317241cd8274953f05240654a9d8ada032a54dc3b301952a6603c80ca952f23c40654a958bbe032a549c3f501952a4606589390ff52a3e06582d50ff52a3606584690ff52a2e06588590ff52a26065853b0ff52a1e065872306712a16065841706712a0e06580d106712a060658809067129fe18c85c894fb0ce40bb80ca94f70ce445480ca94f30ce42cd80ca94ef0ce442a800094eb0ce40f9800094e70ce41c2800094e311140cb4a6f81fe065a536c83b032d29ae28c819694d307440cb4a6786da065a532c03b032d298e4a9819694c318bc0cb4a5f85ce065a52ec069032d296e13d819694b31c6c0cb4a57881e065a52ac197134a137a529c1970d02137a528c32f032d293e0cb88cf09bd29360cb826d09bd292e0cb83ff09bd29260cb894709bd291e0cb82dd09bd29160cb878f09bd290e0cb87a3081129060cb848d081128fe0cb8877081128f61dd82749477022413a4a3991f209d251bc5eb04e928d614e827494671d0c13a4a31918e1022517c5b9081128b6131840894571c242044a29881211ac38a4a278812150438a4a2583f61022511c40904561c52510c19702361fea50fc1970a621fea50ec19703da1fea50dc98904e928660a88274942f21f413a4a158aea09d2509c21d04e928463668274941f0ee413a4a0d91ee09d2505c5e704e9282614b8274940f1cec13a4a0584ea019c2e44a0384ea236c2e44a018b9609d24ffc27504f217224fec2750e2e17224fdc27509c217224fcc275033a17224fbc275134617224fac275018a17224f9c3df04e927c64b487fa93df1fec04380ca93db17a43fd49eb8ff61d0406549e98ff6039406549e78ff613fc06549e58ff60d5c06549e38ff6008c06549e18ff625f406549df8ff60c4c06549dd8ff61f1c06549db8ff612d406549d98ff6048c00049d78ff614fc00049d584ea0bb42e449d3827a09d24e8c86d04e9273e2af8274939b1ae413a49cb8002237c3fd49c980020a0c3fd49c780fa00024e2c5e30001270e00d80009383194c00049bf861e00024dec7bf000126ee0008835067126e60008791067126de0008861067126d6000854f067126ce0008399067126c60008065067126be00088d70671) (ReplayFast.packedGroup 6 0x1b9441f85d118960cb42c5870f087e1e2c336839307ca14b443c81d5111e0cac4da84a304220a945b74ce998762272673c6d510421f2c64d86b7007e0f5c0374ce5829a0d440f24ce39196338636c80c30a9225ba66fc4d31275337617484931276336e39a84d299b3045c41f4be993b62a342dd8cc110092abe3dc83c70fbe005c06e85dd028e0dfc3b588af0a1a03c4049817d06120b1406781e3155e123c3c388ed07e2109412c834d0ce92f762b5804708b2167c5218a3f143627845f78bdd17d217fc1a080cf126a0d8c34d85f505fe129c04286a90862195c44d891703a6335c102830901261434457876b06fe051c2ee80dd002e133412c83f10f0e257414681450b9a0e8c2ad894908fa10441984cd7826e02ec0fc806f0482196c219857b093a0e2c09c83f700da0ba42e68adb08020e8c13e89a699ab134c30c8cd3871615ec219865b048201ba668cacd159e2b442e688dd0746252413e8008999f14b441f4ccb95c20a040c585210d6e326a661ccc309da2012666ca29165a16945118781118633343c088c3037228a459685a51446085c665883e999b20fc0ea8ccb15ba1b1c06f8370999714b43488b4d0df232ae269866d127610fc1748b11162a32aa664cc3f0845331e4d78c1b01d933160fa88ef1401330e2df8943040219241e18b5e9983312421d86d912de152406188cb01a61adc0ec85210aba1064392832d09b21c3c1fd878b02560e4c02f815d0b02241c152802f0cca0f74491810d0a4e2cdc4398b47127e256c1088c81050132fe09c806f11060f5c65ec8210f9532ee264819899730e3c3904cb78666213265ac45b0225320e53f8c82996731e42944cb197961fa2657cbd7032532b60c9832a99570f443728c4b0b1532a61148ca7900a069c39287f09937326c4d7885b08422d8421d86d912de152406188cb01a62012652ca530741328630c84d3102e1b1c348892b131a10fc65086e5189631442c5856f07a2109c588832507ee0ba2651c81313f60a3a650cb0d162a0f441748b2907ee0aac1928367084e0f94296856e993f01243ad4c9d94362e3449781f499372c9c40780d716c210ec36c896f0a92030c46580d31009326662c893e992f248c25f843b192b1b64402896f01a6152446580c29927149c3768264992325bc2a480c31196323e069880498cf319c4d64c8d98fa2132645c33f0252217a644cbe7106d321e61f887b0b6625825adcbfd0fed2d1e4dc8b4716b532165e2828b0e7a0e3a59bc31b0c660dec29389230dda199459b4c7798462aec08a8c769907188c0c64c8194ea26d2638ca7f05b631fc63888c898ff29fc581841f05b61da263ec333135931ee55d8a7f15a22b344648c71109531e63ab892498ef056c3f34c7586a20f12639c8bd067d31c64928757134131be26484ea98db188c3b44c6b8e562ce2634c757039d319e199800e98cb0d1422d800a98c726b4630c33313392da653b8a75127e26e44f18b5b08da2da41d58b3710e6199462e863298bf00fc35b8375050229d44da818b04222dec21d86d912de152406188cb01a620125b7c9db13ba16ec49f866516dd3176491852698b72d6425f843b031531664ad821096bf062c415817916bd315e1e882b716523156155836698a7312c3724b5395c22b945a94c51846a0aac1b383e50a5a20fa627c43f0b160f42626c1d901421f2c41086d512d624ec269856f16e6109c19283f7071615ec219865b0dce04141404c4b92e61942594cb2902cd2cae595809698931f445af4b5981522d625aec84916b9311e3228886967308b459c4c45811e240a621c5f1054531063a48434987f03a44124c3d8a0e071a61dc35d005530e64c38660986f0c5c3e74c35897a05d2619c8a70b3130c612186ea985f0f6c0534c2d923a180a615c2bb0ec530a62268106984f0bbc3cc4c25890e04fa611c86f0ac1308610786bc983f0e9c0394c1d81aa203260dc4f1035d30661a48012982f26443384c15863e1f6a609c4c50305304645b85aa981f094c3804c0d87d602d2605c17f167930264598b3c980f168459e4c058dee2cf2601cb3d077e1722565cacb167930062828b3c97ff070c59e4bfd86b22cf25fdc02716792fe64c18b3c97ef197459e4bf589722cf25f9c17116792fc61428b3c97df2cf43938b3a97db2cf420d8b3a97d72cf44058b3a97d32cf42778b3a97cf2cf40d68b3a97cb2cf41a38b3a97c72cf40088b3a97c32cf44c78b3a97bf2cf43378b3a97bb2cf418e8b3a97b72cf42618b3a97b32cf436f85c897af2cf41e485c897ab173c59e4bd38c8a118c19c4bd18d1a2cea5e7c37d16752f360228b3a979718dc59d4bc985e62cea5e3cb3b005a09d250dca1b16752f1659d866304e92f0e48f8b3a9783181459d4bbf857a2cea5dec76516752eee2278b3a9773042459d4bb7908a2cea5dac1dd16752ece1bb8b3a97632cf43398b3a975f2cf41908b3a975b1f7459d4bab9676131c59e4ba9967622e459e4ba7967616b459e4ba596761c0c59e4ba3967a0fb459d4ba1967602dc59e4b9f967624c459e4b9d9676184c59e4b9b96760b3c59e4b999676259459e4b979676091c13a4b9596761bbc13a49f393e62cea5c9cb3b04c22cf25c8c3f916752e3e05e8b3a971b24f459d4b8b8f062cea5c4c91d0c06031a5c3c6d510421f2c1eb806e970b)) (q (ReplayFast.packedGroup 6 0x15ba56ccaff157a326c2d48c3513ea2b6435b852113c233f40a58291133627d450d89e113b633cc174825f03f233d4082855d10d610645a8832d0e1e1e2c1c984a3054a322457f8abd029e2aa46018abd029e056c1c085bb0a522134332893307de248c220849b16ba20dc3858bef01152aa61c08ce500fd32261e88b2905560d9c1f2852d107d33f62b78427064a02ec0fc8cf5020a157467d82e907ee0e2c2bd8cfc95b30cac5eb82710d0e26b449983ef0a2a21343bb804907021e340a28ad9156934261408a7715ca2b9c640893f03aa20fc59682b70422093c4ad8cd90a4e124c2138325017607e467a884302763424640821114ee34042ae81d91a0e2dfc1c5857b19f934261958bd71a120ba449d84d30cee2dcc01e852d0f1a0f9402483670a522134155893307de2ca422089ad07a209c4601887b19112a9e4b58cec9a2b1d6c68882810a4202843e588210daa25ac3c08b0911862cb415b81b90b4a333c2b78427064a02ec0fc8159054200942cb875d0276345417483f7071615ec219865b048201ba68bc9b113ea251413583cd0c362e544df8a1b125e1bfc4d7871112221ad460a89db136609fc38e806b1482289451389f713820ff41568329186202642e189e117121d5417d8c330d922f2c3f48c3b176e310c2e0823709c616a45288a5503660c8c26582570c2e14d445f89bd0fd6345c4fb89f5157a2bfc00683b50206053424a82d3126607240f2811d081a01241c089970f1a05141d783a30f0e17341f88259099a005c06e85dd042a011c22c859f0cce2fac2ff89350d360bfc04284310cae226c48b8a8710d2146c2ac8411066225243548ad9019e2ad42538be31216139a68bc75b1a2e2a9c5548aab155a2adc55c84d7019e1e1c081832b0e420fc44b382590da2133439f801701ba17740a3837f0ed6092c333874f02c60e5c6568b5f046225bc2a480c3119606ac10689e10a4202843e588210daa25ac584818b165a1694667856f084e0c9405d81f902b20a8401285970eba120c6788804995b0a045668acf15a22b4c573818b0b9a23741d18869165a326c31286830b4a21ac2088ccf189a1564174851b15ae245c4aa83551135345e5af895f022226c44fa894504d60f3430d8b95137e286c49786ff135e1c4448886b5182a276c4d9827f0e3a01ac5208a25144e27dc4e083fd055a0ca461880990b8627845c4875505f630cc3648bcb0fd230ec5db8c43183e06cc19184cb04ae049c45f8c35181a00341da86f5029a12543ea82d312660cd41b5840d150e21a468b8be117c62f945f380cf09ae32b405f85ff05ca08c43ef8935027225bc00b869b0a9203743d780c30bba1b4446581470e7e06ac1bf8021074a1dac0b788af079e00c408085f5026e129c3548cd105020dd430084b70a02089c4b58b09165a1694667856f084e062c5f686b7041a325c5a88b5d17f21c2a68bcb5f029a0b4c19a89e1181a139c2e382a9065608c44b785490186232c68b8ced12d62c2467789b30dfe26c44fa894504d60f342e189e117121254499840d150e21a40d983230996095c30b85350c7a15dc14d84fd02de0f3c080858500c6170411b84e30b52294452a88bf13ee286c4e08b09165a1694667856f084e062c55887a907de0c2c59685890b4a246466785b10ade1dec213869b05fe0214218897b0b220acc1b786b317da0a045668acf15a2173446e83a305be20043f94ab197da040c1408ab10e5e21d431a8acf019e0e8c2ad85cd11ba058c23e839708221a0c3124cef965a25542d28ad7199e0ba42b7893b084e062c2698bed19dd345e35b80d3100934565478a9116220f4441f8b2905560d9c37c8691042e0754689c88f065626d468382109a232b9457381d5107e2cb415b85a5199e2dcc2698d0d12d633b2687c95117de18b2686c7811276230c17481b91622085c1e88d0b8d222ca462a86f89a1329dc53a8be919e62dcc2698619071615ec219865b048201ba683ca8d16de201415285d109460cb41c98d058e1e1e2a681ca1b0aba21ac5a88bf717f21c2c5ae832b1a03248c25f843b111233fe02f880502561c9426c83fa99fb10cc32d824100dd33ee4ed8a8d0b7620146248725087613644448cf987f604ac02f4cf786a2053267ac15905420094451806e99e72c441e88b55907e2ca45aa852c992332441184cf196be08c44b785490186232c4f089db01a61c9443584d9189a0fec174812b151a017c2dd888908763122677cb73050133b601f86d510421f2c1eb806e96132b8c58b8b4105d20aac49d803309a616946678b7497db0c9405d81f902b20a8401289e10a422fb44ed8a8d0b762014624843b1112017c09583fb09b21c94584855c97db0ba41fb838b0af610cc32d824100dd2c2608288a300dd2b666018acb03dd2a1e5438ad315b22c240cf4beb97d62fb455a4a4198621c44488809907fa0ab417d8993147e29045218bad0eaa2edc61986c899a7037c4614cd5864a02ec0fc8159054200942cb89e115c20a043ae85210276335440b8ceb05d20fdc6694cab944628a4596824f19b22d144f087811186037c65587811186037c19280bb03f2056415080250b2e27843ae8521027633ac17483f7071615ec219865b048201ba655c28115ca075441f849310f214b439a8cab07c933ae5468a8f15222c4458a880507a2) (q (ReplayFast.packedGroup 6 0x17c402809f025630141fd883709b2110439289330906136c3908bfb15e6171251fc9b113ea251413583cd0c36289451385c1046e138c4f08a5114aa062c64d86b7183e1c44488879b07fa0ab42ed832913ee27045ca8a3f18762bcc3f48cc903aa2e745d2875b10e230842848b090d6e00fc30084b70a0227d45668ad315ce20fc59682b70b4a14b45b984d31a1a25ac36a8227104204e43e58d0f01420dac0ec82d310d605340db8721069e2ae403f4b098502148405087cb10421b544b58b09165a0adc2d28ae9199e0ba45ba8cde947f326c35b89e1147e2b9c58b8b41107e0a0417482ab0a422a9c6744a3f99361adc4fb89e1165a0adc1278cd9147e0adc4fb89e115ca3444676883f0eb625ac66480db107a311466a8a7714ea2fa46798b7309a618641c5857b0866196c120806e99ab0ba449d84d316e614b41f2836705562cac594809f07a230146018b03106e03ec22082d3126612a426d86dd11a128fe140852115d20ba467484270ade124c0ea8af9107e2d9c29682ab16561694594875b07a2332406d8c03160620f4622809f180a234451f88369453288c5148b2d049e33645a28a4b19361adc66a8cab06e12abe5118ae106e2292c64d86b7007e32ac4b586d510421f2c1eb806e997f278453b8ae51902327c49f81d504220ba45bf849312b60e2c2138bdb03b2157468184530e162e1c4b5893b0cee00f40f88cbe947f136c3ab844099d30c941fb838b0af610cc32d824100dd2ba664d86b70a422a3c5488cf30ade109c19280bb03f2056415080250b2e1d7409d8bd91a270e2c30c84d31a262dd266ec61919b92d464f0818b19361adc6848b2d049e336415b8abd144e00fc4d98b5115ee20fc0ea8493084e2ba44f08a771902327c49f821105d2256c5ed852703b21574680832b15b224ec4b58b8695d30a04574852109d22f6c45e82e90b5e2a3c5488bd296a32af40c58c9b0d6e00fc4f089af165a0adc1278cd902960a444cd8b5113c22b940ea883f0926109c64f82e919d22b9457f8c3f09a619dc5b9803d0a5a1e341f2804906ce0794294884d05560b4c49983ef165211cc22089ad07a21aac601887b17ae28fa674c93b12d61b5441087cb07ae01ba5a8c2810a422d4457f8abd187e33cc674856f05a6109c0f280490f1a00f40378677155e09025a8c2e904be07e40ac82a1004a2f6c213849303aa223c195885b08422d8421d888900be201409583fb09b21c942ae8105114601ba67ec65b0dcd340e1ee831b054a33fe67f858095b32f5c57f8c3f09a619dc5b9803d0a5a1e341f2836705562ca41e88c0310f60bd4294884d12660fbc22089ad147d34265738b17168220fc14082e9055614845ed8aa796ce109a68ac01900792f6e19283f719bb0e2c2bd84330cb63372557c61919af196c1c58ce58af610ca64fca7714ea2fa46798b7309a618641c5857b0866196c66ec24100dd2f765ba87e500793336120806e99970d9c595809e99cf22f43b64bd98af610cc32d824100dd345e2ae886b0e4a1c8426c815b07f616ec0958c4900be10ec444832b17ae2fdc1384ce98ef22a3c5488bd2947f20dc5f3827094830b2441185a90eb222fc4d889f5128a1c4448889090cd2170411b84e3135e303c4ed87cd07b2305435a877113661c74663827f00d630c4614826b079a186c2e1809907fa0ab419482fb024e1bfc49789f7143627840e08503137e27046068b9514820b2441185a90eb226c44fa89450e22244448485c1046e138c4d78c0f13b61f341ec8c150d6a1dc44d9871d198e09fc1fe82ad0cb2264c50d89e10a0626fc5ca88e3124e29445118a3f14862eb45db8ce91a2e062c5118a29165a093c66c8b4517b233541b88cab12d6339a5ecc6b71935345e3f589b113ea25142e0823709c627842d48a51135e1c4448886b5182a276c4d9827f137e290c5ca8a1b07fa0ab44c98a3f175a2edc60f81b30646132c12b85db125e27dc6648d17157a2bfc006810317b2332c4d889f5128a170411b84e313c229445118a29165a093c66c8b45064a1e0466688c301be2f7466e86c715fe2af44fa8b11162a0f44372883f18961a442c5892b087e1f64336875307ca027c2968b4d10f21f940ea803d07e60f4c3c683b519ca327a66ec2e907ee0e2c2bd84330cb609040374bdd93c22f74290828114ea29dc572818b03aa2fa466e4bdd83161adc64d4ccb92d6339c0c54bd995fe28a4596824f148628fc51188bf0dfe286c4f089bf138226f45ca883f06e2045c5708bd9168a135c1928ccb0c2e14d44b3808504420bfc28e869b15d624d42ff4ccb8862195c44d891703a6332c5ee8cd7017e08145578341150a2f6c05883e70b4e0b4c12a81c90e0a2ad453c8bd29a2f26c44fa89450b8208dc27189e10b5229443ad8ccd12d61b5441087cb0316326c35b803f07ae01ba520c8b1187a29045c48a510eaa29bc0288a61186628943648a2718862f2c5db87e910ba30ec68b818b19361adc68a818b19361adc5538aff157a062c4d889f5128a09ac1e6861b144a170411b84e313c216a45288a5507fa0ab4093892f186a26cc6848c9b0d6e27842908ad9162e2d0441f82e905562d9c213832507ee0e2c2bd84330cb609040374ad9993616a44f08b2d056e093c66c814b0522266c56c8d03020a33d40fc80bb04be0c94174842719e6) (ReplayFast.packedGroup 6 0x9040374b0999121d644df81c1137a286c4d889f5128a0ff4156853703ea22fc37f85a9193a2c2466c82c90316326c35b82810a4227846768a2314962d1419280bb03f2056415080250b2e1d7409d8a6119d6205c2698aa694c30ba41fb838b0af610cc32d824100dd33b65ce8b2d0592062c64d86b70502148405087cb10421b544b589af181e276c4d8875913ea251438889110f9a0f644df81c1137a286c1fe82ad0a6e07d461a85c1046e138c13583cd0c36170c34b80990cd2246c3cd83950bb60ca417d8127132627dc4f088230a061dc44d98b8914a2289457482e904be24ec0fc84d302b20a8401285970eba33b45968c9b0d6e148405087cb10421b544b589e105d224ec2698c1b181e30f4537805114ce298459d8d11189933b66768b9d13c2062c1408ae905d2097c0fc8c9b0d6e148461489af199e297c5348a6b1162075c4568cd519b230fc1928cb9084e2bdc5b24cd587ee0e2c5ec4ccf93c2062c1408a2715d20ba464d8c1b1852286c4df89c1172a26cc4d78ccf173a336457f8abd187e097c0fc86b70a4230a44d78c1f19aa2cec4588c2114ca14240eb8c3101f21b246218bcb176e25c461d8ce9084e124c0ea83f3107e01fc67a8b67029a041415582d310d62ca40f2872107a2053c1c04ccf999e336461f8c9b0d6e14844f08ae905d229c45318d1115ee07542498427064a0fdc1c58bd8999f22c40eb8c3101f21b245e587e902c22eb45cc863a99db33b452f80db0eb616946678af915e62dd2676cb2d01421f2c41086d512d624ec2698a27031630a44fb89c1172a26bc67688b103ae30c457c80f9187632c43644aab965a16946674c27984e2a3c5488bd30c2a24cc4bf859295530d4414c4d07900a17445488a8f151a341c1958233136a069c108867f16de0fec56cc2a50256017c2c04d0795222a3c683821113692a9e30c838b17b133b65968c1b14e2298c59d80db189b1d6c2d28ccf16ea3134447864f0aba0cac42d81a70832108433f8b6107f610ec557c12b00be2222688cb9d13c20ba412f81f90d6e148465c83f707162f6265ccd1319b22d7c57f8abd14360c9400c8427007a124c3c681d5111e2bcc1958cf5009208c408281e512de157443582d30a920534061807f195232e259dcc1f16752ba658b8ae9056d322616489af181e276c4d8875913ea251438889110f9a0f644df81c1137a286c1fe82ad0a6e07d445f86ff0b5230d464e85c1046e138c13583cd0b8602e404c866912361e6c1ca85db05f627dc41185030ee22c245968cd9107e30340c58c9b0d6e00fc59e8b730a5a16945738ae515c22b3c61489e1136626bc0ea84930e6a0dc45118b8914a20adc67982e916fe0e2c4028c8919b22b8457281d50926062c64d86b7007e2cf439a8371144626cc53b893f190208444ad85271a2230f4640821116f610ec36c896f0a92030c5738c1b187e1dfc5578a6f14ce0adc6768a7714ea2fa46798aa717b133b65bf838b17b207642ae8d01065608cc59d81a70fe21c944024d118316326c35b89e114a20144688875a9913322466c8ae714460adc57281d50926109c0c58c8104222dec21d86d912de152406189b314ee24fc4ad8527159e326c35b8c1b185226bc55e8bd903b21574680872506561fc411981a719aa22c40eb8c31115a2cec07c8a650d92310c5e58bb712e230ec6768ad9195532263ad8cc901b620f45318a5f0d9222c40eb8c3101f132ae49d896a99ab29a45388b3a967b29dc53a89e109a62cf45f482e9127625ac36a88210f960f5c0374b3d89a618641c58bd896770ea435f8b3b023e2cf2553cb731a1b0e2c26986189613306c4d78c0f13b626c43ac89f5128a1c4448887cd07b230a44df81c1137a286c1fe82ad0a6e07d441185031482183451f4b9d9336344e1488cdf8296336666c824f165b00cc5968b410555327e50d8c211526056c3908bb30a892be64fb8ce9084e15bc41f8b670a5a0aac59585a516521d6c1e88cc901b6300c581883d188a1f1404f8c05106e110449984db01922fec5ff8c010e420cac38584831a022d72684c56f084e2bfc55e8c3f03ca2f641c5861909a619dc5ba803d07e61e340244a2995222a3c3bc8bd2947f16a4164818b19361adc51f8a2912d61b5441087cb014214845578280947f0b240c58c9b0d6e00fc4d789b113ea251438889110d6a1dc460a89db136609fc38e806b1862170411b84e304d60f3430d83fd055a176c37f892f0b5230d44fb89e114a2289451f89b113ea251413583cd0c3628944d7871112221ad43b88c1513b626cc13f8c1f07fa0ab4194892f0b5230d451382c90316326c35b803f13ee27844e08c0d172a26cc6848b2d056e093c66c8b5118762bcc3f481d51796124c2138af913c229dc6408c9f127e20fc10882e912b62f6c29381d90aba340419581bd00de027c1eb8b2b0f960d9c41083e50daa14b44b58b7319bd2be6140852117b60ba46798b7509a6337251fca3f1a122cb415b824f19b2052c148899b197e0a042908af919362a3c5488cf30ade109c19280bb03f2056415080250b2e1d7409d8d130d6e14842bd84330cb609040374af985d2097c5ed81f9084e05642b7849305420754012888f15f2165c41f832b10b62e145b3852d08420aac59585a516c22ca43ad843b07a2332406d888918062c0c41e8c450f8a)))) (q (q (ReplayFast.packedGroup 6 0x2b84572818b19361adc01f8cdd17d20ba45c3896b1276134c5be8cd913ee062c4df81c1137a286c4d889f50eb225141fe82ad0a6e07d437f8c9b0d6e00fc644877113662b9c2d48c9d197e0ada66eccd913ee20fc5728ae1137e07044de8a1b136227d43ac894507fa0ab429b81f50b52278405087cb10421b544b58781118633745118a4b06e22d140ea80df17b621e4174852d16222c541f283d10dca19b46258b7699bb33644fb818b19361adc01f8ae7191226fc0e089bd143626c44fa8759128a0ff4156853703ea1bfc2d48c9d0ee226cc65f82b693ef33644df81c1137a286c4d889f50eb225141fe82ad0a6e07d42d489e105022d944fb8a2314962d145ed82e916222c541e886e5107e312c2c5843f0cda0f942968b4d09a633724fbccd9181a303c16487710a0607044fa8759136225141fe82ad05022d946448c33135e276c38889110f9a0f6461489bf137a286c29b81f50dfe16a461a8c9d0b8208dc271826b079a186c2e180991212176c19489f713c2208c4d98b8914a22dec6188cc711c629043068a25199e28fc07c818b14be22b468384270ade124c55581d515e6193c5a88cb89a0f27841928bdb01760ba40fc8d0702b233ac09d4ccf973a2894606828116ca27844ed89c1172a333c5558cf305d22f6c12f842703f205641508025107e062c5b38c9b05562cac59483d118062c0c4028c9f184e2a9a64fc75b1992036c61d883d188a1f1404f8c05106e110449986870cf2327c08288a300dd333e66789e10ade109c5ed82e9100a0a0419280bb03f2276c54685bb0cee00f40c58af700dd333e30c838b0af610cc32d824100dd32e606d875a99d70a843ae80250b2d327e435872115722fec68b84d494831d644df81c1137a286c4d889f5128a0ff4156853703ea22fc4d78c0f13b61c4448887cd07b20264334882314812bde0ac82a1004a0904451865b020a10cc2ae849d0e4a04e426c81f107f61c2c0958b5d00be248c2c08cc1854a19925bdcb7b084e15bc67982e919822e74689825f03f20e2c29e83f708fe006457b4b7b96f60c9405d81f9071614f430c847f0cee2bde01e821f027201bc24e82410866196a520ca4115ed33ce58b8cf3056d33062bd84330cb609040374b7b8af610cc32d824100dd2cee24e8432991333643ac89bf038226f450d89b113ea25141fe82ad0a6e07d42d48c0f0a061dc41648c0d19122cec5708ae50316326c35b803f167a2df40c58c9b0d6e00fc59e8b73190208445bd843b0db225bc2a480c3136629dc49f895b0a4e2b9c53a89b113ea25141fe82ad024e276c15b8cf316fe0e2c4028bd903b233042ae886b0b76340c680872508a60cac3f8870b17ae2adc5fe87f7066a0b4c383814d193e086259dccd9050226c44fa8759128a26fc0e089bd14360ff4156853703ea16a44f08b3b19d6288c5258b451972333c1744ceb973a26c44fa8759128a09ac1e6861b13ee0ff415689bd038214dc64e8c0f137e286c0fa8c350b5232244f082c90a06208c1948ceb05022be44d889f50eb2251413583cd0c3628942e0823709c627845288281135e303c4ed871112221f341ec83fd055a176c4fb8b11162e0f4415b883f165233cc155856f06ce109c19280bb03f2056415080250b2e1d745148ab715720cac62688170d8e062c3488cfb0df2120c3ad87210f8a014406d4a2985560d9c41f8a2900a21d6c37c86910d8e2f6440b8d0c94530aac1b3883f15ae27dc51482d317d62f6461d838b199218643ad84d30df234225f5c2ab06ce27dc4fa81c9072206445ec838b0c32134c33b8817007a1b1c348892b0df226343ad85f91992036c41e8c45013e017443a814517d603245f08be315692be6174825f03f2056415080250b2e1d744f082e9136227d43ac89450b8208dc27189bf038226f450d83fd055a14dc0fa85a914a226bc60789db0e2224443e683d915f201443ad8aab0ade109c6674af9965a278417489b113ea1d644a2826b079a186c51285c1046e138c4df81c1137a286c1fe82ad0a6e07d42d48a51186a176c4fb88230a061dc41648ccf084e15bc555875b1992062c61d8af8993f327c18081a696cb14845b24a658eae1a9257bcc291862238c0e58a671161333632d8ccc96cb1adc64d818a99732c4458a8c4d07a21b9441f8b4d19ab312c2968a698b160f9421f866c999f0c941fb838b0af610cc32d824100dd3136269861907162f62684c81714c31a443634ceb99b20a044f08b3b19d6288c5258b45064a29845888b1517b20f44372883f0716312c30c858b09a610fc5a6866d1a21298617483f7071615ec219865b048201ba675ca2513c227045ca8ceb144e2af45888b1717b20f4415b883f07162ca4679861909a6205c5ba86c707e61a441da892b029a263416985f914c23422675c2e9184e2a9c2138cea9a230f942964b3b8a421adc64d818a99db2a3c5488cec954f33645138aff157a30fc24981d507e620fc1da8b67029a2cac16981e514c20122675c32507ee0e2c5ec4a6198760f4c3f48bcb013d33b65f4818a991f323c4654c279a261e3401e806f0032090457dc3f719ad2c26601883696b72f5c5ad4c8999b226bc60789db13621d644fa89450e2224443e683d9185227840c58c9b0d6e3224140852116122bec61382e903aa124c213832507ee0e2c2bd84330cb6) (ReplayFast.packedGroup 6 0x1ec681870b095a2cd4686883f009a2bfc3ad86f9015e313410b81d515c60adc4c68b03189d3436680832b17fa2784686820b16ea0f5c0374c4d8d2220fa5bacab717ae1f2c5ba8821099e223c36a87f712d626b462683ef0eb62134182823d009134362568cbf071615ec3a387cb07ae01ba5bac4ad14d21f2c41086d512d624ec5ba84d294532cd41f2852d107d2be65118b45064a18641fb84d305d233545a64b77985e26a2626c4ad166a1e0446181b900f61be46268b11162e0f4415b883f0b16013421f8b76989b0ba449d84d3102e31343634b77931a02ba578caf10cb617bc5bb4af1848201ba604c4c903453246241872095ef2b345678ad119b228fc21e4d1793c233cc17484330af60e2c1fb8325084e325c64f81f902b217bc105849d155630d450d875b157a16cc68b82cd02722bdc0ea8ae3107e0adc5b38ca119220aaa68bc9e1193e07e40ac85ef041616cc55e8cf305d210cc2bd838b07ee0c942138c9719be344c50d89db007a345c6048d109a2f0dc40ea8ae3107e0adc5b38ca105562ca41e88c031912321c43d880517ce30140f2884d0226027c16983ef04aa0f144d6800b193621ac6628c230b6e135421c8d1715e220b257bc9e119e60ba41fb8b450649309e5b984d2954f15bc213832513c2327c0fc81590542009412088a30cb610cc2bd838b0c320fdc26982e916e62a345478a9105022014082855d0e4a13641fd812b00be16041528b6f042226d264fc0bb173a0c94174842719e615ba675cc410db92d465ce81f902b217bc32d824100dd2cf62bd874704152d0659585f916822cf415b4d119a2220fa65ccbb719512bce402872509b1341e04f83d1165217e25c3c66d07ca2e1a5becb7d00dd297e35d8bf096fb27841748b9d03f2056415080250482228c32d84330bde15ec105838b16fe0fdc1408325020a109c2b78aab16fa0c143ad8a3316892df6219857b07160fdc19284270ade2aac64b8b9d03f2127409c81590bde082c5c689cf143615340fa8c35129628144f08b7d146607543ad8ae3099e2af441f82b716ce32841558b2b19212df6219857b07160fdc5a2832499232ca41e88c03181632442948933088220dc365814f013e2df46624c91943601244b083d3047a3242644cc03157a21ec6448c869923053c195809f192221ac6624a3f98ea1822667c57b0866196c120806e948329045228a47166a0f944f08ccf162a2c5c37282b7107e1ef41e5843f131a24ac34886c7102e134c30c838b17b1333e1748ccf0a5a20fa667c56f084e0c941fb838b0af610cc32d824100dd290625680a10f96208436a896b13c22d0c4f08cbf071615ec219865b048201ba59ac4ad046a0aac3368367087e0adc1e5858b0f7a2cd25f4c42719be15bc1b88adf17d132fe534856f084e0c9430c83f709a60ba440b8cbf0d8d336622b8ab3021d344e6898018965b2cb42d24b5f84622d7a5a2ccd916892e765ce825e99bf337c2f04c9799b2124a681c1d90aba340c4d98b5d08a6325c35b8521050229dc64c8c8098a331444194b5399b2288c5a94b699256263415b4d0183b2157420c832d0e1e1e2c1c984a31922340415286b70a4e14841408c8118b22da2663c2811863148435b4b7b8666145a5c4c45b0005298e61c865f14c60712662c72102da0e3a5bbc30504152fa615b8b3d907e0d9c6884b4f8af62d3c1c54cbf96222c5c1e882b7107e162c348843f131a24aa5b2c6d908762d84210885a989b1a4441f4d158f960f5a604cb9d1a26097c0fc8159086617bc2bd820b0716302468a83f698a31b943de86e0993b04a419d49f793ee07042818c9d18a2288c5ca89bd137e313450d89e116ca278423a8cbf168625ac59e86d510421f2c66183a506ea0f5c0374b3d8502062c64d8b3d007e1ada5b2ca0111de07d42a68b31087e19b41f28b65050229d453b8ae115ca062c1b881d5107e326c5f4852d0d6e0ba443c8b77007d31466288a3b172a26f44df8503038227dc66282ad0f0a28925bbc0df0c02230c25b82d70a0218fc0464a8789a624ec4b586d510421f2c1eb806e985b30b45434c9199222d7a628c9bd14362e5428189f7140211d42568c9d16ca0a04573818b056e326c62886b716e62cf401f4bdb883a15f40ed4c9d972a26f44df8503038227dc6268a1b13c202843e588210daa25ac64e8b430a9a11d40fa88ef140132765ca89bd137e140c0e089f7189a327266aca4b16222c541e886e519aa20fa5a1c7811186288c5a18a4b197e134c49d82e916222c541e886e5107e1ef434886e1125620cc3ec4b4383721b1c10b80df168532fe598843f0cda0f945118b4d170f14b441f4b31895a0f2c2c587bd1661313650d8a3d0b5228040fa85550d8a119264ec9f70382140c5ca89bd137e286c64e8b95137a286c4778a0108ea12b44f08c4d05d22e1c2b78427064a0fdc1c5857b0866196c120806e993b07d429b8465055a08dc3c28555140228ec5124b2f887e0f2c2c587bd165d30263538abd15be0adc1b382ab16520f446018c8710f63024644c113106e26c612a85fa969f27845a74b7d90d6326a662ca1b0a6e0e746624a6998a20adc5878a69107d2e1e62882b7107e2c3c534c52d14d20f4266ec6f90eb531365888b1707a20adc41f858b087e263449586910d8e205c62649f799b227844fb8a7514ee)) (q (ReplayFast.packedGroup 6 0x9ba5a3cc81042229dc53a863312b621cc5a3893e96c326bc5b0843b0315317e61d88fa9973308c2db4c6d95a22b346364cc595a22b3c614850a96cf30bc5698acd0242301c3ca4b45884e2d145b3883e98cf30745eb8c1118ce1fba5b2c5d1065929a65278a4d149229a2644cc1f10e12d665ac8264965729ec53e85709893305c1124b49978a03ac50481fe98b7062c546843b18b631245a44ca199ce06a25f2c6d317ca23f2661cc19008528ae4ad856495f701641c68c4696a31e044b54cfb8daa208256bc9f30405332e66582b6997b028436a8cbc95b730a45678ad1054d2d6e60e8b5a98db2bfc6364b738ade109c19280bb03f2056415080250b2e210c3ae86e70502196c5b9843309a615ec30c838a935f035c210880f10b626bc5934ae9944629a65348b3596aa314a598cb3116692d3e26c8cf999f21602514c31b0dda099268bca3506a6036a625cacb18461f9a62acad1159a2c0c2eb876896e3293c5b88c55056d2db60ec855c96df326c0c54b3795222a3c546831b166e2dbc4398265168e1bb45b6893e966701845d287b696532c5458882351652312c5994ce381a6338a5a0c45b0689319e63387f696b71e7c5ad4b3f9436308c5048bbd085e2cfa5a6c40317ce2342685c9c7125a07f2578cc3f15fe096c0418960955730fc57f825b11ea25825c3cbd70fee319c5b14a6594ca073a553c86b0e412df611a85f8993f2b2c2db81250fcd2896601841f160620da52ec15d120d34066118acb0fce0d9426a4cd786661fd25c2c2e9173a07e40ac82a1004a165c4218b850dce2dfc66b4b55961a2c4c1e88b55056d32de65b87f4989b2ae40ad8c4c9483308c565849f0106096c26a896119ab32d40054be9887631242dd4b4594462d125b3cb6717d12c5e41f8b170a5a33541f24aaf87f62abc1954b8d86a2028a66acb1519aa291452386e5056e312c679c367046a0aaa66accd519e533b621f83cb0b161ef459949cf8d22085a607c2ad000e294259cc81709a531ae2928c6a93ef27dc2928b390e561d64258875f0382208c2818c0f0ee20b2460689cf143627845ca8ced13ee149459c872b112e1d7c0e08503181e0b2460689cf171a286c5208d01148e28e452e81f50a6e0ab43c28a249a0334044f08af9071615ec219865b048201ba680c18b13c234044f08c9f03f205644e78b8d143615344a581f516fa2a9c5c38aab19e60ba4578875b1466342c32d84330af60e2c1fb8b450649342e120806e970f2e1c5198d0b0cb610cc2bd838b0c322d342694d0b848201ba5c3c56f084e0c944f08b87193e07e40ac865b086617bc2bd820b07160c1430c83f70eb6134c174883f102e2c4458b86c707a2342c15b4b87848201ba553caa700de278467982e9170e2d0464f81f902b20a840128a050482228c32d84330af60e2c1fb8b7f064a0a040828d1714662d12553caa700dd2df65be8a2919e62c5c15b8b1107a22ca41558367107e205c5b986c710f20a0434886f919e615bc2138325017607e40ac8b1107a22ca41558b4f14660754574875b07e62af403782a1004a2b6c56b82411146196c08285ef0aba082c67d8305065603bc5eb823d02be32ec0c94b4f969e10cc32d824100dd28a62698619071615ec219865b048201ba5bec9e105d22e344e78a1b0a9a07d45be82cd14522d4410587b500de00f41208d1315f528a65be8a05145228ac5198cc300de2f445c689cf143615340fa82cd13c20ba45ce81f902b20a840128c35066e252c4d782411146196c219857b071614f45bf83f705020c946898105084e00f42ae856f192e2aac0ea875b15c62af441f82b716ce32841558b2b16520f446018c89190e21ec5f38c0502262d9404f825512de002c2a3854919360174061886b06f2331423f8c230c1612bc26a8cb9060d330e4f082e9173a07e40ac820b0bde196c120806e945301bc4f082e90482196c219857b07160fdc5a283249a0312b465f838b0af610cc32d824100dd29064e78b951436140c4fb852516721cac3ac8a0108ea2902676cced05d234045238a29148e273c5c68a1b147229740fa8537055a1e145124a29940211d4514818b19860e9462f8beb0a420a045b98a8697d71adc64d4d0193c233b41748d0117d63424290828116a6134c49d896b0daa2dd25f5c9e119da0ba45f58a33168614841408ae106e22dd436a896b1276134c5728735192e07525a1c18b0d6e326a680c9e1139e286c5ca8a01073a1ac423a82ad1222001c4758d01168625ac36a88210f96330c1d28c5f07ae01ba680c9e114a2062c2568a6913c233b41748cc31a02340c1d2832b0e16317c5eb8ab717fa343461f8cc901b630ec62284b30f8a09c44d683ef133a2f842b7842709a619dc5b9803d050214841068721159622d42db4be1927625ac36a88210f960f5c0374d0983161adc64d4b759042330c1d28c5f0f960f5c0374c4d959631325f5c18b140a330c1d28c5f17d60f5c0374c4d984614ac3f34beb99da278417487cb10421b544b5893b09a62fac5c689cf1436278467682e91a020cac681870b17fa1f2c626838b0af61d1c1058b750a9a07d461a8af70502148435b8c9a97d71d6c5558b730502148435b8c9a95ef16cc1828af6989b2dfc14085210d6e326a686c9e119da0ba466183a518be180425b8501011a18fc16b88c30372) (q (ReplayFast.packedGroup 6 0x311a60bcac1182e2e0a60ecac1183a2e1a6a7c05908da216c49f837b1a9d2bde02c846d10b618740208af69bd72f14611835f0a89290661f8abd1481321e57e8abd190d27d64fa86c50b8225126f4cb990a961a5c31d4b0994a604a44898b089bcf27d4060818f128937965cc89010a6618ea6f1c9f5120223344a24de193ea17f41fe8944944f27d42ab871112893476529875708822c22582cb050eae19ac68e4b0b96161d5c37e80b0972f2e5c0d28a269bbf2e5c0ca8a269bbb294c1578b089bb7294c04d8b0899d7294c2fd8b0895571e3455e8aaa982b2a0c60a82b8960f2c1c6754dd9987a119a4e3c9f3183a271a642ca17184632126ebcc25100d375661a8ad50ac5374e5e28c230d4537465e28c2300b5373e5e28c23071d37365e28c2303fd372e5e28c230a8937265418c150891371e6118acb09a937166118acb1189370e5eb8c1d0fed32be60e8cae9b832f5c60e88d29b7f30745eb82709b7b30745eb84dc99072b246088c829b770164236885b0c66353a5abc85b11ce2d5a5b9c805034e2dcc2e8867e96cb20145b98b649a0b0cac682839309452d7e1958b5f01861522660c18b198216ea5f4cbe90315297652e818a9b73062c152831a9b6f062c21d84be9b6b0994385859d08a52d76132870b0dda2d726d9c2650b3a0432679ccf3056d337e1b8803d0e6a1f92686c37105d2337c6864cdb99b60dc2669ccd306e12d0e174847f168624ec02a4d1385d200f468983f696770ba42138d0c995732ac1744d039a060b5c1744b858272082c5c2888301cd2dd65ba822702712d1609c8b4516752ca659485ef04152d4e140806f16a6228c0824cfd850233f40824db1805e16ea628cc5107a12df65be809e973b2e7429e847e9a2b1a7c23f4b2780de345459349cf907e273c0ea4b2d907e1d6c596852c94c3298441f4daf90f2075264bcc9703a936b601e84270ced26ee01e88170fc932464dd8c9094031b142aa8a009b571b141d84da98a9601c258cc1290f262c6252fc12914bd369e09489aa9b4b04a44404ab588b603dc55a4bd388b61c145e94da388b615e26d0c45b05f1367e22d83e09b3b0ccc1114d9b86661c626ccc333047d365e0608135140127b606087b113d9294648087ff14a1365648088671401364e480861e952713942688a929b2313940c28bd29b1f13944524ca586a200746524d8d86a2154c58c49ef86a20bdc4f74d8b86a21c1c5494d8986a20f5250dc55710ae286a6c3c70b048a0b026c2c70b07ba114a6c1c70b12462d72515c93f0c3a0dec0a049af927e187451589ae9b031d5c4328b1897e31d5c4708bf09aff1d5c28a8ab49afb1d5c12e8a929af71d5c30a8bd29af31d5c3ce4bc78d122f1a6bbc1a114a12eb61708bac9aeb11d45004d738efa286a6b8c537143535be2a68a1a9adb054c4f64d6b893227b26b4c42b1949359e0998b189acb0b8c58c4d6388f22c626b0c04b13dd357e0c48a929abb16d45494d5b91822a4a6acc5af17a5355e3ec892a9aab06e44614d538f9602826a8c3dd02192d7e4b78b5e95ef122457b4d4f90e62bde1d58b5698e330446384bbf983a2efa63dcc1118f52bc655e8af09a2f30fc68b4c2998522bda6a6cc3f12c1352e61f868e9a9330fc31c4d47987e0e026a2cc3900b9350e61c83029a8330a421e4d3f98521d3269ecc11119134ee60885bc9a7330443f74d3793aa121269acc3b053d27be4f787a6983f307c2914c4398861292617cc2f08f534ce61c86469a6330e43d94d2f982e0ef2696cc39094134ae60b85ec9a53310c4b84d2798861712692cc430191348e61c89849a4330e41ad4d1f98860c1a68ecbb10fad346e61f80da9a3330fc27a4ab19872197a677cc3900512fb661f8730944f289c3f44cd198222212678cc3f009132b6608818c994b29544bb4be1978a2f8265ccacb19712d266118b489437286c0fa4ad7983a2b5a64fcc23193d2dae6118b6a9a1f30bc6874b4d98862d325f2cc1717c92f1e5e38ca49667310c5994ca3987e328a63bcacb18ed2d6e5608b5a989b2fe46264cbf95f232fa543ca8707192ab65658bf91971342e61f82f4977f27cc5df8d0a996311746088ad1159a17cc63849b18272220c4104a2594a62b445668c7f144a26c41f04cf588b6160a674cc170b7a003c1a2833308b6126c2a388fd153a1eca5f0cc2300b608bc2a24ad998761d125b3cbd516cd28a65a3852714520a940c54b37983e1d825a5cac90c4629fc5b14c31983e112a671cce30d6e20140ec85210aba30c45a587250422043426c8b3707f62b640c54b4f95fe212a630cc610fe92d2e4028b4b0e4a2d3c3a54cc986661ba24d7c289135d2976387878b072629725a9c02505422ca60ac8b4583f22e765ce80bb064a2d141558b29084e2d4c2b74d0d864a0fda671c80519c6316a681c63f168702345bac501170b12dc3008b2696e704ec4ddc9bb16e629a45c24b5394d20ba24ddcb1716e52c9e01f86b716dd326e64d86b70a4229dc1404c9b9936062a598c66d166210fa618cc810501316662c8c31164d316653a8280964f326c0c54b5796ae2c9a57cca47149e2be2684cd0918b226ec4da4d09937224fc543ca871a12032c43f83389a1334243fd87c901953426000889f06712a1e5438d090002165419c4d098ff60c540654a878196055419c4beb9886) (ReplayFast.packedGroup 6 0x395e5348b171a222b9c62b8cf316aa314c73f8cf915e615740ec8d5319f632ac5b28b3112962dfc1c58c3317762f8450b8a0f165a34145818cb31c02038404089b11996175c5ff8e56996729dc53a8ad1159a117463f8d9f1ab539fe6888b3112962c5c5bf838b18662d1c5698acd1c2e39ac7368b8b08ba045473f8bbb17c227e45048a171ade31ac5968c350dfe29fc49786231cb238040558b7516f6343a73fcce516de2a9c66681d89d032b9c73e8d1119e62cc458b8a69148a314c7438e8116fe2cc46198b6f168e2b445668e7f19f2385c7358e6d1d0a2a5422e8a9b022a324455381d91aa633ec53f862315fe39a44258e010c1225d45548cb29d032cb47408a3519f22dbc5a38ae515c2385c735845d022a324455381d91aa633ec7348e01016638145e68dfc9d032d9452e8b7f071630cc5a38ae714ee29d45798b250aba0454126818103b2357c7318d531b4e33ec6558e0101c225d404089b11a2a332c603883117f617945f54cb396f2345273fcb7f07163394579855d199a0762743cae71a2233cc5228c5316ca2cc458b8a6918662d1c74389fb1406282450b8a0f18d62cb43118aff1cfe3a1470b8d051d0632cc71e4e7f96ca29745988b4715ce39b467c8d0515e615740ec8d5319f632ac6598e3d1cfd3a1e6888b6514ba262c598894b168e3a1c61a8e811ba2373c5d28ba317762f1c4ff8a3d1ade31ac6498db5104e079c6d84e8795ce34446798b3112962c5c7438d4516fe0e2c72d4d4583b215745798cf91cda2eec6e88e270c462cb2743cae71a2233cc5228c5316ca2974598894b162e2dfc1c58c33168e29dc5698a75159a3a1c6a28b7f07162cc44a584fb1ba22eec7368cf915e6157472d81d89a8b38042d1845d1cd6362c7318cf906d60e445dd8af31a1e37442ae8c4503b235146a981df19f626c43e08d149d0f2c5c5348cab19f6354c0ec855d19fd3a162d48e769d0729dc53a8cf915e615740ec8d5319f632ac700845d1556339c6af4cb399e629146298bb11792332c39c8bff037a38aa740cae71a2233cc5228c5316ca29745988b1714d22d1c62284fb1c4e2cb47408a7714ea32cc67c8af30aba07646a98cfb1956380422e8d5b196a2aaa659cac9168e2b445668e17171635bc4ea89d304b6188c57f884b19663532740ce6d19f22bcc2ae81d91aa633ec6558e7f9c022b562d1845d1cc539b65a38db91cd6079c6c24e7d984e18641c58ce51cfa39b456a8e7f184e18641c58ce516de32ac6668df89cff33ec6a98b6f1bf2309c7124e7d937611746fb8e249cf70fa473ccbcf178d39de5c589d31add39d651e8bc69cbb214449681fc98a32e8c6b74e739ba2283c5798aae9cdb309c30c838b19ca30cc5698acd1cda07646a98cfb1ce62a3454a81e7153632ac62880e112ea2dd472e8d149ce7309c30c838b19ca37dc7124e71962a2c44737ce6519e539b6613855d1cd233ec6a98c2716de37e47124e659cca315a735cb471cce317267fcb6f1cd233ec6a98df91c4939a67348a8d19fe32aa734cb4718ba2bcc67c8e679982276c70b4d079a0e2df4732ca4518a5398e4c58db51b0a276c6d84bbf940e2efa730c9d3125e35ba72fca09104e373a627cc53189d338e5b78df919c630cc5698acd01c225d45ba8b431cbb343c5bc8aa906d5396e6728ccc9c9b2b945708e4c9cb32b445668aff0ed12cbe25684fb06222cba72bcc5719961b2c60281bd1a3a136c6924e55984e2b9457084fb06222ba464b8cda997b32f40ec4e5399f236e2728c9c51a9d393e53b8c8115ef28ac4d989b713722bda726ca231bfb325c66d4e0195ca38025b6cd5316da2bca5bacb7f07162dbc5ba89b11bfa32aa725c6931a9d334e4e78ae515c2334a4ddc9cf15ca36bc4dd49cf96de2d446818cfb1bf930be5698acd181630ba6aacd5515ca273a724cce51999391e1198dbc9c8b2a2c5448d7a9c872b7466d4af995f22d542b74e4194d215ba71fca13142e2c945574e3d8c2213ec5e34e3b97fe36f271cc49f1b8d38de4478dbc9c6b2b8c64b4e338e72332a718c9e113ce33045ac4e2f86be3732592cc9115e52c865908b251a8538b65468d8c9c57349465b8d0a9c532af42d98cf09c4f1f140dd8b349c4b2c9c67d861919560e2c6718ce51999388e6608b589c4336e45ae4e1f96d2298270ec1f11c3726c45934e198ba6348270bcdb91925385651b8d749c2736c46494e0f9b72383a708cbe91b6e276c5ac4e0f96ba382c6c14e0d936626dc6dd4e0b93b63302681cb511a0633ec6a98ce29c1320f46ef4e0797a2377a702c353178d33b62568cec99a7288c6d78cd29c07313c5258c529c03325c6d64dff991e33826fecd531bf1314667e8b471be6262c4f08db49aaf29845c3cb87149e29345248d5716d22c3c5898c509bf727846db8b589bf30764663855d19ff33fc5144a7394e6315a6fbc9e116b237cc4f38db119262d1c67e8cc10aba33fa6f8ccf919fa37c26faca4d14922df46838a73961a314a4d7c9af14e61874319814094e729cc4da4df396ca29726f8c55d15e537be6d88d849b872fdc6e14ded97ee2adc11982291b86318c6254a2993c228a2623cdb9192527a64f589e9150e07f46234b87949a29242568b2e97072e0c4f489e713c236e46608a8b151226d46498c98970727845ac4ce99872213c6744c4780b2))))) (q (q (q (ReplayFast.packedGroup 6 0x357c7318cb51cee3a1461a86ff18ae321c57e8b0918162e1254ccdf7184e2c5c5bf838b19ca2dbc5538ccd03b12aa64ed8c271a222cc450f898b1aa2394c6d88c910ede14ac7008d8719a32e2c7304b2f997a277c4ee8df7184e344459886ad165e27346688c271a222cc446a86ad162e2dfc1c58e4d16ca2b9c6798df3143e262c5a38aa9153227dc730892f171e2e2c5588a63188a314c5aa835312f22cb466589c50a562b1c5fd8d871b0a371c7288db90016284465a8d05037a2bfc66749c596de2d1c5b08c91154e2c9472981d919f239446a98db9140628444d88d85155e2d9c0de8aff04b620e465a8d4693ef2aa46138b1716fe0e2c6728b6f1c021dbc5538ccd03b133466358a0b19a227dc4e281fc965f309c58b8b7f071633947278e530aba33340ec4ccf84b6351a554c9db184e2c5c5bf838b19ca2d1c62e8cc119f22bcc2ae8ccd03b132f65a38e17184e33e4579855d03b22c5c5bf838b19ca3332725ca771c95338e5928cf89bef309c6888b3112962b9c7268cf31bee380472a8ce31a8a31447278e530aba2a540ec4ce3984e2c5c5bf838b19ca2d1c70b8cf915e6157466681d8952b309c58b8b7f071633946664d45816624bc5aa8c6b1a8a314a6fbcdf7184e2c5c5bf838b19ca39344278a9514b636e467c8af30aba33340ec4a95968e2a5470b4e7d984e393452d8db919f22bcc2ae81d9162e2dfc1c58ce519992a566138cf915e6157454a81d89bef309c58b8b7f071633945a38c5d1bee276c6608cf915e6157466681d89bef2d1c70b8cf915e615740ec8df7184d2c465de8be11ba2314c00f8b549be72dbc6f989e1162239f46718cbd1cd633e45548ce30c320e2c6674aa983b215745794cbd951a045465e4ce3984e2c5c6718cf915e6157455481d899c72c4473e8c27162e2dfc1c58ce516de39ac08a8aa7199a076273ece7d19c637ca72bccab15e63a1e67d8c810ab9338e4f08e24997b32ac65e8aa69903354c0ec4e7d984e2c5c5bf838b19ca39f46138b17190233e4579855d19c60762640cc27162e2dfc1c58ce516222dbc735876f154e33340ec4e7d9c0239f467c8af30aba33340ec4e7d9cfa029458b8b7f071633946888b31162237cc4ee8b6f168e29dc6408db91cd6354451589cd1ade2e2c6c2852b154e33340ec4b11962237cc72689e11c492c466f989e11c4a2c446138b171d0e395c7368cf915e6157455481d895ab287c56a8b46962337cc4f08b111c49394e6a88af31ca529466738d4c962337cc73e8c27162e34445bf8b31071633945888e0102e602946288e4f1aa236e467c8af30aba364e66681d898a3252c50a89cd18a23742588cc271be62c446138b1716fe0e2c6728ccc962307642ae8af319f236e4735884f14b5293e61a84f31ade2e3c4d84a5b9a222cc44a58ae719e627745a38a77190235446c28a2b17162eec50a89cd1ade37445f08a5b16692db63048c751a7d2de663c86a49be72d1c70b8cf91be62de46138619071633946664cd399a639345348cfb16d92de65a38e1719f22c5c5798b7f0aba0e2c0ec8ce51999338e5bf838b19ca333273ece7d19c62de45278b7913b6287c6a88db91b6233e45468af316fe15741c581d919ca3332527c9e115ce273c6aa8a4f16d22d1c7278a15139a394435686410d4225b45988b111b26344467c8db91cd629446c2884f13762cbc6e88dcf1746286c059892f181e03ac6354a519b2627845c58bbb143637445f08a5b14a133b67138dd096f32d1c70b8cf916f233b46138b1716fe0e2c6728ccc99db18641c58ce519992de60ec855d15e529a65348b1719552a5658b8b7f071633946664df7962e2dfc1c58ce51999287e5b28a5c99c7338c67c8a1f1be707642ae8af2943f2b9c4e78d551cfa293c5b48ce319f22c4446a8c33168e354c67d8a1f184e2c5c5bf838b19ca333250fc6191cd238941c58c91143e278450e8a691be633944c58df715322a5454d852b0ede36d44dd8975010233bc68a8df5188a2de45fd86cf18122ae46e34e4b8ee2392a58ac5b31a812c464e78d5516622e1c6888af3184e15740ec8d5319f632ac5888b1519d9338e57389cf1aaa39f45278b6918662dbc5a38a291b72385c7358d51151a2a6454a8a9b1c9e27346718e6b151a2dfc73e8db91aa2393c5a38e171452293c6198b6f0d5a394450c8a0b18d62dd47308b8b1b0a14ac5538ddd03b1338e2568b311a22309c6558cfb1aa60764553852b0ede36144dd8b8b12ea02046718b4316fa30d45bc8bfb14361b3c4b68c091ca2280c50c8dc705fa33726eec38b19ca33325baca8d16fe0e2c5b78b4715ce2b4c5668b75184e38046888b2d0ede213c57f8aa71b0a076473b8e851aa630d437f8c571362302c43d8ddc96eb2a345b78b4715ce2b4c5668cab19f6354c0ec8aa70a561dbc6c289bb1cee3a146888b2d186a1bfc62b8aff16ea302c0a78ddd9a1e2dec6ee4a4f939e2dbc5a38ae515c2293c5118cd31c9a325c58b8d1119562cc467d86ad1aa607642ae8af319f236e470b8e6b1aa2393c7288a1514162a9c635852b1b0a2e2c3b78e6119bd39464e689df13ba29dc66889f71ca139f673e8a69162e3a047268cab19f6354c0ec855d19fd3a0673e8d11162e2b9c6798e8116aa314c73f8cf915e6157455481d89a8b28240758dce95532dfc1c58ce51999) (ReplayFast.packedGroup 6 0x30cc700878d15fe3a0c6138d1116620cdc4a58ae71c9a33cc58b8b7f1d0e2d846708a7714ea33ec74c82490de231e46c78a9316ea339c3528aab1a9a342c6298b190e6e206461d841f1a862c242168a9d17622f9c5ef8c051a2a2cdc6658b110c16324474a8d1e9417354c0ec855d1ca62bcc7278cf9141636e452d8aa716ea09241638cd915e2377254cca971c023a1c7408e1d984e34445988e831bee38043568b1716fe0e2c5a38e1d1d0638046138b1716fe0e2c67281f11c9636e467c8af30aba33340ec4e1d9362354c0ec855d1ca62bcc7448cf9036a38746dc8e771b09392e4ef89dd168e35446c28e4b1c9d2c465048b10952f38043c68e83184e2a5c5328b26952f38043c68e8315ce39346138d1119e63a1c5688acd152e1e346138b1715ce1bc463c8ce70d4a2aac54c4a9799b23a6420f8d5318ae0764522855d18a62bcc5558cf9196a39ac2a38a969d331e3457f8b1716fe0e2c6888b3115a22b3466c884b13aa293a645cc8b155929966888b311bee274c58b8b7f07163a1c5698acd149e29944d84e97852a086c7324e7f9cfe33ca74acbb7194d303e6078d849d272d546e780eb18a53a4601c8e8f9816376a746cc27162e2dfc1c58ce516de2a9c66681d894cb34b45328d0e9d172ae45ba4a5b9d0638046138d111662252c5738e4d19e62c446078a5a95b7393c0b28e889cb7344459886ad162e2dfc1c58e4f1cb603cc59e8b26990f0b1c0af8c27162e2b9c2d98c8715b6211c6b24df793a637da744ce4f1416396e7288e4e9cff21ec47a8e6499ff31146138d111662252c5738e4d19e628245888dcf199603ac14a8c529917322c6984e8194fe1c4c5648c27162e2b9c74085f3196234f433e81a918ca3632740cc27162e2b9c53b8a7515a22b346ad8a931b3e32d463f8aab1ac931966738aaa99bf337c2f9815b18ca34f266fcc27162e29dc53a8d5b1abe2d046398d3d08523712632cc651b8933a63898ac9182217cc6744ae9946e309c6888b310ff22b945708a0d192e336c41e8bcb1bbe34645f687e1070e2f1c5744dfd907a37f26f7c655178d2d0e6138d111662252c5738e4d19e6287c5a38ced168637ba5dfcc271a222cc40978ae515c22e2c5df4b7d98ca32e25a1ce271cbd2c565648b150122057c6378d3c9d073a0c6138b1716fe0e2c6728af30aba33340ec4ccf999e33ca6eec41f1ac92dd66138b1714ee29d46048a9302b63712607c2d1199530a66138b1716fe0e2c6728ccc953334b420f8b18999f0edc24b8e6499db285c6764a3f8b1e195459a4a9788a234c2659ca1716212e2e2238dfc9d0733e470b8b4696f32de46964e6d97ee32e26f9c1d9154d39c60598a35178d2aa66158cd89d0f3a1c55489e11c493a1e6138b1716fe0e2c6728e8715e6157466681d89d0f39346138e871ce22cb45738d1119e62cc44a58df318d628347368ced162e2dfc1c58ce516de33e47358115154e33340ec4ad589660d4c59a4ced977633b2736ce71184e2cb46f98c6b141a3444598894b15ce39346798aa91d0e39b456a8e8319f238045928e5516d635146e78ba5174603ac6b78c5313fe38145aa4df3984e34445988ae71c9a2c5c5548e871be62e2c7428e6118ae32cc7004df39be633e46138d111662252c7388b2d15523a1c56a8e831c022c947308ba316d537ce6138d1116622aa47438e6b1cda11745c58e611c0139c65548e7113c23892738caa91d0e29dc53a8c27162e34445988e711be62e2c7308b4f049231bc5498a97181a320a6f9ce71184e2c5c5bf838b1a222cc446a894b15ce39346798aa91d0e37cc7368cf915e615740ec8d531d062c9472a8d451562348461584c1167a27ec58a8a3f169d27ee4a58e6117562e8c6e88dd313f629c4678ce3d16693a0e50f8b47022a09347314e71984e344455489db13c23a1c5a38c5d1c021174660845d19f2334c5738a7714ea39c46af8cb31d062c6254dc5a916a9341e041814f05fa341a554cb471552385c67c861907163394579855d199a07624e2ce711cad27de6dc8d8495532d1c70b8c2719f22bcc2ae81d9162e2dfc1c58ce519992c565678ad101222c52597ca09177637425a7ca7f15a22b343118b4e997b277c4ee8e4a9bef2e3c37f8d6e9d0f3a1c6fb89e11c493a1e5a38e1719f237dc30c838b19ca2bcc2ae8ccd03b139a65b78c91154e07646a98e6919f529a65348e8715e537de5a38c27162e34445988df7197a27744ef8b2f18562aa44fb8e4f138a2a6c54b8cf10ede14ac700890d0c9a2cb46678b7f07162b9c5678ad11aa62cf469f8a9918521b6c4458b8f19ce26c457885d71b01333e0ec855d15e633e46dc8e4b1b0933c654b8a9b13ee30ac6138b1716fe0e2c6888b31066e39346f98b6f168e2b9c5678ad1154e2c940ec8cf91aa636e467889df13ba2d1c4278e4b1b0933c6700890d0c9a2cf45968d3f0b662af457f8a990db6222c5d58ba3171e2e2c6348ce7136236146788d4d16ce30ec6228c431995271665e89db184e2c5c5bf838b19ca2d1c62e8cc119f22bcc2ae8ccd03b127de6138b1716fe0e2c729855d03b233946664a9995fe2b3c5688acd185234fc61a86db1ade31e44ea884a95532cbc6158cbd1bee309c58b8b7f071634445988e4d143e2d1c5738a7714ea2aa4727888d01e605947008b2d15321dbc45a83651ab6)) (q (ReplayFast.packedGroup 6 0x2aec6138b1716fe0e2c5978bd903b13a2659e8b26998b309c7478b2d141a39347418ae71a2233cc56a8b310ff22b945708cc51d0e3a246138e8f165a33b46488ab916ea057c58b855d03b2354c7268e8315ce34446798ad51662235453b8a7517f632e433c8d7d1a2e359454c8c05160630cc6ed8c35156133166148cca9a2f28346888b310ff22c5c5bf838b16aa345c61e869d167a24842bf8cc4953300146138d1116621fe45738e4d19e62c5c6298d65070e30146518c3b1a4933b65068e83184e344459887f915ce39346798e8101d605ac6298d1716a930a664b8cdb146620f468c4e8f97b63a1c5288e8e966b25e444c8b34965f3934613855d15e633e46dc8e831a222cc44a58ae719e63a1c5b08ce116de2d1c5538a091caa3a045978c2906be2ebc5d18bb91c2e39ac6538aaf1b0a35142f982330f3e35bc4ea8c6694a32af457f8623169e31ec378829314a13a3e6138b1716fe0e2c6728e890aba33340ec4e89984e344459886ad168e394c5798e8919f2385a746cc3519dd31566058c550bae367c6754a4f95fa303e6028d1c93df27bc1934a65962a2cf270ecc27162e2dfc1c58ce5199930a67418c271a222cc44a58a091caa374267fc611178d32ce6728ccc9d033a0c6138d111662252c72a8dce9633184451e897916313a0e6138d111662252c3568ae71c9a33cc7438ad1159a38047418e81199e39fc5968cb315ce39346138d111c023a046678b6f19fe2a9c61481d8996731ac74b8ccb1966337c5928c9118ae33e47298e6b1ca217cc55d8c709d2f3a5c6794b1997922f1a740ce831c02309c58b8b7f071634445988e4d168e2b9c7408b2d163238746358df714ca303c6138d111662393457386991996337c62b8c0b1449303e4d88d5303b215745798cf91b7239ac55d8cb118ae3a1466f8c0e94cb38746358c271d022cb47418d1116621ab45328c271a222cc47418e1d18d637dc4e98b191d022cb4700894b162e2dfc1c58e4d15ce33cc7438a4f13621a646658cb31d1a2ae45ba8cdf18ae2c0c7474cdf946e16a46f7cbc91bdd387658c8c271d022cb47008d111662252c5738e4d19e63a1c5b78b471c3a29fc16d8abb19be33b47438e1d1c020b6c53f8abb19be309c7408b2d141a3444598894b15ce39346798a9919f22c947138b6d1d252a667438e1d1c020b6c53f8abb19be309c7408b2d141a34447268ae71cd632c462b8b6d1d1933b66a981d90aba2a9c5798ced196633e46658db905a2361270ecb27184e38047418e81165a387454c89cd19f22bcc2ae81d9162e2dfc1c58ce519992db66138e81165a28d458c8e831c023444598894b162e2dfc1c58ae71c9a33cc6598e271996374434c8ba5136209445e349cd9a222cc43568b1716fe0e2c5678ad1159a36e47358d511c9e3a244e68095149e2cf466c810b0afe2db270ecb19184e3a045968e831c022c5c5bf838b15ce39346888cf316623a1c5a38ad1159a37dc70e8a9b1d1a2b145748ccb17f61a641688cb91362002c6a98d9f03b231fc2ae8c5715e63a1467c89f695d32b9c7268c271a2233cc51f8ae8963338046138b171d0e2b9c58c8a7f05b62a5c7008b1905b629fc6138e81165a3444598894b15ce39346798b171d0e29dc5728a7515c22de47008b1905b6309c7408b2d1d062b9c7268d1119e62cc47438b6f168e2b4c6a981d90aba2bcc67c8db91cd62a6c5538ac51962315c5228e8518a636142288c8a96f32de455d841f19be315c5228c5315b639ac6ad8d5f152633e45a08da31b4e11c45928b631a6232cc5a1879f1646332c69a8b4c952f31ac5698d5303b215745798cf91cd62aec2f98adb196234f45a08d6295b72aec2f984511a7a34c463784709537274c506894b1c4e37446e78ba301d635bc54d8c529633309c7408b2d1d06344459886ad1632309c7408b2d1d0638046888b310d5a2c5c5bf838b15ce39346798e8716de2b6c54b8adb184e3a045968e8313b6380458b8b7f07162b9c7268d1119e62cc47438a1f15322de461a8a4f09e6107c4ff89cd1362315c7278a45179e35446298bc71b7236c42288e2719f234c47458b24952f354c0ec855d1ca62bcc7278e8919f2273461580951cd62de461a84f3083e35bc62b8bab171e28d45e38b851c4e042c5538e8b1a612c666358ad314cb354c0ec855d1ca639467278a1902ca3942569cc271a222cc47418df713a6380458b8b7f07163a1c5738a7715a629d45668a65149e26c443a8d0f088603f46348a930d4a34cc2288b1918162c22745ce8b08e12de65688acd16f2336254ccc271d062c5c5bf838b19ca344459886ad18563a24729855d199a076256dcc271d022cb47418b1716fe0e2c6728d1116621ab456d8e530aba33340ec4e819c023a1c7408c271a222cc47418a9918d637dc54b8e010f1a2bfc58b8b7f07163a1c5b78b4716c22b9c6438a971c021e3457f8e83184e2c5c7438ae703e2392c6dc8cf9157a3a4473e8e829d232c945ba82c71d222bc46b24c879362354c0ec855d1ca62bcc7278cf91b7239ac55e8c87142a296a643caa716ea056c1248471058e321c6e28af11a16396c005899d1aca28446d08b81083e376c65e8aaf1cb2350c5f38bef1b0a2a8c54e8a9f1892101410c4a99952e38043c68c27162e3a1c5b78ae715a22b3454c8abd1d02282c54c8abd152e) (q (ReplayFast.packedGroup 6 0x31147418c271a222cc458b8b7f07162b9c7268e611bee2eac5c98bc718ae2c7c63680ab16f630bc70d4c819902385a70ecc271c3a3a046138e4d168e34445988ae719e63a0c7478c451c3a27ec70b8cf915e615740ec8d53185229fc6498b1716fe0e2c7438ac90c462c5459e8d9f0be634f433e89a118f231b458f8c571b1a2c647194e1d96de2a9c70e81d8985330a470e81d89d033a045964e8f9d06309c58b8b7f07163a1c7478c6b196630ac44685870f4a143c5968a951cee394c2ae8e1d03b139de7278a7f190229fc5638b1716fe0e2c6888b311d0e2d1c6dc8e171cd639dc6c28aad00162d0469e89051d112a566138e8f18d63a0c6598587165a143c6158b1716fe0e2c7438a9514fe32047418e871d1e32cc6158c6b0a1e309c2c38b2d152a29fc5328aff09ee34445988b1716fe0e2c5738e4d168e385c7308df7175638f462b8c5513622c9a54acc29152a0762640ccf915e62c542ae8b3d190129966138b1716fe0e2c5b78aa703b229946a94cb3984e2c5c5bf838b196633e4579855d17b20762659cae71c9a309c6888cf316623a0c7478c6b1966332c58c8b5518a6315c59a8a5116122b1453f8e87168e36e470b8e6b125e39dc6c28aad001619e45a08c690be635143258d3c996729445848ac514fe309c58b8e8714ee29d45fd8cb9001619e45a08d7d0be6303469c4b09984e2c5c5bf838b161233e4579855d19660762584cc271c9a2b9c6888cf31d062c246658b351d1e31ac5988b6f168e385c69f89fb1be52c267478c6b1d06309c58b8b7f07162b9c7268d1119e62cc45b78b4716123a3c5288a7f18d63a0c6138d111662235458b8b7f071639345738cf31d0e2d1c57f8ac90c4630e467c8af3164a2c542ae8e5503b227ec6a98c93167a367c2f98d3d134206a463c8ce718da353461a825b1d1a33ba61ccb471b72309c6888b311d1e31ac7418e17125e39dc6c28df71cd629443118ac915fe29fc61c8b1716fe0e2c5738e4d19e63a1c5b78b150be634f44d081a918f231a46bc8ce718da2d9c6a68dd51362096c6a98c5303b2351472a8aa696132cb456a8e81154e2c940ec8cf91aa636e470b8e61125e37dc73b8bab136236147388c0716ce315c07e8b030bae2c22746c72918a5367e53f8e83184e344459888d5162e287c53b8a751ab636c46cf82871d1a31b2528ce8f18d6309c6888b310d5a2c5c5bf838b14a22cb47288cf915e615745ec81d89ca32d1c6dc8e171aa23942740ca37184e39347418ae71a2233cc56a8b310ff2252c50b8e811ba2346c5d28a6f19e129467478aff18d63a0c6138d1116622c5c5bf838b15ce39346798e87168e2af45288b7508860b1c67a8e8714a22af47478aff18d63a0c6138b1716fe0e2c6728d11166223545738e4d19e62fec65c8679133a2e045318a51184e2c5c53a8a771c9a2af47438bfb197219e46be815b133a2e045ba82c71d1e2bfc6358b7f071633946888ae70ace293c62b8d6504b6351c6068e8519f22bcc2ae8ccd03b13a167478c6b1d06309c6888b311d0e2d1c6dc8e171cc23a145c98d85189234ac54e812d1ad1298e5208c531b02293c6068c3514c630cc5c28cf915e6157466681d8970b3a0c6138d1116623a1c5a38db91c2e398473b8b931a56361267acccb16322cd45aa8c5718a633d45738e4d184e34446798b311d063a3c6358b1916aa314c62b8b3515fe2c5c5bf838b168e0c142b38ddb18162e1463a4cf59a9a16cc63a8d4598d63a0c6138b1716fe0e2c6888b311cc22e145c98d418bae30ba63ace1719f22bcc2ae8cb303b12e1646a892f1bee33bc3948b8494a330a40ec8d3f984e2c5c5bf838b19ca33324fdc8d5125e27ec6774e8f9d06309c58b8b7f07163a1c5ed8e8f185634fc5288acf165a17dc59e8b26959f29fc55d8c27162e2b9c5678ad1012231ec69e8b030cfa31bc6b28c750fc6350269fce8f1d06309c58b8b7f071634fc7438bdb1a8a2ae46138e4d1d063a3c6888ae719ea332c5ba824918562b445668cd9186a0b1c6798b351662235458b8b7f07162d1c57f8cc515e235344ea8d650b66175c5c78b3d1362130440d8d20971f354c0ec855d15e6394c67c8e4f1c2e24346b78b8f170934fe596864d1c9e394c2ae8bd903b1331655c8ad1159a2bfc42582490de230246738dc50e6e353267acbdb1a8a2ae47478c2b1d06309c6888b3111aa2c5c5bf838b15ce39346798e87159e29dc53a8ad1159a2fec65c800b0cf230246cf8cb519ea336461a8d7d198a2cb456a864d0bee393c729855d03b2354c67d8b3d0afe350469f87e3186e0afc6b28d211a2a175c44a89b0998b30ac57f8d4d0b6633140ec855d1ca6393c4868e88998b33946664d45984e2c5c5bf838b19ca30a466681d898533a0c6138d111662252c5738e4d19e62dbc5a3855d154e2bcc72a8cf91852351470b4c29984e34445988b6f168e15745538af31ca633e47278c511c2d3a3e7418c271a222cc43fc8ae71c9a33cc5728ae11d1e2cb456a8a0d18523a1c6628abb19da2dd40af8c271d1e2cb47268e8315ce34446798ad51662235458b8a7714ea2fec65c86791afa2a646198ab1186a3a4c68b8b269533057c6138e4d15ce34446798ad51532345c5934c299852332a749ca0d184e344459887f915ce39346798b1718a635941c38c051a3628146ed4ced998a) (ReplayFast.packedGroup 6 0x295c4eb4a3d9d0e39346138ae71a2233cc6298b55185e30645728ae114fe2d2c4d08c7918da2d3c61a8a3d178e2f3464b8cda93af275c4e5c9cb139235d24ebcc27185e27cc4eb812f138e2b9457081fd1382377c64b8cda9a772b2469d825b19ce3522650cac915fe3282514cac9184e344472e8c23181a2d1c5738ae515c22d945148d531b722c5c7008d8519d234ec5a88da519ce19f456c8d0b1a922bf412d8d8c99d330041688ce91cd5399667987390d9639926adcac91a7631cc7438c1915762d2a69dce87183229dc53a81a91a7617cc6af4abb95923a1c60c8a7714ea19f45a08abb1b8a056c6ad4abb95ce29dc53a814f010638b46c54e5d96fe0e2c6728b611cba2aec5fc8c0d14ca315467c4bf996fe0e2c6728b471bfe2a9c66681d89cbb2abc579855d199a076262acaf30aba07645bf838b19ca3332532cb471b72299462a8e5d1b0a2fe45a881a918e631dc7354b519d0e30645a88d3a9a0b281463d4b518be639aa737cb7f071633945b08ae515c22dbc66681d90aba2bcc5c58aae9aa72d845578b65164a27de74389f7168d38ae6028afd1c552cee5328c5503f92a465488a23167638d47378d529c272a446a94a5d94ba384a5eecbdd16a12b6e5488ada9a272a444f3828b1a25398e52e8e629aab2a4430c8d131c8236b2686ca911a19337666e8d54970f2e1c6aa4a9395222a4a6adca911ab5362e5488d8a96cb2d946824d5d952235726b1ca911ac5359e5488d669acb2a446b24d8d952236326c0ca911b01357e5488d5e9b6733ec6d94d7d952235f25ecca91167536d667d8db496d32da46aa4b7f95222dfa62acb4713ba311a532cb4713be311a514cb65168e3a1c5b08ae7155e34145148cd3164a39fc70089f78426311a701cc971466336a5c9cb93029e020c7014a8d951a27da4dcca3717d92a367438b4700ee311a58bce87168e23a462349d793ae27645d64c5b968e3a1c0a18077164a316a514cb6516c22abc6828a291cd536c652e8e871b622d1a548ca91162e309c5b74e1d933e3872547c8931afd2dee5c48b7a99572bfc6554def946a37ba548ca91151e26d47068a8d19f22bcc5a9855c9bf308a46e34b3d940e2cf257bcaf7136932e60c08cb89bf711845a24b9186862e442308bd116ed340e5fe8dbe985b163c1c38bec97d72fac5778d24951b31745468e669c1328cc5e58e089a1f281c15a8b3c96f71a146924e39957238e26cdcd9b16f630b468749af9a1226ba729ce531c9d354e59d8d110add298662c8c9b136a38346638dfe9aab2d446aa8e2514c22ce267dc98b14bb2d9452e4b5196a233ec6a98d031bf237ea6ddc9b7136626e46dd4e8998b2326c7194e1f9446387a6f8c9df1be2311a73bcadd192d39ee51e8e7a952b35d40e68ad69c5f29fc22e82db1a7936c64088db097672ecc7174deb976637aa624c9a116952d7e6478b5e992b32546c14aad96062fe424b841f155a19e44ce8d1d17022fbc6244cab8f1a342a64acc951b6d38967128cab198e18641c58ce5199932ce5038bb9104e372a712ccfb1aa6331c6fd8e249c6738344da4d9f97de376a58ace0d1369280609382d91bc228024fdccc71bfd291e617894b18a6389c5a44e03948e380a740cac1022a2fdc64f4b3d976a2cf2747ca4d14923a3a64cc41f181d2cf64558ad69c27036403b8e129b6336c44748c929bd70d7c59e8dea9c1b38344dc8c9898b733e46234d019c622a2c5448e0d136927be3b789ef1a0132ae6fd8cab192a316a617cb311a21386e5778c309b0f09346c38d38977f29fc16d85a316c5361e5a08bf90016312a585cb99161537fe62e8dff1b6d34ce69882c31a65377657f8d0a95b717cc53f8abb05b634f4637847115b637746964c6797fa319a58ecdcb167b1a2c6e64e0d9c1a32624d7ce0d135d37ee64a8dfa959f17647274a1f96de309c58b8b7f0716339450f8af30aba33340ec4a1f99f239aa6feca3b1bbd3a1e7438b6e939f1e7c6df4e1d9476381a552c79f16b613e469c4e5797422e7c6ba4e79966239e462b4c678f3e319a650cb4b1942342a514ca8d1452395a632cac905b629fc5738ad1159a17cc6388d3d0cfa06a46328e2c96431da45908aa500fd3a3e47a887b189d27165b889c49c7b28f471e4b6f8c320e2c6728b6f199a37e47124a7399e60c4427d8a729d07283c5dc8be09d0f3a1c5a38ae7184e393458b8d1116fe2cc41c58e831d1e311470e8b2f1996273c6358b93165a37f4615864d0bee287c7278acf167a354c0ec855d15e633e470b8e6b1a0e17cc62b8b1d18f5287e6228c271a222b9c7268b2f199631ac5c98b2d1bfa30ac55c8b651662287c4c58ad1159a35446d98db913ba276c4ef8db102b6341c62b8b1f19b209246048c4d1896361c5fb8bbf1a09341e5e48e70972733cc0a780831cc937f65728ae11bfa28cc64b8cda9bfb28346138d1116621fe45728ae11bfa34624e7cc271a222b9c7268e8f1c3a2cbc6658c451d062cc43fc88d519e6273c6aa8b6915ca2b845c98b31029e30a46834b93965a28dc2c38b1916aa314c64b8cdb107a2f2c7048ca30e6629b46774b2f99e617942b98e6498532c6462b4e1d9c3a31ac6148abb165e0764640cc27162e2dfc1c58ce5199938766148e83184e2c5c5bf838b1d0e2d1c70e8c2b0b0e1e942878b2d14fe13dc6408a7f1d1e)))) (q (q (ReplayFast.packedGroup 6 0x39be7378cf916fe0e2c6728af30aba33340ec4bdd97ba38045344cd399a638bc5738b2d19ba309c4e24e6f9cde39345a38e031bfe2dfc1c58ce518f62d845678bfd156e287c7438c1915ce31340058679133a0c9c6398b891b462e04566885f181a340c57f878d1482360420f8aad153a350a63dcaa7199a0762726ce0116dd38be7178e4d16dd2c5e67c8b16959b2b9c24b83b71c5938be7178c2716dd2b4653f8e87183229dc53a8ad1159a212c63d82490be62a4a58bcb171cd1361e6c38b609c5f38bc4f78c8118d628dc5b08ae71a2233cc61787f915ca2b846c98cf91b7239ac6a88e17199e31346c3899d1812393c5c08a1902ca34cc1688ccb147e346441e8c9719b62dba70bcb471b2633e470b8e2f16fe0e2c5df844316ce2c9c4f78c81168e37fc6358d9319f2385c74389f11cd628dc5b08ab715ce34446798b7f0716339466681d9154e389c7018cb11cf12c9e4d88b26977f30346378b471b2633e45b08e2f13de2adc6ff8b7f071633945df8e03154e33340ec4d3388e22d845fe8e8718322b9c6998d3108a22a741b088751aca367c6974d0396c23a1c60c8ae515c2340c5f28c5e9b0f2adc3cf8d869c5f38bc6c98cf89c5f39ac7178acf1b2633e2717c9ef190231ac51b8b61156e2b9c6888cf3185e3a1c60c8ad1159a29fc2f982db196238bc62b867d13422d0467b8e2d18f2151c02b8b2113de32045b08ab719622b9c2f98e2f0cfa38b42288b411d0e306402b8d61035231cc740800f18fa33dc6c48d1118d628dc6798c2f0ff22ffc74b8adb0f5a37241198e4711e630ec61e8c9f142e397264fcb471bfe2c9467c8c9e9643332c51f8bc9178e30d459049ef96de38044f78cf915e615740ec8b7f071633946664a5d9d0e2d1c52e8e6293df2d8455b8b471bfe39ac7378a8d13ee1e7c6c38aa713de07625b3cc8118d634446178ae716ce2f546658d4119be315a6c3c15b14fe17cc6c34c8199022dbc5528c81187e380c67c8af30aba07645bf838b19ca333261fcc3f1a222f6c5b789cf143e2d8455b8e8718322b9c5688acd17ee056c6678c4b16ea19e44ce824908e2055c5c08d991b7a114454e8d651606107c66c8d1d10522fbc6974d999d0e30645b08ab717ee287c0ad8c4b00162e240ab84710cf22b9c5728ae1181a36646f68dc31b7e2acc27c8c5f1abe114464c8d649b333a1c60c8b61156e2fdc50f815b189626746cc800b171219e45658bd715ce2b945708c0d1bda370c6df84f90b1a317c55a8b031b0211446ae49cf968e37fc55381d916fe0e2c6728ccc954b38047378cf915e615740ec8b7f0716339466649ef96fe0e2c6728ccc9b7b3a1c60c8b61156e2fdc0ad8c4b00162e245728ae11a660b4462f8dbf1b7a06fc27c89ee9abf3a1c60c8b6117ee312c4ce8d991abb27bc69987ad1b9132065b78b61156e2d1c6888e8718322b9c53b8a75190239ac6ae8d5f1afa33e463e8c73134229fc5528e6314ba36c47008b25199e39b2640cb6f190217cc5b78ae71a2233cc7438c19139e311456a8a3f1c02332c1688ada939f2d845fe8ab714fe3a1c60c879f1a72003c63e89cf1876268463c8b6f17b628345738d1119e630bc3fc8ae515a22b345708d05070e325c6298cdb16aa28cc5e68bc71a3230d45544d059d0e30646518bed18563412640cc8116763a1c60c8b6f17b617cc5b08ab7185e34445738ae515a22b3457082db18e238bc63d8c571342281463c8cd9186a2f1c5e68c9719b532067008a8d19f22bcc2ae8c8103b12a365468b4698b72d1c7438c5b1b0a36d46dc821319c52cee7438c1916de17cc5b08ab715ce34446798b471bfe2b445668c4515aa389c51f8e01199631c456d8e2f17fe19f40d48e2d18e638e45928cf9193d394e5de8dcc9cbb389c5f64d9396fe0e2c6728af31b26157264fcb6117fe2dfc1c58ce51d0e30641688acf199a2b040ec8c9f154d34b60b28d189a633a1c60c8ae708e234c46968451083e3592567ce87168e36e470b8d51159e3612701ce87168e36e470b8d51075a393a5f2c2d11a662a745f24b6196fe0e2c6728b611c0639745bf838b19ca394c5bf838b19ca2cec67c8af30aba33340ec4e539ca6157466681d89c072abc579855d199a076259dc1e905922cea737ce87168e36e470b8d510d86393a72ecae716de39346138d1119e630bc3fc8e5d18562b94570862305b62cb47008e6f15aa380c5738b6f1c9a309c6888cf31cba188c59682db1c022b547378c2f0ff230ac5bf838b16c228dc68c8a13155e2bcc2ae8e4903b1380e6358a0d1c06346258bcb471b722c5c6c24e5d96de309c5b08e5d14522cb45c58aaf15e615740ec8b7f071633946664b8b984e39345738d1119e6389c50b8c2f0ff2252c0978ae515c22ee46e68b8b15ae291c5aa8a3517da346448a8c6b192e06d466d8bcd178d2e2e5728ae11715291e50b8c2f1296389c6e687f918a6291c53789b918d528a66138d11185e39346068e8718322b9c5148e7f1cca38046658a7f1696268463c8c6d169e2c7c6144a299cba28a46068b7f071633946ce8ad91c9a309c6888ae71a76291462b8c0514492b6670089f719f22bcc2ae8ccd03b136765648c0d1d0e30645728ae115fe2d2c00781a91b3a339c56c8d0a9a77283c5dc89f315ce39346138d1119e630bc5e28c5316aa34ec61d8a3d14b2) (ReplayFast.packedGroup 6 0x39da679ccf3161a314a62ecae3001631740ad8e2f1ac538c65ec8af319f238c259ccc050436349262bc33716612c4e3fc8b3094f723545984d3984e62cc253cc94b166126be3138b30998f04bc5984d2d9b0a38326ecc82f14de3762521cd0d1ced31762f28e3895c72b8c6db8c5d1485286650c8a371a592b8e571838b19ca33846478ccd198d383670689ae95ef2bdc5264b4196822f4c53c8a7b1a7135fe6bf868499972cc44a58cf31996334c6294b0d961a2c4c62b4e1f95fe188c6854b699c3e2da2686cd0d16d1288e5118b391c6a101c50e4b398c322ce42568d57197d39965118e649d1f3a3c5b44a73944629ca74bca231d2d2cbe5118b2e999f288c6674e7f944639fa62bca2318ad35de5118d7699e7288c6794de9944637a2665ca231995334603b8cd09bff3014581841f19d538be2b98ab91b8d39d65f98df89a472ef450a8dd09c33174c70c87a51a452f265e48e749beb2da46fa8e2f192e2f62744ca231c692da6511866d16d1288e5118e77071633947448dff199a331a744ce89144639dc1c58ce5199928ae51589b49c2336dc62e8e109bf32ae46fc4e0d9c1a07a41648a8693f7144414a8b4c962b325c5ec4d7f95162a245e94a7d94fa29e46bf4a859952371a571cae31cee34465258d1095ef2a2c5448af695fb2f6465f8af918a52cf65798b31025e33845578b3d194d318e5fb8e3918c638da737cafd1cdd32361f98c8c97e32ffc71b4c5997f638e2737ccbb058e39ba616ca0d185939be11e8ac307e6351a530ce6f14c139167378e4497a739bc5e94b539cde2d4a6bdce6f1af5331e7378cc69c2335cc7084b3196620e2c6728ccd18b1335655c825b1c7233546a34a8195022a145f84c8d9c6e32346a34c9b847a344272fc28b1cbd31667378c59193627ec58a4e779cee38945248e429b6736cc5ae8c9310a224b46848d4e970f21444968d4e96632cc45c38e129c6736e46c28d8316ba38cc7054b7193ba278c5ac4a4d9cce26ba524c66d149229345b88b0f1626313a525c66d192e2f645b88b0f1626343265bccdd196e2dc45ec4a459b9e39bc5378437148a31ac5e28a4b12960b642378b311be229dc6d58cdd071628dc68d8ce5036a205467e8a010aba2ea45798a1b19f23782525ce2514de142421b8a4b148a29546358bc51d062f845d28ba117462eec5de8b5713da277c73089d31b2e35bc66e8c350e6623bc6ba8cb71bce36b4583855d15e6336c7378af31496291452a8adf1602315c6658c0513b23a5c6ed898117d22a2c5448d9099b7336c5cb8daf18762b8c62b89d9199527b673787f9149a31ac4f68c6b13fe205468d8de119f22bcc583855c93db27b451b8bed1aea272c61d8de31ad626cc4db8c1300b237846ac8cf916ca32747238b7293db2c1c2ae8af319f237825abce6f174229145268c6b166237c453b8cdd071628dc6728cfd0aba2bcc67c8d9716ae27b46b68d6b0ad227d468d88151b292d666238b59198235ce5458a89162935c66358733133233ba711c45d1c452c1e7378a4d196e2f641c58ce519f937866238e331c45365e6358a371746274c6cb8de10bb62c1c6b84d9798d6274c51b8ba3174236546cb8d730ad22c1e0da8d1a93b327646028b030436107c60786870f76136c6938d2505a21eb46c18db7155e38dc7238b06965b2af46a34a439c6638424eccc0117fe360c5578db69a030f4c6a54df19cde2cc45c38e13071633946f88d089c672a2c5448e3296af311c6dd4e4398ce390c6884b6996d22b8c6884a2194922c645988e12943b287451084909a1b2a4470fca49149a313a717ce2f15c62b7470f8a23199637d47094add9c4a2b8c56e8cdb1a1a2dc46334e0d935e383416481e916ad2bee7378af319f2399c6dd8d09135e0b240f48afa9bd728246f54d4f950e353a4f5c9eb1a0137a64ec8de89bcb290c6f24daf9c5e2cb46d74d119c5e34446d74cb7965a15ba633cd110add38ae3658e2a9943188c6504ac19582319a65ccac51971341e40f8d069ce30d4c7384c51875a314271bcab71c6d381651a8e04976728245d94b93972619b2527c6cb149d352e39c89370a22352c65b8b4c9ccf399c62e4a8395062a1459b4e7797b239dc6864e3597b215bc71a8c571a2129de2568b87197d2fa64ed8af3155e2fa2717cb391c4b39bc7124cd3977a05b45a44e47956e2fd47234e6f9cde334c7178aff14ee2b446c58c03154238bc7378b6115823a1c60c8ae71ab61e7c5a5867d19ee38b45ed85f304b6015c03f4d5b9ab638bc7378e871832316c6328ae494ef38bc7378b611d0e306453b8a75168e35f43cf8c489b17356c7178e6f1d0e30646c58b171b1638bc57f8cd31cde29fc5b08ac118222f5c7438c1914ee2ff43cf8b4b183a26840d48c791af235fc67382330be6319472c82391616353458f8dd517aa305c1cf8a5e962f316c6328ae595ca380458b4d8b9c5e39bc5b08e87183229dc53a8b470f3e2d2c6c5867c968f2d1c6ad8e6b1cc633e46d88b249ab738bc7378b6115823a1c60c8a7714ea356c3cf8a5d16c2334c7378a7f15823a1c60c8e6d1c5e39bc0d48c73157539b62f98d3c94bb39ac52e8cf915ca258c7368d7d0cf1356e7178cd31ab639ba717ce2f165a309c5b74cd39cde38bc16d8623165a334c61389bb19f227dc5468e691b0e39aa572cae517b9)) (q (ReplayFast.packedGroup 6 0x30145214d0d9d1e318c5fb8d0d1cde38da630ca07178205ec5c94df997f61d446fc8c611a4d39ee5a28e89037639ea58ccb191d11346e73b8e11165e3a3c65b8b1b1aaa346c6888e5711422ffc71b8e8f196e311451b8587145e346450b8a031476395c3438e4518063a247208b69192238c268dce3f1d1e32dc6228a2f13912c6e72b821b052a290a597ce57165e2da47094c039cae2ffc5eb8c0316062c6c53e8a811af528be5158e8f196e395c6478a2f1a3627e450b8a230ae62d4c5534d1b9456395c6478d1b199e384c5978b53154d346e6228a3b188a3a3c65b8587146e346c6678bd919e60e1c5378a45190a084c6f08cf915e62d4c2ae4ccf970633e45798b530ab92cc659889dd93c62bcc67c49e393c627746f04a219bde2d4c2ae4def93be2bcc67c4e5794c237d472b8def1cae2f647098e8f196e37d45108ccf1aaa28345198e76944328ac6fa8e571c263a3c65b8c53191e2b8c5a98aa69bdf2d4c5158c451d1e32dc6298bd918d6394c7098c8f1bde38442ae8af319f236e46a88e8f196e314c6228c6b14322f644e48a210b0e284c6798ca315ba2c54557805114ce29b46b8888f16522ccc60c8af701022d7453f8ac09bdf2a9c6678d549ca728dc50b8e53191a2fb40da8a6f1bde33ca560c091158128367478cb7141a314c6228d19185a39dc3268cf31bde341c3ba80a5173e310a571cae3170e28d45864e5796a615745798cf91705272651b85871a312e5667c8c46973f28cc7048b9f141a34645f6858705622e544e48e5697270ad456b4e8f9d1e2bcc5a9855c9d1f3a3c67c8b829d1f28ac7478d55172631146478e131cca39fc6358cef1cbe2d4c5534e5f9bea397c59f8de099df33e45798b530ab92ef65158c8f154e397c59f8b589cff39fc67c8af316a6157273fce131cca37d47478d5514423a245ec8cf31cfe2e4c6228b53145637d46478aa7177a38a46e9843714e233bc4978b589c530a2c1098b589cff2c0c7328df51d1e35545c98c451856143c73f8d550a1e38a41638b7119f22bcc5a9855c96e336e46a88d55111a30ac6568b709c532ca45304e7f9cfe38a45158e11191e30ec5438b530aba2a9c5af8af31ce62abc25d8a0f166629ac58e4e7f965229825b8cb71151532b655e8c6f14fe02446068cac9d1f3a3c73f8e12991b28dc50b80e31a3129e65618a871a2229e46464b5d9b722d746c28d8313b635cc66049df93be27946f04b87941a2ef40718dcd02d62fb25a4c7c51691359e0dd8a3517d9293e0758cf298fb2af43438cbb18fa293c1638d669a5b34b4687cd0f13be27745c34d6f9ba2373c5d28ba301d633cc0598d6f13fe2f1a60fc0f5183d343e6a88d0f15e62d4c2ae4d0f99f236e2665c9fb1a4a1a1426d8cb5199634425b2c89919e528ae6708e1095d72d145304d39896634e251dca3b179a18445e34b1397962c4a6b3cd671a8d2c165758b04951327ec7328ca096bf2f045de8b5e97d727ec6888b93158e0fcc66a8d47148621346028cd717d52e4657f89fb1a222e4c56383f319aa351c5218529196a303c6ff85d71aaa2e445a24a8b949a2a2c5448a2a93d327a45c189c716c9301e603869917d534e61a98cf296d317942b98b6896632d4c2ae4d4b8f1a2bfc3d589fb1a962d3468684db083e293a4fdc3d31a212ce65c4868519762ce46b289fb1a2129e63658739148538664f38e1314e6397a665c3d315fe342c6a38567126e293c6c04e058c2238125c9cb93029e020c5b48e1296270d0c6fe4a87847a34425bdcc0716f52f4e02c8a8717a535d66888dff0a22290a4e1c1bb0f8a33ca5caca3318d628345ca8e09107a270c5f682b11ae9310e5e5883d0caa310a50ccb1314312b8e5718cca94f729ec70c4e5394f2394a5e4cbc9166133466688b30985b2c4c6164bb394f22eca65bcae3196d37be6f78b3099a729e46694a4594f2291272fca791cbd35c653d8d709ccb2b8c7324e7b9cf62cc25c8cd39172137f66fe8b309c3b38745984e099c122cc2663ccc71a1d2e4e5718b929bd729e46f54cb394f232ca539cae314e5395e72b8b309d2f2b8c74b4b2f95c62cba667cae3199d341e6838b309ce729e47394e3d9c7a2cc2738ce7116612c6658c8b309cc339845984c5198a22cc26fbcdf7166139fe5718e7e9c0f381c5984ddf9bbe2cc2702ce05166135be6b78b30969329e45a44d6595c635926c0cae31b0129866668a60975b2eb45984bc7978e2cc26bacd7516612cfe53c8b3e95af331c56b49c7998e271a5b5ca7916d5321653c8c849ba729e46e94dd194f237426e7ca791b9d310e62b8c429b9b29e46e64dcb94f2372a644c9af19112cce62b8b329a53315c6944b779a722dda690ca7b1a41346e5898d1a9a332c4c68c4ab194f62ac2677ca7b19dd328e5898ca297db2c4c5f649eb937a39da623cc4713d534466888e7696f722845f88bff0d322dea4e4c9c91b52375a4e4c9c912b234da5d3c4471ced359e571825b1acd26f65988a3318d628345ca84471382377c4de8ba5174e28c25afcaa716bd33765718a730e7a33725e2cb31178a285c70a4cf395c633cc6334a319662331c5188a2d15292c7653c8b1c9937326c6854c4793c2311a511cae3166228ec6228d0d052a32dc6aa858714462f3467f4add96622c547048adc9a4729e42458d2298a720f473b4a919522) (q (ReplayFast.packedGroup 6 0x14a45658cb903022f8c69e8a8f1b89302e60585d719d52d965ed8df512f22d925edca2b17b62cbc6478b53154d2cbe7088a2b1a1a2cbc5fd8a21166229845a9855d15e633e45578db91aa22ae47198cb715fe27ec66a8c5d18d6344473b8beb14860fcc6198c051a8e2e446fc82c70a5221346a78ca71812303c66b8bb50fa6371c61a85d71a4e30845a28c4119122f444cf8b9b16ed31767088e33196e2bfc5978bfb13f62ae46868b530aba2bcc5578d1107e6351c1638cb518de302462e8c0d1b8e2bec2148c829c67384455c8d0d16a615745798aaf19f22fec5978e331aaa2e9c4e48c6b167a303473a8229001619e44ce8cc91cee26f46888bd30c9e39140f488511506383c526824d168127267088d0d155e284c5d38cf9139234e45c18bd89c6738446868e33155e2bcc5a9855c9c6728ac7198bdb191e2d4c5538bfb1a2234045158e771a222c6c4e08b530aba2bcc67c8bdb191e2a9c5fd8b2f14c22e9c5198e07181a0b247068b45158a301c6bf8a4c9a0332dc57f89fb0f1a34045638e2b14852c6e5158c0d17b6323c58d8a2116622d4c2ae8aa715e62fec67c8db91c1a35445628d4f03d22bda719ca2b17b6323c45d82d116a62a9c5fd8e1116a615745798cf91b7235446868aaf181a38345628e330df62bda562ca7f158a0b6c5be8b629c1b1dbc0c08e671c192f6e7088d0d17b632dc4fd8c471b76352c1688b530aba2bcc67c8aaf1d1e306465989e31a1e2d724f1c9e31c463832747ce8f181a32844f18e0c9b77311c6dd82d11a9536ee6dd8c4715d6324c6dc8c6b17b632dc6d98c0d13c237dc6968e1318322a22575caeb1a97311c5ed8cb713f62bfc7478d111cee352c6ba8af5196a2cb2575c69915d536ee7088d0d1b762aba4f1cdb91aa2278c4ef8d85125a21446a74c9399f236ee5798b530ab936ce6d98c931b75311e6238cf915e62d4c2ae4a73813a31aa623cd55188e384c5ec8a73141231ac5ac8a0918d6311c7098a7317b236e46a889e317b632dc4fd8cd1042624bc5ae8e6118a230045d58ba3151638f46e98ac90c4633cc7448a711c5630cc6904b5996b2344c52a8cf3147639da52acc6b1c2629cc5ed8cb71d1e295421b8a7b1522374c6198c05157a2ebc6654a09988e384c5398bd9141238645ac82131add2f6e7088bdb1a1a2e9c5578af316a615725edce111a1a2f6c6118aaf15e62d4c2ae4c239c2231ac6118d0d1c7e2ee456b89eb169208ec4f48d6715f92f6e5ed8b530ab92f6e7088bdb1846343471f8def13ba2bcc67c8aaf1b7227cc5d38bb91aa2271c6a789d1178a289c05c8a371386311c5ec4a37946e2fb468c8dd91b9934365158c8f1a1a33745308b530aba2a9c5798cf9158632dc5d98c6b1a362adc6238e13149628ac5618cb71a1a323c5a98aa70aba2bcc67c8bb318d6311c5ec89c3187638247298df4949739dc525888f1c7628ac5618cb71a1a323c5a98aa70aba2bcc67c8bb318d6311c5ec89c318a6394a71dcdf51c762dec5c48e7a976728ac5618cb716a615745798cf91a1a323c5538c471c262ecc7048ae2976728ac5a9855d1a1a323c5538ac3196e2bcc67c8c4717b2270c5d98ca717ea384c66e8dc10d0e0cd45c48cbb1c8a2e346c48ae304663a5c59c8dff05a21eb46b28c150c86307a73dcdff1cf537065158b530aba34346478aa7158632dc5798cf9188e2f644e18bb3194e2fd47098e77149612ac6068dc095872b0c5438e8f19ba32ac1638cbb1a22223c6068cae95c737d46298ae299bb2d4c5158cdd18d635546868c8f0aba2a9c5798e191bd633e46538bf5177a37d46468e1317b229cc5ac8b6b196e2bfc53c4b6b94122dac1098ba51b9e39c45274c8d8aba2bcc67c8c46977b28ac2ae8af319f2355466e8c6b1a1a323c553842f177933765158d551a1a323c66e8c3b150e38246464cdd945635546868c8f16a62a9c66e8bcd091628ac5a9855d15e633e46868c8f154e29846aa8ab71bba32ec1638c2b17121a1468d8bcd142a348c6e88df5175e2e8c5dd8b4d1cc2388461981211bf62ac266ecddd19760b1c68d8ab71aaa33742178a7315fe326c6fa856718f92f365e68a2b0aba2bcc67c8d0d191e2a9c6aa8ab71bba32ec1638bdb1a36387c7148cb719ba39dc50b8e05148a33cc5c18bd8979b15745798cf91b72354457b4ddd956e3034657888f1a21323665b8b531bea161c6468aa69857346c61585871bba32da702cbcd1c0934366868e0917ee2afc5eb8bf1165e2b2c3438b890016317462c8d811606301453e4bf197e2344253eca7d150235f2704c8a11a2134366868e09196d343673b8d11150e3432704cdf51cee38245198c531a22223c5ef8b0314a62f2c55f8b2f18462cc45308b530aba2bcc67c8db9188e35445ec8cf3185a163c6358a191c3a26645458b451946175c6058a671bb634a465d8c0916b615745d78bb71786360c64a8db7154e2a146704bdf97be290c6888bf7157e2cbc5658bd7111e38e424f8187001619e46d08a81165635ea5efca2b1cee290c6888df517962fdc5978bdf111e38e424f818718c619e44ce832718762a1c5778b05199232dc6528c3114c22d4c672855d15e6329c5db8b9d1c123094279845103be38c46cd8af91866310a5cecd55103e34a43798b9d0ece2ca42fb8ca30d3a31ac5ca8b18969b34445a68d250a22) (ReplayFast.packedGroup 4 0x2984672838b16a615745798cf9170628ac7088c5313e62d4c2ae8af319f236e46a88bdb1bea34345578bc1166228846478bd9154e283c4e38d4f162639da629ce111a1a2d4c2ae8af3155e2f6c6fa82b51ced2f667088b530aba2bcc6868aaf17b2314c65b8abd15fe33e46dc8d5117b637d45e08b311442395c5098d4f138e28445458a7f0c462f2c5b28d551812342c6a68aed192d2f2e7088bd918a632dc5988b530aba2bcc67c8db91aa234345578bdb1bea2f045108a131a9e271c5088a8b0c462af457f89f314c2395c73b8c97179638746fe83f3168a1ccc6a68bc9196a302c7444a1393e62f6c6fa8b131ced314e70889f316a615745798cf91b7235445ed8df51a1a2abc5e08b311442314c50989c71a9e2c4c73b49f3945638445a9855d15e633e46dc8d5117b637d46868aaf178227cc5988a21191e31ac5038e771796318466382b51726353c53982c9125a26fc4e08ddf13fa28e45d68de51bd211546698e1114562f6c6fa8d0d16a615745798aaf18d62cc467c8db91aa2288473b8c611a9e26fc5e089f317960ad44e08ddf13fa2eb45cc8d1113d632dc1f98abd15fe281c5c98c1b198e329c72b8ca91cea2fcc005899d196a332470d8d4699a72a9c6698b1d1b9635dc4f089e7198530261638c0918de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002100040080041000004000000440000001040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002100040080041000004000000440000001040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,72,102,106,134,156,162,175,186,200,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b67,b78,b81,b87,b93,b100,b102,b117]) rfl
