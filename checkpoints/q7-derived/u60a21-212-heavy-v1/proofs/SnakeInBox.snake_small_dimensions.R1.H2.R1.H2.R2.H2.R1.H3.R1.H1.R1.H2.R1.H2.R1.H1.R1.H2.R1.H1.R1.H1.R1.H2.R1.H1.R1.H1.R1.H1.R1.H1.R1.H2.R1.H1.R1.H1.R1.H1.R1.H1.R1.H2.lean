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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4243757)) (leaf 55530505150469)) (.fork (.fork (leaf 4391269) (leaf 50960439)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555735117)) (leaf 70926620958785)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 70926889590881)) (leaf 48142047)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 116008879808643)) (leaf 96217938911367)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 135804250415303)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4325757) (leaf 57072417)) (leaf 4342043)) (.fork (leaf 58384693) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 440556167885)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 135805190037703) (leaf 138005018534011)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4506059)) (leaf 99509896388659)) (.fork (.fork (leaf 443643552467) (leaf 58384767)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53689057392)) (leaf 132507192058031)) (.fork (.fork (leaf 113811198697607) (leaf 58384705)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4243741)) (leaf 52435179)) (.fork (leaf 70927023611969) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4587991)) (leaf 35738356211759)) (.fork (.fork (leaf 70926889525313) (leaf 112706183602251)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 7147429601283)) (leaf 62129454227497)) (.fork (.fork (leaf 53332689936415) (leaf 109410601984131)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 51337317)) (leaf 645)) (.fork (.fork (leaf 469013799703) (leaf 4465183)) (leaf 4391255))) (.fork (.fork (.fork (leaf 4325659) (leaf 4522453)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 47782756376)) (leaf 51138609226)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 62125695688749)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 95110776004621)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4588017) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 56695539)) (leaf 124808194449539)) (.fork (.fork (leaf 136905641205941) (leaf 141303419248833)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 130306155323469)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 41743278143)) (leaf 47797941)) (.fork (.fork (leaf 40132468775) (leaf 400688636641)) (leaf 4391287))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 140200686117023)) (leaf 443509318355)) (.fork (.fork (leaf 140204578660475) (leaf 33538661785629)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 130305886871629)) (leaf 141304358985975)) (.fork (.fork (leaf 453979579121) (leaf 4440525)) (leaf 5218911))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 123710025179345)) (leaf 405252596461)) (.fork (leaf 631) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 51132995575837)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4424177) (leaf 5021876)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 42817151055) (leaf 451026428647)) (leaf 46843117578)) (.fork (leaf 693292364427837485998026178580) (leaf 408205746933)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4555249)) (leaf 408474215157)) (.fork (.fork (leaf 4391239) (leaf 437468783299)) (leaf 4489627))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 4440571)) (leaf 990414901474535384244131266576)) (.fork (leaf 473577759523) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(monoC false 5 2 (by decide))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC false 16 33 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1242968575345848894931856703606)) (leaf 52883652708)) (.fork (.fork (leaf 4424109) (leaf 4358443)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 441898509007)) (leaf 4342049)) (.fork (.fork (leaf 141304358969569) (leaf 4407779)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 136905775440055)) (leaf 68725718556749)) (.fork (.fork (leaf 4227437) (leaf 47380054034)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 66524279136309)) (leaf 111610833232003)) (.fork (leaf 1188499817268455153417153937504) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 58384719)) (leaf 4309361)) (.fork (.fork (leaf 4489697) (leaf 4260135)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4563499) (leaf 4276489)) (leaf 53330676293649)) (.fork (leaf 464449839883) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 132506252353741)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 140203907735727) (leaf 1188490447982663666200514658400)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4571561) (leaf 673482905652448238364382052364)) (leaf 91819355463811)) (.fork (leaf 58384761) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1119166712108022117865006071876)) (leaf 4325725)) (.fork (.fork (leaf 4538769) (leaf 4571575)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 136904298930391)) (leaf 45501833335)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 136904835899561)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 69825498701903)) (leaf 99517413531813)) (.fork (.fork (leaf 4276503) (leaf 4260167)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 56154801)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 52212482138) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 827006209981051255601953849358)) (leaf 69826572574767)) (.fork (.fork (leaf 31339772813353) (leaf 134705544192197)) (leaf 4227357))) (.fork (.fork (.fork (leaf 53420589164) (leaf 881482221023039860632889884708)) (leaf 120407194820635)) (.fork (leaf 4489725) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 42951385169)) (leaf 4391267)) (.fork (.fork (leaf 58203051) (leaf 52480950366)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 400822870753) (leaf 4538849)) (leaf 56892171)) (.fork (leaf 655) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1010224359954776731096469012504)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1109271653573455062323789299776)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 55974555)) (leaf 639)) (.fork (.fork (leaf 112713566101581) (leaf 47832447000599)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 460154348287)) (leaf 4506061)) (.fork (.fork (leaf 123709622509781) (leaf 464584073995)) (leaf 4325657))) (.fork (.fork (.fork (leaf 54352341) (leaf 127008828350631)) (leaf 101717107974313)) (.fork (leaf 18143888236565) (leaf 49076049))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4243755)) (leaf 615)) (.fork (.fork (leaf 4374801) (leaf 106115557138605)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4292893) (leaf 124807791796355)) (leaf 87421443301511)) (.fork (leaf 53332555767837) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4292929)) (leaf 4342025)) (.fork (.fork (leaf 575) (leaf 132507057823917)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4424185) (leaf 62126769446957)) (leaf 4260105)) (.fork (leaf 935920755438411884356153589818) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4334095)) (leaf 70926889525345)) (.fork (.fork (leaf 112706183635021) (leaf 577)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4309257) (leaf 49485699)) (leaf 4555181)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 103916265447477)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 131404458745903)) (leaf 4309319)) (.fork (.fork (leaf 53330676293661) (leaf 57629541)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4407727) (leaf 4489633)) (leaf 66526426882133)) (.fork (leaf 1228113899115946189564484649072) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 1134023806189564056888371396682)) (leaf 72019286728707)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 48158433)) (leaf 54680061))) (.fork (.fork (.fork (leaf 48682785) (leaf 1049828770395719859609753681960)) (leaf 4260177)) (.fork (leaf 31339638497305) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 68725987057749)) (leaf 140204578857083)) (.fork (.fork (leaf 70925010313297) (leaf 1228113899115955198962762645616)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 42334217674757)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522457) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54628696190)) (leaf 35737953558581)) (.fork (.fork (leaf 50599947) (leaf 1049843277800703140339202981928)) (leaf 4456945))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 39058595863)) (leaf 123705863954577)) (.fork (.fork (leaf 56187573) (leaf 50042823)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4465183)) (leaf 4497955)) (.fork (.fork (leaf 106115691372719) (leaf 737863646672391243276268879882)) (leaf 400554402529))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 97318390276241)) (leaf 653673446877058986333161201670)) (.fork (leaf 4473335) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 688339999733882083300511727622)) (leaf 68726792233005)) (.fork (.fork (leaf 49665945) (leaf 140204310323383)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 58384681) (leaf 109411541508227)) (leaf 122608365592731)) (.fork (leaf 123709085556881) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 135805324288227)) (leaf 57088803)) (.fork (.fork (leaf 141300197695649) (leaf 127005338427527)) (leaf 4473223))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 58219437)) (leaf 96218475782191)) (.fork (leaf 140204713140347) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 50386929)) (leaf 4506001)) (.fork (.fork (leaf 55531042021381) (leaf 136904835915945)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4489647)) (leaf 119307280490633)) (.fork (.fork (leaf 137997233119323) (leaf 85218258296859)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4374793)) (leaf 4407759)) (.fork (.fork (leaf 134704738771141) (leaf 118211393151111)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 51809779796) (leaf 66526963769429)) (leaf 461765157637)) (.fork (leaf 1158785629363652716749034520660) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4538829)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 55614063) (leaf 50870140998)) (leaf 4358451))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 466060649233)) (leaf 906244044492244896076461097006)) (.fork (leaf 58022805) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 43433863553039)) (leaf 464718308107)) (.fork (.fork (leaf 4489679) (leaf 1158785629363652716749034913876)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 14844950634499)) (leaf 131407143362735)) (.fork (leaf 132506789388457) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC false 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 51517563)) (leaf 141302345244833)) (.fork (.fork (leaf 18143082831881) (leaf 56875785)) (leaf 53152120936))) (.fork (.fork (.fork (leaf 467537224469) (leaf 70927023743041)) (leaf 43432789811215)) (.fork (.fork (leaf 4456839) (leaf 112705378295877)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 62129722662957)) (leaf 53778831)) (.fork (.fork (leaf 141304224751841) (leaf 18144022454287)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 56367819) (leaf 66528037642341)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 114909770817673)) (leaf 55401045)) (.fork (.fork (leaf 130307497500845) (leaf 1010224360840251973481320742936)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4424193) (leaf 4358523)) (leaf 51944013910)) (.fork (leaf 22541129293829) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4211043)) (leaf 98416693764227)) (.fork (.fork (leaf 57662313) (leaf 423642669853)) (leaf 172))) (.fork (.fork (.fork (leaf 4374827) (leaf 469148033815)) (leaf 4571537)) (.fork (leaf 48856629288) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(monoC false 25 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC false 26 53 10 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53188935)) (leaf 105015105871919)) (.fork (.fork (leaf 109411004637315) (leaf 139104664461493)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 123709085573325)) (leaf 136905775440087)) (.fork (.fork (leaf 70926889607261) (leaf 1030033818471898054197563752480)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 112706183602245)) (leaf 127008023044231)) (.fork (.fork (leaf 623) (leaf 61029271330831)) (leaf 49436541))) (.fork (.fork (.fork (leaf 395990442709) (leaf 1143928535577249675704961974350)) (leaf 4399639)) (.fork (leaf 437334549187) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 99513654517813)) (leaf 54532587)) (.fork (.fork (leaf 132503030849709) (leaf 35736342732825)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 51133264076869)) (leaf 4588001)) (.fork (leaf 53823291506) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 13745036271621)) (leaf 58384717)) (.fork (.fork (leaf 457201197817) (leaf 66528305913909)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 51675545682)) (leaf 4391251)) (.fork (leaf 583) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 476665144109)) (leaf 455456154355)) (.fork (.fork (leaf 96210421899303) (leaf 4325715)) (leaf 53582199))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 57809787)) (leaf 48699171)) (.fork (.fork (leaf 51353703) (leaf 95115071037483)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 475188568873)) (leaf 99509627953173)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 125909316690019)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4489713)) (leaf 926053502972486242928262037558)) (.fork (leaf 931005867408065628105368862776) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 95115071168557)) (leaf 141304358772929)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 403641787113)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4260137) (leaf 40266702889)) (leaf 396124676821)) (.fork (leaf 4325697) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4555259)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 464852542219) (leaf 931005867666333557036501762104)) (leaf 5021748))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 53331750395921)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555177) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 55417431)) (leaf 4276533)) (.fork (.fork (leaf 4227337) (leaf 30239724216359)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4407763) (leaf 4374811)) (leaf 123710025179297)) (.fork (.fork (leaf 44) (leaf 871577492225609516479219892256)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4407687)) (leaf 4301323)) (.fork (.fork (leaf 4473317) (leaf 66524279119897)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 45099130993)) (leaf 445254361817)) (.fork (leaf 118208171548823) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 472235418401)) (leaf 56531679)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4440501)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 455724622579) (leaf 133605898084451)) (leaf 4407743)) (.fork (leaf 4211071) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1138976170883411369896697168012)) (leaf 4210987)) (.fork (.fork (leaf 96214716899367) (leaf 118207768879239)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4325753)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53959077) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 5014111)) (leaf 69827243729007)) (.fork (.fork (leaf 35738356211743) (leaf 990414902064898750246649167888)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 673) (leaf 101717107974297)) (leaf 140202833862815)) (.fork (.fork (leaf 57105189) (leaf 4276581)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 679)) (leaf 138005018599603)) (.fork (.fork (leaf 422031860505) (leaf 4571583)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 405118362349) (leaf 55630449)) (leaf 653)) (.fork (leaf 105015642808479) (leaf 1030033819615609698666218192928))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4211027)) (leaf 35736342732817)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 46173003905)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 802244385921482852506127581188)) (leaf 663578176264681548157429039108)) (.fork (leaf 4432411) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 54712833)) (leaf 40669405231)) (.fork (.fork (leaf 52254933) (leaf 4260113)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 58384741) (leaf 4424089)) (leaf 599)) (.fork (leaf 4497955) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 851768033450251791294456725528)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 57056031) (leaf 4563499)) (leaf 4440493))) (.fork (.fork (.fork (leaf 601) (leaf 127004935774343)) (leaf 4587989)) (.fork (.fork (leaf 14844279480323) (leaf 4227381)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 26941189365801)) (leaf 457066963705)) (.fork (.fork (leaf 48322293) (leaf 53332555702301)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4489645)) (leaf 96214716899343)) (.fork (leaf 4506031) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 683387635040034771392100712452)) (leaf 4227373)) (.fork (.fork (leaf 123709622493337) (leaf 1064700371882249584611597336622)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 26)) (leaf 130304007577645)) (.fork (leaf 48731943) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 52058301)) (leaf 70926889607285)) (.fork (.fork (leaf 4276537) (leaf 4571567)) (leaf 4309291))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 767577834835439091427274276902)) (leaf 95115071070253)) (.fork (leaf 52615425) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4473271)) (leaf 68727329169461)) (.fork (.fork (leaf 53017886822) (leaf 72018481422339)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4522401) (leaf 4473305)) (leaf 53332555767885)) (.fork (.fork (leaf 45636067449) (leaf 4555257)) (leaf 52074687)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 122610110881991)) (leaf 4391279)) (.fork (.fork (leaf 42686259806) (leaf 408339981045)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4374835)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 50467438656)) (leaf 139100905971885)) (.fork (.fork (leaf 58384665) (leaf 4268551)) (leaf 48317141))) (.fork (.fork (.fork (leaf 4374829) (leaf 911196409186092210183895384112)) (leaf 4456879)) (.fork (leaf 408071512821) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 92919001391241)) (leaf 4588031)) (.fork (.fork (leaf 48051224604) (leaf 53332287348761)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 96211495673871)) (leaf 70926889394241)) (.fork (leaf 4555201) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 28 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 16 33 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 121510599237781)) (leaf 4473315)) (.fork (.fork (leaf 49796268086) (leaf 891386950410702958152473182248)) (leaf 56138415))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1025081454921766890906921844766)) (leaf 51320931)) (.fork (.fork (leaf 4292907) (leaf 418944475919)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 452637237995)) (leaf 54303183)) (.fork (.fork (leaf 4292909) (leaf 50780193)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 50419701) (leaf 131403384938543)) (leaf 4473241)) (.fork (leaf 4588027) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 29140078338053)) (leaf 106114751783085)) (.fork (.fork (leaf 118208171532423) (leaf 97318389293101)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4538837) (leaf 47596229)) (leaf 4325661)) (.fork (leaf 403507553001) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 455858856691)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 444985893593) (leaf 130304812884013)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4407775) (leaf 4211019)) (leaf 47601309)) (.fork (leaf 85214097530891) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC false 13 27 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 950815326183454880137596502112)) (leaf 402165211875)) (.fork (.fork (leaf 136905372803241) (leaf 4522395)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 47961801) (leaf 140204578824415)) (leaf 4407783)) (.fork (.fork (leaf 65424633258023) (leaf 114912724082765)) (leaf 53957525620)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 85218258280459)) (leaf 70926620696633)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 426595820325)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4456857) (leaf 69827243663455)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 133606166782051)) (leaf 4309317)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 68726792429613)) (leaf 65426915254343))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 119311441764563)) (leaf 413038174977)) (.fork (leaf 57613155) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 29139004497941)) (leaf 134705812644067)) (.fork (.fork (leaf 106113677861009) (leaf 99517815234611)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 450892194535) (leaf 67627817787491)) (leaf 49930502200)) (.fork (leaf 4227429) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(incC false 12 24 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 84122371432583)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 138003407790235) (leaf 827006209981051255601953849414)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 50198970428) (leaf 1188499817268455151218130681952)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 95115071037453) (leaf 53975463)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 911196409186092210184164016176)) (leaf 50796579)) (.fork (.fork (leaf 42334217707533) (leaf 69827109511223)) (leaf 54335955))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 443375084243)) (leaf 58383297)) (.fork (leaf 4276535) (leaf 135804653068439))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 38521659407)) (leaf 4424161)) (.fork (.fork (leaf 88521357598865) (leaf 4505991)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 409682322167)) (leaf 4260161)) (.fork (leaf 66527500738601) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 123708011454623)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 132506789404841) (leaf 112713163448397)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 4358445)) (leaf 55056939)) (.fork (leaf 99517816021045) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 125906229502117)) (leaf 100615985488007)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 137996964618331)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 49059663)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 35737416622125) (leaf 4456849)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4571553)) (leaf 569)) (.fork (.fork (leaf 4473321) (leaf 4374849)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 476933612333) (leaf 438945358537)) (leaf 53942691)) (.fork (leaf 132505178595533) (leaf 4227421))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 226)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 54663675) (leaf 123710025113807)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 54696447) (leaf 134702859460661)) (leaf 67627683438675)) (.fork (leaf 29138736029701) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 137997233135739)) (leaf 35736342749201)) (.fork (.fork (leaf 4440475) (leaf 54499815)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 445120127705)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4440469)) (leaf 593)) (.fork (.fork (leaf 55220799) (leaf 649)) (leaf 671))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 51697809)) (leaf 69823350956063)) (.fork (.fork (leaf 58384725) (leaf 106115288703129)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4972590)) (leaf 58186665)) (.fork (.fork (leaf 51407077454) (leaf 643)) (leaf 51533949))) (.fork (.fork (.fork (leaf 42145980485) (leaf 44531361898505)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128108608643271) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 139104933028021)) (leaf 132507057627309)) (.fork (.fork (leaf 53565813) (leaf 23641312026627)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 48722395174)) (leaf 45631544647683)) (.fork (leaf 96214716899371) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 66524816023605)) (leaf 54876693)) (.fork (.fork (leaf 4334095) (leaf 135805726941411)) (leaf 428072395559))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4227369)) (leaf 30238650343447)) (.fork (leaf 112711552868493) (leaf 409816556279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 56335047)) (leaf 4424149)) (.fork (.fork (leaf 44964896879) (leaf 64328745918563)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4227425) (leaf 4260111)) (leaf 35737953542169)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4489665)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4292961)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4227457) (leaf 29139004465157)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4587983) (leaf 118209782145159)) (leaf 53332287299617)) (.fork (leaf 4538777) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 132506252353681)) (leaf 4571527)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4366867)) (leaf 50403315))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 50064736314)) (leaf 454248047345)) (.fork (leaf 136904298930329) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 127008962797667)) (leaf 134702322458677)) (.fork (.fork (leaf 4530727) (leaf 56515293)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4292891)) (leaf 103915996749877)) (.fork (leaf 50026437) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 57252663)) (leaf 101716973658265)) (.fork (.fork (leaf 4407791) (leaf 141303956119769)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 4456951)) (leaf 4440573)) (.fork (.fork (leaf 50601672770) (leaf 585)) (leaf 49272681)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 141304358969585)) (leaf 136905372803303)) (.fork (.fork (leaf 4358513) (leaf 22541666164741)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57990033)) (leaf 140204578889919)) (.fork (leaf 4407711) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4407707)) (leaf 103915460059181)) (.fork (.fork (leaf 4325683) (leaf 112707257475149)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4506097) (leaf 58384753)) (leaf 58384685)) (.fork (leaf 123709890896077) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4489729)) (leaf 4440531)) (.fork (.fork (leaf 647) (leaf 4489631)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4538779) (leaf 625)) (leaf 250)) (.fork (leaf 83022322917507) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 55810695)) (leaf 123710025162959)) (.fork (.fork (leaf 48930482233353) (leaf 58384737)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 762606125262424593148619816980)) (leaf 106114751766673)) (.fork (.fork (leaf 4325729) (leaf 841863304062557166928214392852)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 96210421899279)) (leaf 52229017165851)) (.fork (.fork (leaf 124802288099427) (leaf 137997098901595)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 50976825) (leaf 67626072694811)) (leaf 103915996995637)) (.fork (leaf 100617059360903) (leaf 390084141765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 124808731320451)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 136905775554777) (leaf 58039191)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4489723) (leaf 35736342749209)) (leaf 469282267927)) (.fork (leaf 137997098901619) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 42280214599)) (leaf 105015105675311)) (.fork (.fork (leaf 64328477483107) (leaf 7129)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4292987) (leaf 140204578889967)) (leaf 1163737994057491022557568221270)) (.fork (leaf 4243835) (leaf 49649559))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260119)) (leaf 101716973494325)) (.fork (.fork (leaf 4506083) (leaf 457335431929)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 154) (leaf 141303956250849)) (leaf 56171187)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4456903)) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 134702322327605)) (leaf 49305453)) (.fork (.fork (leaf 4243837) (leaf 54091759734)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 55450203) (leaf 70926621089889)) (leaf 140200686117039)) (.fork (leaf 70927023825015) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 400420168417)) (leaf 4243763)) (.fork (.fork (leaf 42682916941) (leaf 4243781)) (leaf 51894441))) (.fork (.fork (.fork (leaf 414648984323) (leaf 1109252612881106658073752371264)) (leaf 4292939)) (.fork (leaf 4235779) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 1084492905179650891422031331382)) (leaf 46732801122309)) (.fork (.fork (leaf 100617059377319) (leaf 70927023824991)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 53926305) (leaf 792320313167227029817276104736)) (leaf 4571547)) (.fork (leaf 136901614297269) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 901291679798411096616602468428)) (leaf 473846227747)) (.fork (.fork (leaf 136901614280873) (leaf 4325653)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 85214097530899)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 53330676293663) (leaf 56924943)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1208304440340565946931072008296)) (leaf 29140078370853)) (.fork (.fork (leaf 62125695672361) (leaf 140203907735783)) (leaf 50944053))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 53286355050)) (leaf 4210959)) (.fork (leaf 423508435741) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 54893079)) (leaf 24740152582149)) (.fork (.fork (leaf 56548065) (leaf 26940249612297)) (leaf 4309293))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 411293131515)) (leaf 131407277777123)) (.fork (leaf 132503030833297) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 46977351692)) (leaf 55253571)) (.fork (.fork (leaf 68725718556701) (leaf 51129505521691)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4342099) (leaf 141304224686305)) (leaf 452368769771)) (.fork (leaf 55073325) (leaf 51878055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC false 27 9 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 53328528777233)) (leaf 4432411)) (.fork (.fork (leaf 52617515) (leaf 123708011454617)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 452503003883) (leaf 931005867666333557035696324664)) (leaf 58006419)) (.fork (.fork (leaf 411561599739) (leaf 473711993635)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 467671458581)) (leaf 54494462076)) (.fork (.fork (leaf 92918464454791) (leaf 138005287166179)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 57285435) (leaf 62127843434573)) (leaf 105015105904687)) (.fork (leaf 68727597867061) (leaf 51140685))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 17044242358287)) (leaf 49633173)) (.fork (.fork (leaf 67626206978075) (leaf 4260209)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4473337)) (leaf 4276521)) (.fork (leaf 641) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 132504104607917)) (leaf 98)) (.fork (.fork (leaf 4522423) (leaf 48497367)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4440523) (leaf 454113813233)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC false 23 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 141304358985967)) (leaf 635)) (.fork (.fork (leaf 4440533) (leaf 1247920940039705221737177874552)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 402433680099) (leaf 861672761804897222335639683100)) (leaf 4530727)) (.fork (.fork (leaf 68727060930605) (leaf 140204577906811)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 846815668756404478836625522758)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 461496689413) (leaf 54843921)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 123705863954585)) (leaf 134705544077493)) (.fork (leaf 405386830573) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70926889607277)) (leaf 35737416605737)) (.fork (.fork (leaf 4276601) (leaf 53331750412305)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4227409) (leaf 139103322218709)) (leaf 822024830477183337389646970892)) (.fork (leaf 4358441) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4391293)) (leaf 47978187)) (.fork (.fork (leaf 99515801968661) (leaf 831958574674898568059785117712)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 127005338443943)) (leaf 112707257376845)) (.fork (leaf 841863304062539150880236142612) (leaf 132506252353743))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 24740957921293)) (leaf 138003407855771)) (.fork (.fork (leaf 134702591025205) (leaf 69826975031351)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 4391291) (leaf 4522393)) (leaf 87420906365063)) (.fork (.fork (leaf 4276565) (leaf 657)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53328528793617)) (leaf 4276567)) (.fork (.fork (leaf 4473237) (leaf 53762445)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 35738356146207)) (leaf 931005867666333555936184696888)) (.fork (leaf 95117218521101) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4440499)) (leaf 4309265)) (.fork (.fork (leaf 397735486167) (leaf 69825364418639)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 990405230067978467210733617168)) (leaf 133605897429091)) (.fork (leaf 50763807) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 48715557)) (leaf 137997233119347)) (.fork (.fork (leaf 4391295) (leaf 4292877)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 653673446877058986333161201668) (leaf 141303956299993)) (leaf 48588161060)) (.fork (leaf 4211023) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(monoC false 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 54319569)) (leaf 414380516099)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 55040553)) (leaf 5218380))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 43891023967)) (leaf 439079592649)) (.fork (.fork (leaf 131403384741935) (leaf 55531042086981)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 96216999387271)) (leaf 57645927)) (.fork (.fork (leaf 4210971) (leaf 4309347)) (leaf 4555191))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1084509830141125496230477217846)) (leaf 4456927)) (.fork (leaf 35738356228129) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1247918824308831417896466317432)) (leaf 114912724033613)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 443777786579)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4227393) (leaf 85222151577731)) (leaf 629)) (.fork (leaf 4374813) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4309289)) (leaf 139103322218701)) (.fork (.fork (leaf 47421063) (leaf 1105924)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 122) (leaf 461630923525)) (leaf 123709890928845)) (.fork (leaf 4424105) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(monoC true 9 4 (by decide))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 141304224751857)) (leaf 665)) (.fork (.fork (leaf 66526426882073) (leaf 34636696870927)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 478275953455)) (leaf 69827243532351)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 138003542139035)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 70926084087873)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 105014032031895) (leaf 99509896421429)) (leaf 4342019))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1257824460501553204927940493436)) (leaf 70927023743073)) (.fork (leaf 4227417) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 59930430972003)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 141304358904033)) (leaf 58384669))) (.fork (.fork (.fork (leaf 470893077275) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 52232104501263) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4342045)) (leaf 411427365627)) (.fork (.fork (leaf 55528894341157) (leaf 4276569)) (leaf 4276563))) (.fork (.fork (.fork (leaf 48453926946) (leaf 92919001325703)) (leaf 4325755)) (.fork (leaf 56908557) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 43354087511)) (leaf 397601252055)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 97318390292525)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 78624276406403)) (leaf 4456961)) (.fork (.fork (leaf 69823216672815) (leaf 4473257)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 945862961526514563876414799934)) (leaf 47235773)) (.fork (.fork (leaf 70927023349823) (leaf 836910939368709853920291733522)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 107212249784323)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 128108474425541)) (leaf 5014110)) (.fork (.fork (leaf 130303739125805) (leaf 4555261)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 112705378295821)) (leaf 141304224555201)) (.fork (leaf 4309329) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 67627683438643)) (leaf 123710025179351)) (.fork (.fork (leaf 127008828317795) (leaf 1262776220732490710621275799678)) (leaf 4227441))) (.fork (.fork (.fork (leaf 4571585) (leaf 70927023808609)) (leaf 419212944143)) (.fork (leaf 49527799858) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x351667c82df0619350e67c884306192e5e5cb8cf89a8333e417b8cfa9a7f131c67c4d3d81f233e269dcaab19f134e63a08cf89a6f0dcc67c4d3591c633e2699ca8b0e56040a698c82b131224a4697c49d011134b6461831a9a570064694c3ed0b0533ae6758ce715f6010c30c834506aa0b240d9878b19dd349644f8cf917862efc67e4cf59a2e34542d98931151e038431a8ad119e9349e4d3873f0b92348464e8c9b192e18f42578d2719ce2bec6758c9d19360b240d98d1f0f160e2467784c506aa0f7c30c84f905ca057c6924d27868a010c21382e506aa057c5e68d0d8862343411e4d258af608f2690c98119363482691c9811a43279411e4d1f99ce2bec5fc8bf5059206cc3c58cec9a3b1a0431e84af179a010c21382e506aa057c64c857b0479346e50c86c5060134666738afb059206cc3c58cf29a2f1cbc68ac24b1a27344c68a8b4515dd345660f8c210aa22ac437d83951029344e5a38aee9a232e6455c4d0f868a109c2574d0d8af6225a683cce715f633ac68384c5068a0f7c16481b31a021e2c0af8cf305ca18641aa4d0b84de21f2684c9a71a0f1cfc2e48d0500860b940af863d1a0212bc1ef8427098a0d5466a83889a0b260434089e5112e33fa681c6d716e20bf2680c19709f21c142bd8cff8862324c11e4cfd853201c267dca5119ed33e637a8cf7905a11fa67accf516e20bf267ac6d7188e0bf45b98ab099e733346688cf1892e2fc441c4cef97e62fdc676c497199620e2675ca7b19d327e4673cafb0779339649185da99c7166c2ed4ce193f6176a66fc6a30bb5337641b85da99b712442ed4cd98eaa176a66bc2810bb533562ed8a4103dd334e2ed831103dd33462ed84d903dd333e2ed895f03dd33362ed81f503dd332e2ed83f903dd33262ed84ad10e5331e2ed80e510e533162ed8a9710e5330e2ed873710e5330632586e4997f09943724cbd8fde1b9265dc44b0dc932e603586e4996f2ba43724cb5935221ca659c24110e532c60278872995f2b2c4394cad8eba21ca655c38b10e532a647c8872994f159c4394ca5949221ca651c87f10e532862718872993f1f0c4394c9d90e6253426b4c9b90e60bfc26b4c9990e6218c26b4c9790e62ad426b4c9590e61d2426b4c9390e623ac26b4c918bb6084c0834c8f8bb6103c0834c8d8bb600840834c8b8bb62c7c0834c8990e621ec1f94c8790e613841f94c8590e604441f94c8390e625a41f94c8194d21b9263fc3670dc931f646b86e498f714ec3724c7982c21b9263bc9b90dc931d631f86e498e709543724c718fba1b92637c4430dc931b603086e498d710a43724c698dca01141864c678dca2b0c1864c658dca1d4c1864c638dca15741864c618dca19841864c5f8dca09fc1864c5d8dca1ffc1864c5b8dca116c1864c598dca01fc1864c578dca28fc1864c558af2041a629c67f020d314614f8106989f026c0834c4d8e06041a625c4c3020d3126083854912b9311e083864d12b93116083888107e5310e08384e507e53106083811507e530fe083896f07e530f61e586e498770fcc2d8810698730fcc0e28106986f0fcc35a8106986b25e41f94c338be20fca618c21507e530be59083f2985b1ee41f94c2b87b60fca614c93f07e5309e1f989bf000130961f9825f0001308e1f98067000130861f9876d0001307e1f983a50001307628f81ee983705140f74c19934607ba60bc62103dd305621681ee982701240f74c11958e07ba607c75903dd30361c381ee9817020c0f74c098dd207ba603c31503dd301643b81ee980713740f74c0183de2cdc2ed4bff83de1f242ed4bfd87d207ba5fdc1ef1466176a5fcc1ef060a176a5fbc1ef099e176a5fac1ef1576176a5f9c1ef06f6176a5f8c1ef11e6176a5f7c1ef11fe135a5f6c1ef0ae6135a5f5c1ef0326135a5f4c1ef13c6135a5f3c47906192f96054830c97c7298c1864be18e1e0c325efc33706192f76452830c97b728ac26b4bd98daa135a5ebc2fb09ad2f5642f84d697a7135c2a7887297a3135c3298872979f09b426b4bcd89ae0aec4394bcb83de058c4ae4bc983de26ec4ae4bc783de19044ae4bc583de095c4ae4bc396220c325e0c19d06192efe4f4830c977b1a241864bbb854e0c325dcc47706192ede530830c976b1c2c1864bb386660c325d8c89d06192ebe18680810dc92eb61868a430dc92eae373830c97530c3418986e4974f0c3443a86e4974b0c3408586e497470c344b086e497430c342ee86e4973f0c340fb86e4973b0c3400486e497370c3459a86e497330c3408086e4972f129c1864b9583aa25725c9ca1f12b92e4642b895c971f12ec4ae4b8d81e625725c5caa512b92e263f4895c970f2b9c4ae4b858ee225725c1c3a912b92e064ae80a7020d2dfe386895c96fb2574451810696f72574094810696f32574300810696ef2574582810696eb25741e1810696e72574493810696e325742d0810696df25742a5800096db25740b5800096d725744e2800096d32574328800096cf0c341c786e496cb06241864b6393b20c325b0c67306192d7e149830c96bb203c1864b5b88ce0c325acc001149625725abc0010de225725aac001063a25725a9c02b00012d463c68000969f0efc0004b4d924200025a5c0010c360fca5a4c22f00012d1e000845907e52d16000807d07e52d0e0008a3d07e5) (ReplayFast.packedGroup 6 0x3a5e1ef8b77192e0c6c3148e9713023adc1c484c51d2939ae5e68bd319d60b947508d0116ee238451281251cd62384512812507be2ddc3148eb707121314226868f0a0e1e7416a80889cd70c6c64d823d134e15ec4f2863d112e39ac2574eb7999e334c24b8839134e380434e85170f5e12bc31e89e515f208f275ace8d16ee20341488e591d5621f468983891902391c4304eb39be6280a758ca651a5209c2757ce8d08ca20ac4c4892918460c6c21a849d01113ab60cc841704a13aae5b88c490dae25ac6ff81170a223aa65178ea7905e03fc32c8af29d4b0e242bd8aa91d47225c2e44ea182be269a74fc199082e0f82723caa90f7a01344788a1715c2391c3694e9d96e2312436b8e7f12d5319648c8487128600940918701032a10fc4678a110c2604dc05d81c9076e0d74089824f18ca15d44738a59097e13dc17784110f753a6e33e80590a6a1ae45f78be917862ddc67c8d8d1b321c8c1ff81131546108c3f3871b074e164405287fb0a061e5c5008a8304723a6413c83b70176184c50888cf087e06543808123004a170c17784bf11ce2b4c19481910dd611843368abd0ac6137c1f54e99830603dc133808905aa1e74283868f0b0a11340c284c5010e0e243758c9109a2118418b8b389d2f172439f8e95889a1a3c283879d05aa0222749cc83190a321c3758a4508c22af418b800c9d2318f44d34e8d9d06179c4b54e8f97a633ac3608bcd11c2289474788e1144a08745e98ceb0d822f341508e8d134d3a3e4d3823d1d1a324c40d812508613a3631e87db1a0a2134735c5c90f5e2aa428b8389199e334c7354e8b9bee13d2744cb431ba204ca743c62f178627044008e8584c2296c5d54e838db63a0655b82730f02120c68b4e7f9bfe14444178af30cb203fc5178117101a18a4611831a9cfb16fc0f84e7b88a221f2712cc71187a32446458e249cf3392c72f4e7787da26d273ac53702b539ce44f804c9c7730f471d4e258e9e18dc71281e09ce3361c0f54e6f83d60f92736cc9b047939ae24b88391c021a72734c2b91ccf25ac101888312a139965ff845e9cc31cfc2e4898110361f6c54c8b170a2e398441c8e011c0e1a74340849709f2333c1ef84c50711398e4be8ba1065539866658cd3092e0e2467384c5068a0f7c21384f9095e18f43404e5f80ba230272ec5d9185a0c2272dcbc31a762a741304e59951e16cc2888e57905e25ac57981170cb228bc07f4cf5968a25ac08b8a2f01fe1964579882f0a2233d433b86fb1cab307c2a84e538c6a210417e4e518586393e579865901fe28bc726c11712d538e645782970d3630f46c483c50e9e38e40f54e1d9c3a2cfa71cc3f51c720782725ce371369392620b83ee9c8f0ec4722c3fd02e22722721cdf713ce1b3c56c4e419b62256271fcd73064e227c2284e319bb231c40ae8e309c7b1a6c4ac4e3b8e9e078271cca1d041138de1f68b3e9c6b22e45484e3390fa36b4718c1a7128d38be6db846d102e21f4369857f009938b64cf8dbb019d38ae0ad85370cad38a620b84849c4f28741fe4e25952222e45994e238b7e1792710c88b19ed387e45c82369c3b0fb400c4e1b880a14dc0074e1986121b4c70bcb3f07da2caa70ac43518460c6a709ca8f0c69384668a85b30a22077a68bc1df1326071c68b4e0f992e326c218823d13ca0492706c49706aa339c705c345084d382670088389a1b325c64d8d0c9c0f0b241a28427095e18f44d34e058a2e1a7424b4e03848a0354494898910562bac55485c90d02348427c83df098a113434785070f3a20ec0a6831a9c032bec3c54ce799ce06ca674cce9018137fe4988d169a2b038468a4d139366344a67bc2bd19ed37f605a8a6c9bf71c5419e4df9915a14226fbc12d131937d6305822a9be7107c01b4df1961e1e8a6f7c3c9125d37b62d681c09bd7282c3584de985b620fa6f3c4a101b53796545872a9bc70d5c4644de18a5205426efc43700a537761c888fa9bb715bc0c54dd993b619d26ebc2951021375623480909ba704744ba4dd18bda08426e7c40b0039373658d87b49b970f5449c4dc994321b126e3c2e910a5371625980ec99f716dc67d4dc3839633ea6e0ca1519f536fe35e8cfa9b7b0b8467d4dbb909633ea6dcc77b101136de67d847d0dc932066408cfa9b6b181c67d4db3844e33ea6d8c41b19f536be0198cfa9b5b2c2c67d4dab8f3e33ea6d4c3c719f5369e4968cfa9b4b16a467d4da3837e33ea6d0c31f19f533e667d888719f1367e67d84eb19f1367667d811b19f1366e67d897319f1366667d85eb19f1365e67d820f19f1365667d840719f1364e67d801b19f1364667d8b1919f1363e67d87b119f1363667d83d319f1362e67d85bb19f1362667d88330dc9361e67d84890dc936163bd808e9b071bb467d4d818fae33e26bfc43d19f135f602b8cf89af72b5467c4d798ec633e26bbc39719f135d667c803906192f0e5e18cf89ae733e43d2830c9ae32a3467c4d6f8e5a33e26b6c35919f135ae4658cf89ad314ac67c4d6782a633e26b2c9b119f1358e3188cf89ac3092467c4d5f887233e26aeccfb0f6e33e26adccfb07ae33e26acc93b19f1355e67c85bd19f5355667c81d319f5354e67c86c719f5354667c885519f5353e67d84b519f1353667c80ef19f5352e67c8a9f19f5352667c854119f5351e67c8ae319f5)) (q (ReplayFast.packedGroup 6 0x34042bd87bd047a01342608a1715c211cc74f86d29c8f2bac7574edf979a10c464b831b1dbe2fa45e68b4f16a22d346e28d431686269c2188d8903be173c723873d0c8e2b9405282ad074e18943f38ca115461c8a723c5030f2e280454182391d1a2f345e98ceb05ca057c6808a9d1bda2ddc7238bcd17a633ac172815f1a020f7c5f78a2110a22f0c5bb8e9b01f63a6413c8c6507fe308464b8c9317de2f4c074884f15420c9458381bd09e1391e314880d0522396443e8d131902218474e8e4707113b7e7468aeb08ca20ac21a8989125212740444c0f968a2e6455c86dd0596177c5bb86c317fa23047478aeb105626244948c2306363a342328435093a022274aca131bea3a546998bfd116e306c0348c0f1bd62f3c40e8bd11bf635e46b28949138e37cc76f8ebf101a3b5c0ef8b4517322ae4181848d0e862f3c36e82cb0bbe2ddc3618bfd180213341a3816f1db63afc4068b770c52322466a8d19134e0e241a28d1d09f20f7c262844d0d1e141c3ce82d50111322675f86c316ee33ac1aa82e51d42065c1968b2719123b440a68ec304ce03dc17a83df071213e47608680991332ec6398ebf0d8637b45cc8c89101a18a45bb8ecb032e0cb45938b9917862ddc5b88ec107120bd41338ec3029a19c44eb84e71a160f9c43388ed08aa16341a08e93197631cc0cd8e031b6e31cc0cd81a708821b5c31c89b50f4e2a8425c8a8f0a36160c689899f10c233e40564e0388823ab404f4e93892e339c1a28427095e18f44d34ecb8d0213e41ef80f704ce3b0c0a686711d920e24262844d0d1e3b2a644c3e51b0e0c243e78b3f154212e430e89b511b6017422088f1032232246354edb98460c6a76bc8c11dae0c6c31480d5125226244158aeb11c2367c5128ceb06aa08743608e910d0213e41ef8edb07121314226868f0a0e1e7416a80889dbf2d145cc8ab9060612343a18d43169e2f0c54e8851168621a453e88071b962dc45a3831910f2021474a8bcf17a22e6c5a884cd068e0f8c6f480c30dbe2ddc69988b7073e37ac40e8d79129237cc6b28dfb0dba0b2c2ef86c317fa300410b83dd0b820bb45108b4d12963b7c5cd8b9918e632ec0098473029206642be836d154208c4128816509b601742208b2311e20644237846111ce1bac25f82ef0b8600940918701053a016429a86b90f52366c3918aa30fce0e9c05285030f2e28045418c4513aa188c33584df07d62af43fd8c89022631ac2c88d9314ea178a76fc8c11dbe31b463783e510fa3a4c68b82c315e6196407f8a2f04160a445bb862901aa24a44c4882b15d6367c0ef8ceb0d823a4434084f907be03dc13381a5067200c435588c30ad6380c4b54e9398460c6a76fcd1715ae05645a28b9915720c0c24687431a862d3c5e18a9d10a22d0c4348a7d100e372c5b88b47063221e40428e95179e2f445cd8b51099a0d1c1f18de901861b7c5bb8d33116e0e7c6f5881d1af225246f98d651bf6375410b83dd0b820bb40b78a211bda37140098473108e06642be893306da2a841f7842b09b631144ea8edf1b22364c6ca8d970226173c73780fb0e460e1416189431546061457980250fce1964091890b01fe1c044128a2f032a2284105843f005e119446781bb1422124c02081470e36060c2c887fb1d260c6c21a87290b4a180c15b8aeb1b3e33ac3608e910d0213e40ef8eb9101a0a4472c8d0b1a2636b44304edf9a2e06641b683ef16ee37142f186e306860f941618af30cb203fc5178edf1d762bac6cf8ebd168e21445a28b9915720c0c24686df16ee34cc2be8aa109b631144ea821707ba1704176873d0c8e1dbc34583350bfe06ec24981470d2a01e436e82cb0bbe1b0c5fe8c0114422e6c5e18b511b3e33ac3608e910d0213e40ef8c67120a12e41dc8ceb0d321b045438e910d961a0446e84f90fce0e9c052850316061a9c1a7842f100a3ae418d8c83190a321c3758a4508c20df44b3895298cf3ae40a4831b18ce22444f08761190a044c230866d0dd629140d6856308ae137c3e587509d7b33ac56486c1191a3a441c48681155213e40ef85c91d723af276fc80d022e25aa76ec5bf0ee53b6e6678497134e339c1a28427109a1f6c1508af904793b5e64d8c9d047a269c67583550d823a4469085c91dae2bac75d4ed9958a33e43ab4ed791c22aa45128389043a333c15084971dab1f6c6738e0b10993b4e43388ec9da32f0c33889d71a1636ac6d688611a260f94767ca8f0b6614444f98ecd80ea25ac0b988830ba6132a765c5070f3a0b540444ec996e2312436b896b1bfe220c28885d313e63b1e265817300e93b1620b81989d87069419c8031140e0222760cccf092e343e4d38ce71a1e18f275fcd170d360f94727ce4f0585380e68b82c315e6196407f8a2f16ee2dc408b888313ae174c70184cb071205cc62480750dae27cc2888dfe9d7b348418d4ebb80a220ac4c48929093a02226cfcc9919aa34641c483451552010c2e486c11d22348a75cc3df01ee099c0d2833900622ddc3148eb916e2312436b896b1bfe14444f9807502e6132c2e988831b3e19c275cc389098a113434785070f3a0b540444d9f829a281c0444c899b6e320412c4c45988a32246478cc703f1366e6cd8d9f18d53a566f4886914fa030c2668347073e2c745f48bed17de356445b8d651bd6207275bc1251449) (ReplayFast.packedGroup 6 0x3a5e6e38b431d2e372c78a8b431dc63a2c090823f06be26946068de9103a04fa78ac8c1109a1f6c40d89810b921cfc2268eb29da30e2417a8267034a0ce401886ab11862ddc1c48b45173222ec55c86dd0596177c5a78225169a2f0c26683470c9209843618bfd1686371c5b8886914fa24ac24f8ed100d22304748868109f23c02768cceb16ee0e245a28b9911762ae4181848d0e862f3c36e82cb0bbe2d3c1128b4d178613341a3864904c21b0c5fe8ded0dfe2e6c4c5860511aa0d9478084f90d023a444608e8b03be37cc7684f139db60eb41014f11999e334c24b8839134e380434e85170f5e12bc31e8d050b921cfc2268eb29de3345c314880d1de63bc463683e505862bcc32c80ff145e045c4b54ef19de2077a787c44d0d1e141c7854e499bc237a45278233182a284a761cc73098232ac2398ec51d853bc64068ef11c923b9a786cccf19aa125c1aa89a719ce0d14213884d0fb6206c4c085c90e7e113434785071e171e7475a4ee79a2e39646898ee710c13bc660f8c211de13c26759844d0e7e348c2e44f07999e334c77f84971072269c6828f059c0218f4781c69d095e145c3d74f0187be1314226868f0a0e1e7416a80889dff172439f844d1d653bf64c08e518fb6206a77acea106362ddc6e28ef91dea2f345fb8d0107be39446678cd31d66125c41c89a7089a380439f869d0b92145c68287af1df539461c484c5089a1a3c283879d05aa022277acbcf16ee2d446a18ef517a231cc6678cd51d66125c1aa89a7089a339c760873f0b922604691881b09821f6c2398a9903322c5c1b6871d1ca23b0a77ac3891dde3bdc27c8ef49df712bc31e4ef9968618a44068ef31dd2077a77bcea117a232ec6398df70af608f426089a708e634740cc8ce906da0944728805c9deb0f7c262844d1d6539466f9849b129235e40674ee99a2e3ba46368e509de73a740ef4e4d9c9a28ba778ce831d02203442d8199054625ac62585e7022e0eb414881e31db6080a777cd0b11e20134044802905aa3bb62628ea49dd736dc4cf4ee99a2e396468988611dd20db41f78ee69dd3308460f888d10b613c42b48c4a9dcf3904728ce5107c939066c38e409dc737840348ee302413a4667586c11d213b960b9807513e5322666a8c8906a93b8e6088a129dc32aa45754c6796ee17246338e9d07122aa4575882b131224a424e808898cf172439f844d1d653af66f482329d77348475cc44d0b921cfa701cb4511762e6455c8b4f044a2d345e184cd068e192474c82609d272c9c685c32d1d97065c750cea105ca33ae0218ceb1a320d1276dcbc31bae312c0d3887d1cd7357c32a4ed197363b4427c8681134e347431e834519d21b0467388c1092e3a2c0908db7198226946fe8925019e36ec4cf851b1542175c0828daf1b6636d443e83e510c215ac7678d129d871a0427c8cbb18e637dc1288eb3089a1cfc2e487bd1a46013426088f100b93a5e44684f09d331b0c1b28ebf101a3a6474b8aeb1056262449480d50c523b0c18d4e9986ca3afc4068b4517322ae4181848d0e861b0c5bb8bcf1d3233ac1aa82e51d42308c18d86291cd63afc7608edb101a18a434785070f3a0b540444e6b87123ab427c857b15f208f274bcbcd17a633ac1728ea11a022fdc75f880d1d2e39ac2184ec3979a325c2188bf71d7e20340288e6b15d620ac4c48929093a0222768c3df098a113434785070f3a0b540444c899d7e20343148ec11d663b6e226873f0b922be46914eaf8e7e3aba76bc68f029a141c632c79d10753b3676686929d33327466a8d19134e0c6c1c483450c523ab468e84f89d3700a40264ead87be1314757c44d0d1e141c3ce8eae9d4b1e742268ca18d1e141a723c5c90e7e113434785070f3a3abe16a80889d6b0b540444edf884e33a40674c0f943a2342759c68f0a0e1e7416a80889d2b19c44eb888310fa174c0d384cb0dae05cc6ff80750a2227cc1f28d871b560c22744c36513161b0c45d8a21168a2e6455c886914fa29c43d586dd0596177c5a18dc716e224ac24f8dcb100e23545a388791d120c640428de91bc20c0c24687430dbe030c266834707c60e7c0b78851153a2e6c5e18b77044a18145a78b511b8a350c74a836513161b0c45d8b4517322ae44348a7d14e21b7416585df1686371c5b8892b093e372c40388d5168e21e474483191bc213341a386ff0f362c7454e8ded17362f0c5bb8605169e350c6f78a4f152a2ff45e68be917de35646ad8d5f1aca3acc7458c0f1dbe077c5e68bd319d60b947508d0118e63ad474b84311cd62bac7574eb59d6a2bac7574edf91823a3c5758eae981f252c5a28b9915721b7416585df16ee1b0c5fe8b4310d229f44038dcb16e22d1c18c8b4f17de350c5e184cd068e2c745f48d591aca357c6ad88791bd2375410b83dd0b820bb437f8a9d17363a2c6078c731976004c0a48edf1c8e2d145cc8ab90dba0b2c2ef8b7717fa2f345e98ceb05ca3a8468083df11c23a3c512812519423a9440d8cbb18e62e646678cd3092e20e44d38e010fb61a7454c8517126a1ebc45a84af019e18f468289e5128a08f402684c1093623c42398ead1cbd3a961c484c5089a1a3c283879d05aa0222650cb77194218a418d8c9b03be08f474e8ea49943077c4068b771d1a39641488d1310fa3a7443083891552172444b8c8118e6))) (q (q (ReplayFast.packedGroup 6 0x150c130845d068e002c74b8b9b16ee262c46a83651b8e37145fe8efd118a288478a8e81100229f42a98b711de218a46088c3918ae20346fa81df12d63afc08b8eab1d1a3b9c0f1829118420fbc73f836d0dae216c0cc8f1314b9304668b8de1100229f42a9845d068e0f3c6084f1598460c6a77ecb4d1a862f0c3028e03175611741a385a716e2371c5a28b43093e366e2768691048d30465e18b7116863bc43148c57101a077c4b58ebf1cb2045c7468ee71a2628bc14883ef000639fc43080ff06da0bac36b8659111a243c2b48af309e20b0c6ee83e5142636c460e8c1114ca18ec73d4e979a862d345a78605044a380c5cd8bc316ee0354494898910562bac74b8eb90cbe156c1308a5b17553a5e6a18b4d169e18141128e0317363a5a782cbf7199e334c24b88391e0a269a75cc8e1144a2f3467f8bf71dee17245548389199e334c24b8839134e247c3ed8eef906a2a644cd893499ff087440d82a1024a33fa77bcee90a2e1ebc2578bcd1a0a3c0631e89a69dd3164c245869d123e33ba5cdcbc317ce1b0c77fcbab04c2199c40c85429d2f380c11286051a862d345a78bc31d2e350c5a68bc314b62eac2ad859316ee3bfc1c48b9b0d0213e41ef84c5089a1a3c283879d05aa022274bc2610c92150c1a382cb11ca199c5d58be5179d3a6628b8ced89161a7448f8cec9e0f1fdc6398c9506aa109c1a28ce7092e36dc72189e71b823c3e0ad899f05d61c7a684cb771a113b8e6ef87ec9e13275c788cebf1dcd3926703863d06aa12bc6668e050f5d3c365e1864908ba3a12781ce0706aa333478189a69737381c1aa89a7199a3c0e31e8f03092d3abe42688c09dff333c66a849706aa269c34e8517162e2a643ed881b13023bfa701cc231d422d3c1128b4d17862d145cc88bb157213341a3864904c21b0c0b78b770c0a23541b28dc71b8a0c6c7788e03179a2fdc6808ead0712333c66984971072269c700869d0a2e1ebc257863d1a0a17247574e039b8a371c1b288d50c0a08945cc88bb168a2ae4266834702de0c6c7788e0316862dc44348a7d1256127c5a78b4d1786192413088510d8637b472d86dd0596177c181848d0e861b7c37f83e317362ddc4c58b471a662ff47868b45173222ec55c86dd0596177c5bb8b4f044a2d345e184cd068e192413086c317fa2d1c4288303091a1b7c6998e0314422d0c6e38b7110d229f4495849f1cb6030c3d5898b1bba392478884f90d023c247718e931a160bd4133844d0c9e13142b280291e1d3c4678883df01ee099c226864f0e7e15943de8f0e9e1b3c3478387351d323a4c5e78dc506363bc45bb8b7116a2350c5a18e971d223b041c48ead05ea13e413381a5067200c44d381df1a3a3ba41a28ce919ce125c6db8cc112d63c047778ef69e03230474581211be626946fe8925019e36ec4cf851b15421f3c3df8f01029a281c0444e979d2e2ddc34084f91d5a0e244b5831b07be03dc1338b7118921b5c3de804d03be3bd40444e978e7e113434785070f3a0b540444ed182422302780c9d710fa31bc6d78e950b993c1e45d8b4f044a2d345e18b4517322ae426683470c9209845108b431b8e2dc44348a7d1256127c06187ab1316392277ac1a5067200c416a8a070f3a053428386710b0a220c0c285d304ba132c43081731a2601d454786931d870d043d34f0d9e1a13e43408ec107123b8c7498d0b05ea099c226864f098a15940148ec29e1b3c441ef80f704ce1134327873f0aca1ef4761c04d05523a260c280890b0a0b54283879c9c933a247244ef18c523bc44068ebe9e130e24760ccd51d820d52771c68f0a0e1e7416a80889e231a3c283879d05aa0222787c04d01120aa416a81850f3a3be62c285069c07308c7508e03168a2e6445d8ab91686371c5b8886914fa24ac24f8b4f044a2d345e184cd068e19241308a210d86396c36e82cb0bbe0c0c24687430f561bfc1f1816f17362ddc4c5860511aa0d946e2831b1df23bc47878bcd17ee34041ef8f1107121314226868f0a0e1e7416a80889e1f37141b288d506363bc45bb8bfd179e37745bb8f0f1bba33541aa8ec11dc63b0c7844ee39dc63c344604f0f87123c3c5bb838916a2350c7778ef709f20f7c262844d0d1e141c3ce82d501113c3e77188c11d221a0427c83df098a3c3a77ccea10636380c5a28b9911762ae46e38b4f044a2d345e184cd068e192413086c316ee23541b28dc51df23bd45e68bf71a023c1c78083889deb3a4c5a28b9911762ae4181848d0e862e6c2668347169a08943248e5b1b8e2d3c5e182611bda1b0c4288a211c062ddc1b288d50c0a262c1f18ef5063637147688b45173222ec55c8303091a1d0c5e786dd0596177c5bb8bfd168e1b7c699831b1686371c5b8886914fa24ac24f80c30f562a2426683470dfe0e7c5cd8ccf19aa125c1aa89a719ce3b041a28681084e13e41ef80f704ce069419c80310d56230c74b8c6d18de0f9477f89811036077c3ed8ec9109a15ac460887d124a01a40904e97868a109c4d38e9700d2230442687db10363acc4c08eb89d2f0d1421389a7191a2e6c74b836d1b363acc6f9844d1d161cfc46085c9109a3bf26cdc345084e2e6c5cc823108a607a4759844d0e7e17243de8981009a206c3ed8a99109a2c5c460871d1d1604844d28dfd019e01cc4f081911b3604146c88d9318d5) (ReplayFast.packedGroup 6 0x36ec12889b502b6033c1b684b905d6121459f800f1e22275c7918dd90da617342868e95195626527aecb771d820e242628d0107bd3b5e76b831a9eb71a0427c83df16ee3d6413381a5067200c45b882d5140e1e7428387130d1e0a2c226873f098a17241c48d2118923234648831b0dae25ac0a686711d92220c1f285d318da132c0b980750d260d043d38a8f1a261a6c4308e4107de0db424281350b8a348a7acc0f71d260f7c1c484f91d821a027abcdf910613d567498267034a1c4c3ce82d501113d4e34788a905153a76674871d1a323a741aa4efb9df6269a7a8cd651cd13d3e63683e49e9b25ac44185d29e97033c24b8ce70e393c063d784af1e013d26039842515e13c2678480889e3b339c78e84969e132ddc1c48e9304ce069419c803105aa281c3ce85070e261a3c145844d1a4e131418d83df029a13e43408e911e120ecc4608bdd1a013c26283868f089a13141ef84f90d023a4479b8e9304ce16140c281a50e260a2c69d8b611786197c1308ded15822ebc5bb8f0917ba08f44608c990b8a31cc4d383551a3a39841a28ce91e8d3c26283868f089a131468083de9e8f339c24b8db71b863d1c31c89b5154212e428d8b3f133e207c0cd80cf1e123c8a7a3cbc300ba2b6424d82d31e8d3c3e6db8c7313ce3c3c7214f4783360f940678e4f13ae3c8a7a2ce290e613d0e34785070f3a0b540444f419bfa39ea79fc61f07da038a79ecf3d17e22fcc67984af16ee3cfc6698cd510720d544d3891f0916145c58b8a990fb6206c4c085c90e7e11347594f3f87123cfc31e89a69e7f1a0427c83df098a113434785070f3a0b540444f3d8b260354494898910562bac5bb8eb916ee3ce4226868f0a0e1e7416a80889737334c66a883906aa269c48f87db09162e6a79dc5171072247c2454cf38b260b241a287af084e145c1aa848b0d3a247c6794ef189f23b2c3408431192a3bc279ccf030d0213e41ef873f098a17241c489811e1a206a750c53318d2055a78bcde71e2d3a0e2f38e829d03078c7404d0b9a1600a2675cceb0d81345e1618d169a033a846804e939d260bd2765cecb0e093cde750857a9e6b088c1cc8e4b061134be4db8a649d5b3ab44c489291a5d3cce6898e59101a18a4611831a99db164c6764f199e32266a707cbcd1c1d34367508bcd1a193cc654c8b1706a93cbe727880d0c52308c18d4f2d863618a44064f2b9b62285c63a871112b23ca64878f278a6e000a792c711136e312a723ce4716e2312476086d712d61a0469084f903be0c6c1ef80f704ce3c8402687bd0e7e113434785070f3a0b540444f2390fa06e42284f219dea022262dc1a5067200c450380889c930ecc1454ef186aa3a764d384271df53a166fe86429a131a3c684844c9e1b333c66a849706aa269c34e87db1737145c701cb17153139be68b8df705860f946c38c7905a60e644da891d09722cfc7374ed7889a3b5a74bc7db134d3c6e78d8e971a862d345a78605044a380c5cd8b7711aa0d946e38e8d08ca3c347428eb915d63a6a786cd43169a2d3c786834711ca3a745f28bce9d3b350c5a68b4f1e1a0d1c0058b7717362ff46e282470d2213b47438a7d0aa6077c74e83891d1a119474d8aeb155217244c0881b0ff223946f58bc316e22eac333855b0596164c2a182c91cb60d14703831b1de218a47248c5718b620341488c9912d6269c75f8e59179e0d5468e87db1dce344c27c8a991cfe2cfc43083df0f7a2c5c36b84b9098a013438e8b2b0fe226dc1d1836b1c66159406781b91af21ccc6984e4996ee077c74e83891d1a119474d8aeb155217244d38e491a453c7e494849c9d5b0f7c3de84c5009a113412e89ef03093c760cd8e7a9d0b2f0c7424d319ad61e12703cc9d1a42381c1aa4e9b9d3634c421a4e9b98460c6a783ce931a160bd413381a50a0e1c4c347828b089a3c1c74d84c49e370354494898910562bac74b8d43169a2d3c30282251c062e6c5e18b7711aa3c6c75c8e858cbe156c7424f1b9a862d345a78f0d068e23946f58bc316a23c6c6a18b4d169e3c341a388e517362f0c78e8b77169a199c2ad82cb0b26150c1648e5b068a2f3c75680d5125226244158aeb11c2289410e8b711892333c66a8ec10dae25ac24b8355134e1a0434e84f90a2e0f7c58b80f71532099c3ed881b0542260411e81df128a326c026831b1dea0222756c3891d5a13e468e89a69e3b2eac5f28bce9e37379c428826102d212341878b3b1b022f3a78cc839123e20d274bcd43169a2d3c30282251c062f0c5a88e971bce2144130864902d2150c1a3848d05962394187866717562f945e78f1797d22fb40024efd82e20fd274bce03044a181446a83651b8e3a5c77e8bef17d2350c5a68b4f17362f0c5bb8dc5048e1a4474384ed14fa154c78b8b770ab63ae45758f19105626244948e8d08ca10d424e80889e33308c18d4f179756296c13081690cbe123475c840d15d635646ad8f1716e23bc43148c57101a077c4b58e8d1d7e39642328ee71a2610d473f800310c21ca436b82eb0b4a15a44878603015a0adc7894f1798460c6a77ecefd17ca350c5a68b4f0c0a08947018f0d068e23945e74f139b060612608c5c915522bac4158989125212740444f15931224a47468465086a12740444e4f9c9e345a77ecb4f044a2d345e18d430c0a380c5d586670596)) (q (ReplayFast.packedGroup 6 0x53427c804d0ce21a0479b8e91047a230464c8c73134e0d5468e8e61068a33a467384971b6e3c3c72189e71b2e36ec4da815b1cde033c25c82eb15e62cfc00786570cb23c4403980ff13ae10ec79185651bb21ccc2cc85cd1ea20ed278ecb7707123a4c13381a505161c4c3ce82d5011130460448b7707120b543ce85070d1e11342628d0107bd3dbe2c98f39089a1a3c283879d05aa022279ecb611a862f0c3028f1b0c5e33dc44588bb1756156c79e4f159de60e2478a8bf31ede2fcc5b08d3b17862f8c60582610c920d1c4728bce9edf2eac40086670ab629f41658f6d0aa6150c1308c0703be3a347978f3308ca0f944308e1518da36c47b78629063634846084f6f9d1a2f0c40682911e2239ec60f8c2107de2cfc640836d0972216c5958edb1ede312a78acb771de60e2478a8f1d1f0618a418d8d0d0b922aa4575882b1ef53c7678e8bdd1efe2ddc77983891e3a2f7471686290636325c2188f7b10562bac55485c91936225c79b823c9c5b34ec5b08bc30cbe09846f68ac103be3a342328e151e5e0f9479988611b6231b478e8bdd175e2ddc7798389101a0a447888c1f18420fbc3e78b3f06da2a8425c885b0a362cac7168ef107be1314226868f1f023cbc1f28c6d101a3afc78883ef06da3bcc60f8c211d1a0a44560885b134e2ebc79988611b621f3c550851b1a762d845e1865f04c237b459f84b9165638b444684651c2a2d0c044849d125226244158aeb1f0a032c7b94f8597ba2ddc1c48aa90b92348c31e84af084e0d5464a8431112e3cdc11e4f81851622a4494849d01113dfe2c98f7e9e2b2ddc5b08bc31a862eac22e88010ab60d1c53e800b14ae3c5475c8aeb105626244948e8d08ca385424e80889e2b2ddc5fe81df0b263c0c5bb8ef307123a347978f3308ca0f944308e151b0e31b46d88f711bee3a2c0908df31bfa167c4928309167e12e45958f150d0213e42e487bd1a42013418d8629052221f46408a170da53c565548aeb10562624494849d01113e0e5bb8f8303be3cbc1f28c6d101a3c441f7836d10b622346108c1f1d7e3a342328e151e6621845bb8f67089a1a3c7798b431e2a312c2b484f101963e0278ac1df1e5e0f94636880d1e220fbc1b68ef3183e216c746829118422b0476d8d3b16c22f0c32f82611bda2cfc25c89b516561f3c550851b0cca2cc41cd8c231e6621846d88bcd1a022fdc5e98baf16ee0e245b88f15193e3d044158aeb15523a3c3de8c4b19ae15a47c28f771ce6376464081a7128d39ce4818e7b10fa14b47394f8598da23041e282f1088237f40518e7a9f073ae4575882b1e293e06145808911523c7a7bece8d08ca3df470a4f1598463c5418d4f7f9e063a342328e1516ee3bcc1c48d050b922aa4575882b1efb2624494849d01113dee4c48f799d1a119470a8929093a02227b9c4f10ad2312a7a2cc811edd3d066668f41193d3dde31d89b71cf639cc43e4f41978636dc6e08c4b133e3dbc7a04edb9db625ac6258117075a3a041014e2d97860d1467482c919ce38b278ec1df175e3a342328e151e3a12740444e2d9c02125c6658db71072312c7168dd9034e3dda716cdb71cf63c8c6fe8e2c9edf37647bbc63b128d3c767798f1d089a1a3c79783e51e6621846368b7707122d0c494898910562bac55485c9130222a41458f771a762d845e18b771de60e2479783e51e6621846d889291e3a113434788a905163dbc32f82611bda2b046368e8d07661b3c7a2831b0c5220341488f11183e30841f78b3f06da12e442d8b2b136a2b646fe8e7b190237647b98c4a9eef23047488d2113ca0c6c314880d1d7e3c4460f8c2107de0db4446885b047a032c278856918953dce31d8e329e8b1b3c1d98f449e3b3cbc1f28c6d1d1a2ddc1c48bc31e721314693859307be0c6c56084f90c521a0479b880d05223a4478888c1167e12e44da8d01047a130416989a7088234746fe8f1d06893dc65bb8ef307123a342328e150e52169430180af0eea0dc4512821d013a3ccc430859319e63dc44d3805f1976230442680e71ee60a8411e8c9906aa2c5c6608e049ee33cbc1f28db116ee3dc41458f6f093a02227bac929131220ac65d8aeb1eca23027b9c7db134d3dbe6368d8712523dbc4c485c513ee20ac4ac8aeb167e3d9425c88c1136a0ecc169805c9ee3164c79c844d0d1e22a4494849d01113dbe2c98f03125226244158aeb1552348c2e44f6d99e612bc31e89a69ed71cfc26285c9071226045cd881a9ed3379c1fb4cef8592339c7008cee9ecf2f3468083df0e7e13142e483891e0a3412724cde716753d962c98cf311c2289410e809d109a3d946678cd5092e0d544d3869d00be145c7244f6587122aa42e48e9793023a5c40d4e49962e039a7b1cf630f3a1c4c7244f6385aa02227b0cbcf17fa1d0c32d81fa9ebf16fc0ff4f078ad621f27a2cc83190a321c7508f450a253d1e38988a90f3a1a3c41d844d029a349c18d4e9596ee3b041c485070d1e113426283df09f23cdc7ac8267034a1c4c14585851d2237b45e188c118e61b3c74a8369030a3d7411e8c99134e0d5468e8e611e8e0d1274acb771eb2099c0d2871305161b3c6398ec10712141c347844d098a0f7c27c8f371d96342c5e18b71009a3a547838efa9d2b10c411e8c99134e0d5468e8e61068a339c24b8db71e1e390c4f3896b1b2e) (ReplayFast.packedGroup 6 0x21846d88c6d1b0e25641f7836d167e12e459587cf1542146c3328b3101ae22342c98b771de60e246778ded17863bcc6258f451d1a3d54735896b16ee0e242328e150e52169430180af0eea0dc4512821d013a269c02f8363063618a42b4880d022e3a047848203199218ac1aa83d119123a347aa8f4510fa2f0c73d8655197a128c600813b19da22d40674d1184c219244e0834714fa002c2ac8bfd025e39ec1e08925048e1972703c1df1d1a3d541b28f2f07ca31b446a8f3310c236c46e28d8712b22cfc25c8b2b1e8a21f474a8b771e3637245b08bc313e21ddc1a3800b17fa04bc73d89251ee13bde2c98ef71c0d3de65bb8ef3071217245548aeb105626247bc4e879b922d8469d8bc31a862d144458cf70c5e3a1c68884cd068e1ddc3248f6e9d0f18bc6e48bc31d0e29f457689f1043217dc77f4e0f9c1e0d5458b823d15323df63ed82a09f072624494849d01113b5675c8aeb10562624494849d011133be70385c915522bac4158f7a997b3a347aa8ef316860c6c314880d19793a560ef8e8d1eaa0d9479783e511aa3ccc4308db118da119470a8ef31e3637146e48b611a762f0c6a187fd0cbe156c5608f5913e2098467b8de311163a546058c071756050473d8f5b19de17e44c18ebf101a18a418d8c85190e349c2268ed51e8a312a677cef31eb6077c79783e51e6621846d88c6d1b0e256459f84b916563bcc7a28c4a9d2b3a54406862918460c6a74acef31d2a12046254e959a760e046a18bc31d2a2fbc5f48d5919de2f4c5e68dc506ca23540ef8f2f07ca31b4788800305d6243c59f84b916561f3c550851b07de0db433280d71de62b0476d8ebf16c2197c1308ded0ab63ccc4308db116ee0e247c1814117562ebc7be882b15d62aa42e48d051e021c744b58c4b022e15a47a28e8110fa10846b58f090406033c6c58d8d1b1e18ac09d80ad19ae273c4cf4f839de6077c6e2836511aa3cbc1f28c6d1e220fbc1b681991d7e2b0476d8d3b0702350c5e18bef17d2356459f84b916561f3c550851b0cca2cc406b888d18460c6c3148b610cbe09846f6855b1e6621846d88b431f062eac5cc868312d6312c08b85691e8a32f4740887d19c2357c31582029eab0a443148c2306353b5634783e106da1214289828b115224a424e80889cd739ac43e4cdd9a0a172274acef31d2a12046254e959b8a0d9446a81df1e5e0f946368f11167e12e459583ef06da2cc406b888d1de62b0476d8ebf1e6621846d88c891b8a0d9446a81df1e5e0f946368f1107de0db40cc8ebf1de62b0476d8b3f09722cac3e78aa10a36199459880d7111a34ec5b08bc30cbe09846f68f1b1b921ff44f8855b16ee3ccc4308db11a862d0c74a8dc506ca23540ef8f2f07ca31b478883ef06da3afc7798ac11db62cfc25c8b2b0f9e2a8428d86651662035c4468d3b16c22f0c32f82611bda3ccc4308db11686300465e8c4a9d2b2ff4005834702ee0aac74a80271cb606bc5d58b990d06312c5e18f45197a21f473d8cdd1daa195274ac1df1e5e0f946368f11167e12e459587cf1542146c1f7836d0cca2cc406b8199111a3bcc75f8f3310c236c474a4c8998462ddc5a1896b1896045c2b48f451d0213c443e812f08422ff41018f0903f618ac664848d19661d0c64f8bd1179d3426178868298230d1c0058bfc9dab128c4114f639302172274acedb1bda378c5b08bc31a862d0c4b58c4b022e15a47a28cbd1d0221f473d865505b2357c32e8203004618ac5d58ce117321a0a7a0c2030ebe3c2265ecc23178615a47a2896b09e221f408b86551d02357c1018f090c5633246598cd7193e32f47a04f5b834e312a735c4211cd53c2646382029eb318bc6e48bc30ffa197c7b7c9f104320982710c62f1c413cf60a08baa9e2b376450b89469e373c6c3178cf7111627f445d859d118a08944c586051b8e23541b28dc516c234ec5e18b771a863c5478d862f19ee222c4fe88c5044a18146e388d506ca37145b08d3b17863cf47b78bf317c6302c1308649068e23945e74f6f9ede2ddc7b3844d0d1e141c3ce82d501113dbe0ef8b771ede2ddc7ac8267034a2d8469d8bc30cbe2b041308f091eb63a547488ec107123d8c4608bdd1daa1e74283868f089a131468083de9dab0b540444e959d2a2f7476a879d0a0e1a3c226873f1a0a172276ac2d501113a5634084f907be2ddc74a8f5904ce06943ce85070e261a3c145844d07661cfc26288c10b920e244d38981199e335440d84971daa0d5274ac2d501113d6e7ad808916ee3b041c48f011d3a3d6413381a5067200c45d782d5140e1e74283868f089a131469383df0636053474a8bdd1a013d6e7ad80889e133c246088ec119aa0d54667849719ce0d1421389a71302348440d89e506361f6c4268ec10d0213e41ef80f704ce0694667849719ce0d146848bdd047a322446084c118e6022419c80311922323416a8a070f3a0534389867105163b241d983e5026a361c16981ab1cfa07aa684cd090a0e1e7416a80889823172439f844d0d1e141c3ce82d501113c265bb83891a762d845e1865f04c23c241b48c111eaa0a2c48a8089009a0b546858eec98233c245d78c1117aa2f7478e80891b0234ec5b08bc30cbe09841b48b7707123a4c13381a5067200c46f683f115820b54503879d0a0e1a3c226864f1a4e131418d83df1a16)))) (q (q (q (ReplayFast.packedGroup 6 0x348a78aca171bb2320478a86d31cd237f46b287849c0f3ae47b64c41942e320459f800309720bac595890f1e2a29946288c409a032f346804ef19a3a3bc2756cb7707121a0427c83df098a113434785070f3a0b540444c41942e0fbc001836d05d6216c4878a651882307c6254d3198ea3b6c06a8929131220ac5758b771eea3ae47b68edb0d0213e41ef84c5089a1a3c283879d05aa02227bccc75034e3d1459584b9167e1a6c7204f759d26099c0d28edb1e360d946e28dc916c21ff432f8e5b0c5e33dc4458bb513e2378c3c38a771eea3a4473f88c10d1e113426283df09f23cdc04482d50f3a1c4c1458cbb1f071b3c11e8e799182361c4fb82d31cf22562655cf67107233441aa8e61134d3d7660080cf16ee3d9c5e18f5d117e35e41a5807717aa2eaa7bac68109f20f7c262844d0d1e141c3ce82d501113d9676d85c90e7e113434785070f3a0b540444f4192b238dc1384e6b90fa2ef46c38dc917861ff456089f11cd6378c10181b10ebe31b44ac83ef167e000c1b684b905d6035c138890f00e602b46fe8d8d1cf6375c7a04f05934e335431e8f05095d3a6e76486711a5f0534611831a9d732fcc75c4ee589963b941f24c678afe162a77bc41701ad3c166698f049cff3b6c283879d05aa0222782cf0517e22fcc41c83551c023b0621382c906893c167828ec09c2b337c66b4e039302279440d823d1932269c1aa8e030fb53a5627c8f3704793d5678b8b3b1d3a35ec0674f339afe2cea779c583167e299461989589db70d946e288d51db6373c2368ef30c52308c18d4e8d975e31aa779cef3101a077c7468f2f1e66308460f8ebf1eaa0f94430887d18da39046d58c8107de2cfc1b684b910b62cac7ad89469db723541b281df1db62ed45e08bbd111633dc3178e9516ee3bcc1c48e8d08ca38547aa887d16c234ec5e18e7f17e61b0c130865f1eda34842e48aa915d620ac4c48929093a022273fcb771de60e2474684651c2a39fc32f8ef70b922aa4575882b131224a424e80889cff269c79783e51e6621846d88c6d16e225ac73f86d7034e3d143df8aa10a363bcc693844d193a320474684651c2a2d8469d8bc304c237b44288c671a1a34841aa8e910c7a23042578cbb084e02241a2849d19ce24a424b8989033627bc4cf8dc303093a560ef8e8d1eaa21f460f8c211de63cbc1f28f3310c236c46368dc5063618a44068f1107de2cfc1b684b910b62cac7ad8f4518953b6e0ef83651e5e0f9446a8f3310c236c46368dc51b0e308460f8edb10b60db41f7869b12b1319e746846518ce385276dc3651e5e0f9434d8edb1de612046254edb9d2a3b6a784c51709161a7448f8cf09c1f269c64e8c9b043a1ebc257863d1c1d3a5678d81df06ca3cbc1f288d51e6621846d88c6d1b8a361c4ac87cf15422a4474a8b611a763c246438c831b922f0c3fe865f13e209846f181391bda3a82784cef716ee3bcc1c48e8d08ca38542e48aa915d620ac4c48929093a022276dcf1b1d0e0c6c314880d06ca077c79783e511aa3ccc4308db118da37146c3895907de0db400182eb121e2cfc25c8b2b0f32035c4468e951bc23a347aa84651c2a2ddc77983891b922d8469d8bc3168625ac62581170ad23a042788edb0aa60dd45608a7d05962704227826113e2378c05e8a771e122fcc7b6868109f234bc74d4f098b2637742b4800305d6243c59f84b9136a0fbc1b6879907123c244c4882b15d62aa475c8f651e061a0427c87bd009a26dc5328089074612740de8f75195632c472f4f09925212740444edb9bba36c46368bc31db63d147358f090406363431580ad19662a040de4ed59bbe098a74dcaa915d63a6a74ac3651e5e0f9474a8ed517e63db47c189f71a463de27c1c36511aa371478d8ed51d0e3a545f98f6d1f0634847bc4f8383be3cbc1f28f3310c236c46368d8712b2000c175890f167e12e459583ef06da199406b8bf31eda1a0427c859305923a347aa84651c2a3bcc5b08d3b063618a44068b7707122f0c4b58c4b022e15a47408f8310562bac55485c90f7a260440d8d2f04c2270453e85530ff23b6c5ff8bf31e8a269c43e87db153239ac78482031b1a332431582b5015a0d5466b8df9136e37ac58b813b009a1c7406785fd1aee34c2697c7bd01d60b9c0268ead1a5d3b5674a83651daa3afc406862906363bdc7bc4ed59e363a1c7798ed50902312a76aced511aa077c79988611b8a3bcc6258c5106ca3cbc1f28db118da361c4ac8e8d07de0db44468e950b26119470a8b7707122d0c2788f8310562bac5548eb90b923ce47818981089a27943478089093a24a4454828b019608f276ac36503be3cbc1f288d51e6621846d88c6d1b8a361c4ac83ef06da000c175890f167e12e459580d707363a542c98e8d1eaa2ddc779838908ca385478d8dc916c225ac6258f4510fa3b54703816f06ea0d1c165800b069a113c5fe89f119de077c18d8629101a045c74088d51e6621842b4812f1802164c781868109f22ddc79c83651e5e0f946d88ef3071237145b88f710f0e11244928f7b10562bac3f88aa90f7a01344db8a65056a240c1d18d8d1bde15947848a0f117d381e5e1836503be3cbc1f28c6d11aa3ccc4308db11b8a361c4ac8b3f09722cac7798c4b1e8a3a347aa887d09da1a4474a8b7716c234ec7038de31a22077c79783e51e66) (ReplayFast.packedGroup 6 0xfbc0018cf706da0bac317885b121e396c4288c1f1842312c0268185136e15a46c182b49d633a1c75880eb05ce01340c28f3d04ba360c4eb8f111c9e3d3a758cd3b16c23c6c5bb8edb01aa24a44c4882b15d63d947038dc90ffa27c46f18e8701120b543ce85070d1e11347828389098a0f7c6808d0f1e06380441c8f011d3a25ac693831b1d26099c0d283390062281c0a686711106174c265817300ea13e479b87130b0a2f0c32f82611bda342c32783f115823a4469881df11aa0d946e28b431d62275c7278ebf183e30841f28d8718da25647ba83ef167e000c026836d09720bac446885b0f3226d44878c4b136e12042b482b509e229946c18deb06d60e8c0c280cf0aca35ec3998e5f017a0a2c065823c9cbf37744608cbb1cbe130436781bc9d632f0c5b8887d1a1a04bc4608e7b1e4631cc65d8dfd0782033c026836b1e6a0f944f985111bfe1b5c4db85691d62162a788cf11183e30841f7800306da0bac42d890f1e493cd66c38f349ecb3b6c04482d50f3a141c347844d0e7e34c47b289811036077c06a8929131220ac5758f1b11aa0d946e28b611a762f0c5bb8b711a861a046908d23188213e418d8e0306aa0f7c3de80f7098a099c1c481a51892322c6468ccf1d562e6c19c86d712d6269c32f8ac1006237fc1308a070a223a6c0a6882f07ca19c44eb8af3110621f432c8bbd01fe3a1c4a88c6d1e7a39e424b8e61009a339c097871d1e46033c1b58e6a9d4b0fb44ab4d2d87123a4c13381a5067200c435589ad1a5a20ec6938ea49a1f332c66884971a1e0d52686cd0d10f939de73b89569c672eb45de887d13ae3c42686c12f124a39ea655c417073531065e68d049e7b2b042ad8c0718163cf473d4d3183be0d9469883e518823c1474d868109f20f7c07b8267034a0ce40188a07011131061b28d3107ca077c76d80d5125226244158aeb1e3623546e28b611a762f0c5bb8b7107123a4c13381a5067200c4620808905aa281c3ce85070e261a3c2c2844d0c9e131469383df1a160c6c27c804d029a1a043388f011c0e25ac3fe865f07e2220c13085d3099605cc03a89f30a2237fc36b8f410ad237b45bb8389098a0f7c27c86811d22285c6808c811b922dc46f5836b074609742b2818510a20b9c3178f391d3a33dc70080cf111632ac6bd8bb518de069c747848118021ccc4f883e10f7e2cac0078de306da2a8425c82eb0736199428d85830566056c48182b50262055467c828b017a230465d8e5f133e0e642608cd71be632544534f439a4e11347a14c9d934e125c6738345084e327418d814d10761e74283868f089a13147b383df1de213e264ecc9d1a1a0d52736cd0b0f7a13147368ed69e8337fc36b863b1d1e15a41fe8a65143a0eaa736c4f91e6e39b2747cc6f034e3d1272fc8c115b2397c6fe8df300ed348e64c8d229b3f21342138d9f06aa2fdc7474c4196ee0e2476d80d5125226244158aeb18822ddc1c48e9304ce069419c803103be0d9469883e51c9e37646408edb1e3623546e28dc916c234ec5e18b710ffa197c2ad83f11682098472d80eb06d218bc67b888b176a31bc4f882d901b218b47a08f0112d638cc3178cf718de222c5bb83891d26099c0d283390062345c579865901fe2d845b88d4301120b54503879d0a0e1a3c2c2844d0c9e06146938f671b06067c0b3831b1d3a3ce42b2814d019e38043388cab11061ccc2e989511eba132c6eb833f02e6080c03a89f30a2237fc36b863b08663c547a24e3381120b54503879d0a0e1a3c2c2844d030a349c6c1831b029a19c44eb88830ba6132c0b9807513e614446ff86d70c7638cc77a87109883381c34084f907be1314226868f0a0e1e7416a80889d5b39d40074f138a2237fc36b4f15856a3bd66948b2a9e831a0427c83df098a113434785070f3a0b540444d319eca260440d81df1db60354494898910562bac78d88d506ca37145b08d3b17862ddc6c38c751a62322c6468f050d02348427c831b07be03dc1338b9b0cbe39e41308f4116ee0354494898910562bac4c0881b17360fc4782868109f20f7c07b8267034a0ce40188b7118921b5c6ff8511105e2bcc32c80ff134e25ac66a8ccf18ea361c6f5808905aa281c3ce814d0a0e19c4347844d0c9e1cfc3de804d06d60e8c77a856505ce125c7b38ce71c060d5438e8e61019e1a6c6bd873312b2385c78a4f4181120b543ce85070d1e1614226873f0f7a01347a08bb5111633dc34d862f1e5621447894f418ffa31d46c38dc913e2378c7a4869b1e8134c60ef8edb01aa24a44c4882b15d623541b28dc516c234ec5e18b7707123a4c13381a5067200c46988ead1e0225ac703865f07e2098404482d5140e1e74283868f0b0a113432784c51a4e0f7c685831b09f23404026814d1e6e19c44418c4118ea361c5bb8b711bd60dac1d1825d0aca06141738f391d3a38040678cab1af61ccc7bc86d71bfe14444178af30cb203fc4a88f15165612e459f8e4106120b1c6f982031aca0ed2620cc75188239044fb823c9737164c75c8b9b17e23c3273ccf050d0213e41ef80f704ce06947b289811036269c3ed8cd5199e3b6c78d83651b8a37245b08d3b17862ddc3fe865f04c2396c075862f092e33dc673888b068a2ed44f88de30f0e29dc7a1844d1ece0d54213884d1182022416a879d0e260a2c65d86cf1cf2)) (q (ReplayFast.packedGroup 6 0x3bce6c38ef29eb33aac33889d71d9221f463a83e49f073c1434084f90f7a1cfc226868f0a0e1e7416a80889cb70b54503879d029a141c18d868f1a4e1132633cedb01aa24a44c4882b15d62ddc1c48e9304ce34c440b8b8708da373c0ef88d506ca2d446e28d3b16e2319c7808e0712d60c2c04482d50f3a141c3478585089a13141ef8d0b009a396c6378d31102e2ddc1c48edb01120b543ce85070d1e11342628d0b009a19c46e2836511aa077c4b58f831a62205c5bb83891db6022416a879d0a0e1a3c22684c51a1601347b38f391c020f7c6938e9304ce16140ef867101aa24a44c4882b15d637145a8836511aa299c0588c6712d6220c2e984cb02e601d4703830b1e022e1c2368dcf1a762dc47ac8f4109f23cdc7808e9d06362ddc06a8929131220ac57583891c0e256c185855b12d63c047488e9304ce077c69d8b711ef21b5c67b8deb06d609747aa8f2099ef33dc79584b9167e39044fb823c99ef33dc276862f1eb62cac25c8b3f1c8227dc11e4f5b99022d845e18d43168a3d9436985871bfa1da45708839019e3d6c4604f4187ca27cc2888f409f0721846898ecf1f060f9272dc87d13ae396472781171a260f94517886101fe3d6432c8af3105e14446ff86d70ad2299448782eb000631b474ace4f07ca361c72c8d1310c20c247208cad1d2938ce4ac8cad1d293d666f5836b04ba3d540c24e8d86da2cc464f4f5b97ee2f845d585f517322ae44d281e5179e16542644f2b911632046c386d1133a2cac7b286d3082a161c2cb8dfd15c23cac41c88c1187e11247ad8ed1186e3a32633cb7707121a0427c83df098a113434785070f3a0b540444e159d9e344c4308b7112d6220c2e984cb02e601d44f985111bfe1b5c2b48a6513da160c1b684b90cca2cac1388e1519ae13bc6334e15990211d448881dc9c5f361c40b804d08da373c43e8c8118ea0c241f78b3f06da12e43328b2b1c5e3d9470a86d29a63235469888611db60d945b08d3b17862ddc7ac8bb5177a222c67b862f1c662fc45f986c304c2197c7b6868109f20f7c7b5844d0d1e141c3ce82d5011138ce6898a8f03be2dc47198c491e0a1b5c4b586810f4e13e41a083df0d2603dc03a826702e6069426583390ba600c444186711a1a281c0444e33911633dc31781df1a2639646e28b7707123a4c13381a5067200c471980d5125226244158aeb16c22ddc72d865f0b263ae479c844d0d1e141c3ce8eb49c6725ac7198b7707123a4c1338d131d9e19c462d8d2e9c670f9404482d5140e1e74283868f089a349c18d814d13ae38cc43e4f5991aa34c44308d13151e077c5b88f5918923c1436b896b0d021e9c27c834107be1a4c07b807504ce05cc0d284cb0672174c01888830ce2343450380889eb33d6478d8e8703be235469888611db60354494898910562bac1b28dc516ee0e247918e0712d63d0c18d80891a762d845e1865f04c203ac5bb83891d26099c0d283390062344c72c8d43140e053433889d71d9e3cf471983e49e473b6c34084f907be1314226868f0a0e1e7416a80889eb3077c46a8d3110c23d644b58d13151e2dc462486d70f4e0d04782868109f20f7c07b8267034a0ce4018869300ea05cc26585d3110619c46868a07011134360a68c2306353ac60d48a6e9eb32d8478d8b771db60354494898910562bac1c48f591c0e37243fe89f11bc62b047808e911d623a4c13381a5067200c474381df11aa34c44308d131cb20d946e28bc301120b54503879d0a0e1a3c2268d271ece3ce418d8e9d1a1e38040a688390ce2275c6868ecf10fa23041f2812f18e632ec7918e7b019e37f479a4f5996ee0e2476d868109f20f7c262844d0d1e141c3ce82d501113ac65bb83891d26099c0d2833900623b6c06a8929131220ac5758aa90b923c6c46a8d3110c2344c0ef83651b922d8469d8bc31d62381c3fe865f1eb227c41308de31bda39b45b08f1b16ee3b6c06a8929131220ac5758389155217247588e0718de37243fe89f11bc63a446ec8c811d26099c0d288d51a62218468981df06ca37c43c38a77118239fc1f28ecf0ce2269c7a3863d051612bc3678cbb193a066c56c815b05d604f400785cd0da6069c58a4e6d9cda37141b28edb03be25ac71980889cdb0f947678671134e39b431e804d095e3274123857f184a0c6c0a68a07011130966378dd9190230946138c83190e3a843988a9106da2a8442d87bf1eb61732719cb7707123a4c13381a5067200c416a8a070f3a141c347844d098a349c685831b009a05343388f839b0e31bc6ec8c811a262a3c5b888830ba6132c0b980750d260d043d386d711a6069c4a38b2b0d3638dc4ac4e7f9d222ddc76d83891d26099c0d283651b8a39fc347844d098a0f7c27c8f37118232ec04482d50f3a1c4c7c1828a9d632ddc1c48edb0d0213e41ef84c5089a1a3c283879d05aa02227b2cdd91902251c21285cc9a63077c76d80d5125226244158aeb1e3623541b28dc516c234ec5e18b771a8634c404482d50f3a141c347844d1eca3c1470383891a4e197c74984c5063609841338d0b034a161419c8031140e05347588edb01120b543ce85070d1e11347b28f051a4e0c6c5bb83891d26099c0d283390062281c0a68585098a342c69d8b6117860354494898910562bac703865f04c234c40ef88d506ca37145da8e331116) (ReplayFast.packedGroup 6 0xad2773cd73025e2ecc1374f2f98460c6c314880d1b9a077c7978ee713be0f92755ceab03be14446ff86d716e20bf2708c1df189214447088dff1a053a0608b8e809aaf37ec6ab8d4f15e931166f28963188933b661e8cbb18fe1d3c0f0839916fb303c1044cff905236545324f6d9b9e015275ccad10ced33d66368c7112d633d406a8929131220ac57588e1144a3ae47b681df19fe2ddc5bd8b7d19da3bcc28b85111c1e380c18d85c90e7e1134577868f0a0e1e7441d814d0ce2307c61088830aa22ac42e986fb099605cc03a869313e60d041f28e9b0c6a2b4433b83650e8933fe67a80d5125226244158aeb1d72300467f859305920d144d38d1d09f20f7c7b5844d0d1e141c3ce82d501113ae65fd8eb899ff33d406a8929131220ac5758cd31eda33fc1c48aa91a0a17227a0ca7d10022eaa723c9cb0aae0d1c24682af11d209bc0388b8d170a2dfa748c65b0aad33fe67a80d5125226244158aeb11c228944d38cd106aa33b428b8b1715321f6c67f4cf583be31b479783e518e2308c577831b0c52203467a83650e8933a64708aea9c0f20ac4c44cf3972e09d276fcedf06a933b65fa8bf919d9348634084f907be03dc13381a5067200c435589ad118620ec18d879d1a42141c2e4868f0e7e1132781cf031a1e3822774cee919e53c0631482909a3f145c5e28bc917ea2fe468f8ced0e3a0c2c0678d7b03e53b1e76386929ddf125c41c891f1ddd3a6e1e6884105f93bce2d98d1505f93a5e5ef841902413b266408dd9128d382e5fd8d1f1c160d52678cc811bb205745144e0180ee354448b4ce799a6333c1648ce71c0233c2754c1171d513d66741896a9d7714dc2024eab9a2a16cc28881de9a1b38744ac4cfd978637645d98d6b0a0233f2790c4d31b2e28da70ccdd91ae6386272dcdf719760bc40518ad89f0737dc65d82f114be2b6270cc97b1ad21952633cd8712b2387468d4d319a62205c5c3846d1b9e077c76d88d506ca2d446e28d3b16ee319c5f88bf31c323c1434084f907be3e0c07b804d04ce396c5f98f050d0213e41ef8bf116ee0c2c7b5844d0d1e141c3ce82d50111396e72d81a5067200c44b58c491e420d04349807502e6132c2e988830ce202245038d0c9e4337ac5b886d70f4e2a3c6118d1306362184790825d1e65396e72d8f050d0213e41ef80f704ce069419c80310fa23aac04482d5140e1e740a6850706363aec3474eab97e633541aa8bf119a620e470082c9068a109c4b58b7118921b5c7828eab191a322c5e186711eb2275c764888310fa0f942e9808909960b540b9879d00ea141c349868f068211343d3873f151e17246898e031d2e218438e884d1de63a6c25c82710efd396e7b5844d0d1e141c3ce82d5011138666338d31102e2e1c2368dcf03be3b6c06a8929131220ac57588d506ca37145bb8b7107123a4c13381a5067200c470c804d01120b5472d879d0ce2141c347844d098a0f7c27c8681134e3c04703896b06161f4444185d3099605cc03a8ce91db62ddc1c482d50f3a141c347844d098a0f7c27c86811e023a447238e9304ce16140d283390062396c3388d31102e01345c3846d1b9e077c46a836516a2371469d8bc31bd63d0412e88611a26396476789d707ca21f47178d8718ea346425c8b3f1c6533a66748e4f0972160c63683e51d9e27cc689851110c237fc53285690dad33a65f98b77071213141ef8e4706aa13e4340863d095e109c674896b1d22349c0ef8ed107ca361c74a84b9167e100c1848959195a327c1e28b091182033c5ef87951a0d3a5627c86811d222f0c3688d191d29393e5f88bf316ee0e2426283df1c8e0d5427c86810c7a12bc21383450592380441c8e910da209c472788f106b623045ef8d071bfa1dfc2968c1f1842312a727cb77071213141ef8e470ce231b41f28e4f1c2a3a764eb887c9e833ccc0c24e4789f23cdc7234ed19c9e2fc45e18b710ce2275c767888310fa344c2e98c8110c2132c0b9807513e614446ff86d70ad229942c184b91656398436988391d3638046cfc2c90e39341e5f98bc316ee39946be8d069d372ffc6fe876915c2033c4608d7717be117a68ccc8117fe2cac0bd86d31cc237f43b48ae119ae230468c8bdf0e3a3a6a70ccb770712342c262844d0d1e141c3ce82d50111391e64c823c9d3739946bb80ce9d2b21f44eb8e591d2a307c6108d130006312c43082eb0ad2243c5324e6199021b4c0b6894698cf34c40588817170e299c2368dcf03be3b6c06a8929131220ac57588d506ca2d446e28b7716e2319c6248c8d1922333c66a8eab1e0a1b5c4b58497134e1a0467384f9068a0f7c07b8267034a0ce40188f83009a3984782868109f20f7c07b8267034a0ce40188ccf092e339c7558d3b16ee37ac04482d5140e1e7474d850707ca1a3c6c3844d0e7e3d9c79c85c91c06391c2c98d21112e1c746f3830b06362cec0a68d811af6275c21880cf10fa286c5848c8118ea3862730c08905aa281c3ce8e9b0a0e1c4c1f2868f089a1cfc7b38f390b920d542c989811d2e3484730895b13ca367c18d814d0ce2275c7ac888310fa174c64084cb02e601d434983410f4e2a3c68988611de612e459582c50da637f457088c11da237d4034828b047a032c160860e9da323047688bdd1a09319e76d8b7707123a4c13381a5067200c46338e5b0111))) (q (q (ReplayFast.packedGroup 6 0x80c69086ef0f8d3a064b58e8104053bce4b58d211de53b4e1f28ed308aa163268bc3e51a2e03fc32c4ec383be3b0c36b4f139e26077a758ceb103bd41c60ef8341079941be0ef85110b653b2e17e88610d6e14ba689c2fd10c221046894ec19d820d52696c43107123b2c696506d8862013476587bc9d473a8c2184eb79d6e10c2685c389009a342c2624f01871213e46964ee19dc20e227accf5906e20e2277cc1851a023be2673cce70e260a2a717c31b011238bc503814c9d070c6c43e8f011d05319618d8c650299396601e86d69e333c6424b4d9f9b3e033a749ce930c9e159278fc0891e3e39627bec9a71efa08f2675c9a7118233ac31e4e519ca2269a835c9e504793cde79b823c9d9f013427c87bc9e0f3b3c7834bcf90322abc5e74bab9032199c5d5506990320dfa833c81908c5419640c8118a0c7206423850619032016a82fc81911dd417632d8743179d356632d840d1ab1416e32d8276a0b3196c56f50578cb61b7a82ac65b01a1414e32d808aa0a3196c1c9504f8cb602e2826c65b0511412e32d897099af05c447a8cd698d705c428c8c6aa09305c439d504782e22cf2822c1710d5d410e29b87270295327e29b8207193d2d2e29b8a531695410629b8940a07f14dc025503d8a6e0e7281dc537095140e61f68403193d40de1f686f9169540d61f6893ca06703f40be8baa96ff03f44868b7e98b703f41b78c5aa06303f4559502f81fa1d32816c0fd04d140ae07e888497fb29ac4b28bfca05329ac4e98baaa04f29ac14d502594d61d1a811ca6b06ed312e2f085c7189540862f0846b1695407e2f08aaca03b1784459501b8bc2282280cc5e115b9405e20b866519ad405620b852302953e1620b839b1f09404e20b885b1895404620b888d1695403e20b821aa01b105c0e1500b882e0432804c4170f31401e20b854ca00b1c841578b7ea0071c841e750018e42270a7ffc7210e493ff639085a69ff71c844364ff98cd20fec5fe4ff78cd2007c6ac4e658cd20a1c7324ff58cd2270462d4ff38cd21d927f8c669148d3fbe43084a50a5d39564308a8f1a253ae655887451d7239527f6c8b913a2335a7f5c8b9002e327a6d0c8b9149a36827f4c8b90c3a31aa7f3c8b905e6312a7f2c8b903ad3f8e45c875a9cdb0b3c7364fe1968239b27efc8f71cc93f760c08e649fb71f447324fd9821e2ff27ebc1fb17f93f562ef8bfc9fa713245e74fd1870235627e7c28317553f3622e8baa9f97156c5d54fc982d2316a7e3c54318b53f1646f8c5a9f87192462d4fc18cbe316a7dfc9eb16fd3ef60d08b7e9f7716045bf4cab89fa32aa7dcc17b19ad3ede1c18cd69f6b157c66b4fb381a6052a7d8c99d18d53ebe56d8f849f5b076c6254fab9446312a7d4c09316953e9e49a8a989f4b08745124f339252035268bcaf31a2d383e6fb8e0e9c0737c47014e5b98e6396a74bcdf71d2d3d266f88f489bcf379c7994fa39bd603c27d0cdeb096d3e7e6fb8ad89f3b37dc3ec4f9b9bee1d9a7cccdf708813e5e6fe82589f2b37c40394f939be20ec27c8cdcf0f593e3e6e485d09f1b37245164f8b9b921b627c4cdc9129d2d9e5b3856c9f0f350442e4e739ab603727bbcde315ed3dce6f586849f0b2e044814f819baa26ba64bcdd50c5538b66fd858e9eff379c2b04f519bf621ba737cde702fd390e6f383849e1f37c43bf4f1d9be2244a776cdcd08f533866e680ac9b1737c42c54eff9be22bc27b7cde90bf532f66e6871096972d2c2784c899bf62bd2688cdd503193dee6fd86e09ee337ec0824cef9bd61b22786cdf116193c566e683509ebb37c41144e6b9be2182273ccdf108392e6e6f381f2988337ec1da4d239bf61e12792cde10955397e6fb81209eeb37dc2fa4ebf9bfa11127a7cdfd00c53c466fe87e0984f37c43d04c259be200d264ecdf711253d1e5e889489cff37244f84e6d980222fa79acde10d7539ee6f08a129e7b37844244f439b120232791cdf700b93a1e6e285b89a5f37240f04cab98022bfa70acd731c293a3e5c085691b5a12040d3863b1d1e240c65583e09d37320474d4ee79bb23b9a678cc7b19e1316e5e182609a3f379c68f4cf39ba633ca7a2cdad1e8939866ec8e609c83374c7204d259bb2349276ccde71db13c866fd8f209d6b373467f4d85987e3612732cd751cc938066fd8e009cc737dc7314e31990238c27adcdad1d1d3ce67b38f389e5732046d68e9a9eab37dc1cc4cf7830a27bc4c44e159bb201c415f86549a0f37544634cad98fe1d3c61e8d1a9d2b37542934d059d5220343148d049c7b361c6e982971c793b465958d2787da20f2727c98f17663862719c56513121fc44154d199bc204d272ac6fb1caa2d145774eb190ce23b422a8eb09c5f00c419c8ce7834a34061338e939d2603dc1ef8d01068a339c27c8e2f0d013a0e741896a9a5b0f7c2624ea992d63aa47084f598eea02bc30185a50e52396672c84651eb134860c38ecf9d9e34847818d2c9c5f3c0c1c44ecf9e0a348272cc43518460c6a774c7af1dd2145a682cc2306353d9e5f98bfb1ecd3dae5a28aee9a3b37ec1834e9b9bb21b4a701c88f13ea00d2778c8af0d363432680c4f91a023bc44d34d0d9ba6361c6e48d0d129d383e63f8dc9003226d436c832f00b93bce37783e69e072fec5fc8bf51e05340e6ea89dc9a2b345417e4dff9b9a) (ReplayFast.packedGroup 6 0x3934753906ea1e343c486e4ecb9cae437a758ceb116262ddc76551d198d23e628e7cbe52159471e1b48fc09cb715547c94cf1987a31ec0d387191f1a08247138c0f19e2396c8e351cd9b1a341a8e5c8fd16dd472667b8f32a34b368c8d251c783363c228e2c59f083230428e1c59f0892397a8e0c4750afe3c228dfcd4d1a963f2a8decc8b191a3e4a79ec8c50fd63cf2725ce4b1ea945ae6398ea71ab635ac6af8d671b3e399c8b58ee4a37737ac76c51b9995a2df47aa51b79ad2421a8daca5f13ce3c228d9ca5f13ce452a74cc5930442249474c51b18b262efc8468e1504423a628d7c221124a30428d6cf291c813c665f38f189cb33b041e085fd1cb146ae5dc8d671c2946a66bb917ea34f3b040cd80a322a5469615c8ec8a3473b04384868722a5468675d8f88a33f32e48cecdbb2165466e7c283e0a333415c2a351978e723f6a8cac73917ce2c048ca5191a3223b028cacd771fb5461e6bb9186a32731c438c852d1f1a3c747118554a3230cc41529152a3134624760518f808e370c852518d9b163bac4e4518b939232e46dd8eeaa2e72d948b9518993ce297c8a951878f2a3f6a70dce1b1d35460e8c18ec0a30b13bc7db518388ea15fc8a951819b563a6a8bfc0eb17be3f6a8bdd17d0d2e45ea8bec59f0832452a8bdcf0d184e1bcc39c914aa2f3028c0cd83a122a945de5d98d69211945d669d8fc0a2e734f44288fc0a2e314f47244f5d978e2f147ae516f9a6a45428b6d0831bfa397a768ced1192d45ae1119138a2d33e6c7259138a2cf24948b2c2212295458e2cf8419130e311a8b0c7eb1cbd457e2588d7f1fb545768468bb91e9a3b928adccd3199e45667609153a2a638328abcec316e243f28aacf4b1b3e454e5f88e08a2a32d9454e8fc0a29f2ecc4c7908aa29b17f41e0914b9c1238128a4cbe11ee9451e0bc8e91228623a4846514594b643fa8a1c5930bfa0f0474c5141a166175c7b8513f979a44f679b8ea2a2772ed40a78e7e99373e9464d8f7ca2730b1c6ef4d0f99263a8a7b3cf671a1e1a02781cf030d0144de5dd8bbf224e3b9289acdb31bbd44ce38c8f88a263161c841512f93ee377a896cc991e6d44ae5bb8b791d863452894c4212111449e7838f4ca24b312480b51239ee239dc7aa5121a0de395452a8d14a23f31cc3678f22a23b31cc3678f9ea2370a5c4ef8fef21b9446678f8e070e7e3b842268d0519423c2a88bcec31a293a268378d149a0334041028e88a2271d7c0d889df1b6231b488783ad222544567968aef222a39347535115a0de3b6c68a51139c8236341f791119dee341a887cc6d0d3636c44ef9079221b3ca46ff510ba0e2344a880d1011c8144267988e50a20f0974882ccf71e3d440e3798e78a20340441f750ff9c4242ec04c8f40a1fb41c472950fb97c23f2a877d07121dd43e663690f79b66397287acf1320de2dc468a50ef9a2643bc72a50f398e236cc71e50f1968e2bba877cb711d853d666748f591c0e3ccc68250ed934a42b2875cd81215943a620c8fda9e13164c78450e79c0a2fdc70450e59c9a3a9a78ccac10b2640c47028d9f005a35dc7ef4fa79ca2433e8678bfb17f22fd47d38f31199a334478c50e3a0e22ddc6894cfb99f6021c2f78e6ea1c32f2c5e28be10aed437e5bb906f1a2943666118f2c9cb339647064eb997f22fd4623cd9f1e9639666658e08a1b73ac45bd8b7916ee436c72c8b7b16ee311c129863b1d723c1c86c8e529cb30b8c72c8e5321b9436e7588b7916ee436c7588b1316f62ddc623815d1d963ae286ecc211d71436e72c8d129d633bcc75850d99d9a41c286bc50f0ad23e246958dfea1ab36ac83c50d3a0f2385c76450d1a0e2394a867cbf917ea164c74c4c6798ee374c6334f799ba636ac7bc4e399b92374c71c50cd9ae6376421086549c4b372465d8e249e8f351440c80111e8d432e5cc88190dba2ae2864cd450cb62cb47a350c79a8e196c3f1876a9dd72ffc0b88a7f1dd543166a380fd137a1daa861cb9901fa079455c50c19a8e29ac322876aa17f2e645358a31157142f66a3872100ca1daa85dcb990e42133455c50b99a8a19a43e08f46a16f351c33484470ed542d65cc866910d22ae2859cbff1172146c77550b1999222e442780e8a15f35141008f46a15b35140f68f46a157351c12d876aa1532e641818ab89f0f2da45138f86a14f2ffc1a48eeaa14b2ffc0628eeaa1472ffc38f8eea99ff094c6e688130ad233fa7c1c8f118e63e0a850ccc51bf21a627abccc51ead32166ee8c850379427e6fa85449c7f2efc6ec8e3ea13b37bc64680de96af2d5c6e386aca137377431350999bb625b2771cbcb1dc53b565e58ed4a12f2f146f68936a12b2f146f681d0a127377411f509197d637e42da4b6b9b962dac18c508f9ae637643f9508d9ae63764038508b9ae6376422850899ae6376413750879ae6376432a50859ba204ca841cdd919021732840cdd9190228a283fcdd704d541f66fa8412a0f737bc64686b2a0f3361c6e989589ce3374c73850779b0e374c51c4e5d9ba6361c72e4b6f9ba6361c1844ddf9ba6361c2ec4e3b98fe372471d4c87990e377c64888589bcb37945b78abe9b0b35041f6828f1b09320e6a088b910163612699cb6f1a6536e66ed8c831b7141d65d782b1104d3d0e5e885370cde3d0a839cbd107da0a347a14d2192d6)) (q (ReplayFast.packedGroup 6 0x49a48ad8eaf1b7e3d8c8358cd3199e1fd42eb853f252231ec63b91fb1e223bfc6e786bf24d54a462eb8f05223236fc5778f6320d64a446548a051a3a4a4c29f81a31666334c6679282a5273b347a68e2f0ce14a4629f85d70f9e068c5998dbf15de334c6678e5d1ee24a0c942528f96fa30a2946ce111be6148471786711e9a3b9463b8e5c9bbf326c6478dbf1916390c6c18d411db2376c93f8bdd15de3c1488c8f6320d633549348f3119d22b0413e8e111d4e3aa46828cd3199e42b46a891651c5e3acc3388e9d1e9a31ec766891d140a377c79387cd1ea214544588e931cce2bf4945cb291e294a267638f4d1c5e19c2943cc49250e312404a811f1a2a3b0c7638f4d1c5e19c2943d0ef1d8e3d34717867098533e346148d1aa3f734746548f709dff323464583791dfd3b367088ecd1dc94a0e409928323f63c42942d2851c5e19c2942ce111e9a3b347725239893631fc3a78cbb24723d4293dcecd24f54a0e1718d83102632f2940cce91c2235e48e78df306a649cc772527f9e0a337488c526f9d5231243388e9d24de3d34763921aa4fb31ec17188131f1549ee7088ee51e9a38bc33852798b4636d47b85277831e45da766cc49153638bc76652759d5238bc74e526f99d22b046698ccf24dd49ce63882970d3639c2938c8130d7e48b2937cbb31cdd49b66488c8b187a2332935cc9b19aa3c1488c92691e623aa4935926d1c5e3a72936cce91582334c6678d6722c949ae7798ce9158238446698ccf18923b94769912721de35a48b25269979a3372777ce131892455a674cce9193633546698ccf1e123bbc79850ed97ba35e487652679a5e31a4791526597620d4c90f52639b5e1da474d526199723e7a92fc7cd1ee144c66379130a4bb3c0477d86809d3f31d46d58e9f21054376789906f1c26496486990dc9d972dc48ed4f599d9e326479b4e07a3ea3cb48724e51979a308c8369118993733a464d91191ca23d8a674cce91c0e3ccc7ac90d9a1b23b2a92ccb4715dd419e8338408a4b7328492d8a9b15dd496e72a8c650ce2496c6508c650ce2496292dcec31e9a3b1a884cbcd221149665b88f4d1d8e41c468952579c9a319474e5255848a19c47a6506da0da3b3c6ffcc931e6d47fe5d990df1d4e36946d98e671d7210848ff4e5b9c46396a684c06f1a1136666cc8dfe9ac33584740518b9dd237f474c91e31b16462c757515f97ce457a929cfcb24a308d467951e38b2647e46cf8ccb23c5493e61e853906f23e328b2cbbf1c2a459484651699b4a45a2894cd5f22512e565e0917d1cfe2e54612524d91363c22925cd6b1c2a42340168c10a49338ac6c54e9f9d3e1a0a866cd5f21993ebe6948faea48f393468b523da47a3952768d1a51b463b428f2c22d23c9491667c8dfea3e7066c7574f45834e3d146d691f29b3b23c47aa4d9384a6364c6ce90d6a1a7069c0ae90d2a487025454e8fc8a483094c8ea523f9af242ba91ece5720dd3b865f28fcaa3c32ecc8f05119a2323b84796873f089a32847854e6fa2aa35ac8468e151cdd48ee5848a051fd548e66578f22a46f44ec73f8ec31e3634528b0cbb722c148d64c791e4a233381c7998f2d1d9644627facb771fea3f0c2a991af2119434e63882970d3636ac8694e398d360a5c4578c71187a1d3c71c8e3b245e1f1473882d31d1948ce911908ca46338dc00c922ca45f38dc00c88af1a5d48b64578f8aa45731ec45791a12349391657088f1237a39147955229878217f4608522793ea39fa912cc6d20f1488e0b7837521762eaa910cf2d23dd3396129856918e201bc2408db123aa1a6c71e8c5d07de3b147c28ce50d05311609c85251cfd3dfe6d38f7ea1cf2fcc8734e6f805a452a7bfc75f1bfd402e5998e1f0f8a402c7bf8c451cdd3d865da8f0912b61e1c8be8f751cc62f7c5ee84491ec1487e6b0921ea3672fe45fa91b2a43f2834679521da06202ca90dc299064e445a75bc4f308da445a7beccbb1f4b13047914eef97e62fdc7778fa5179a3df47288eb6a433223c40b91169d9b19c476690eea42f31bc6d68e671cd246948ebcb2b1a52349c7768d8d1a0d433621091d7219948566c68ce0a427094c89552118d3641e2907c63b225548368048ef72022325c6598c84a40331c4900520b987a0de490487c51f193ade6498eb69e7b02f479e5209848618cc7c2519b91a6466c7b24ee19d963b8472b8e10a40f0a5c4578c3d18e238f47788e370032266469783791f2141f6432874f0f0641f47d4520582823d02901cee91df5480614b8dab1de147fe0939088a3fb32a474a4ec985c63b247c451fb987a0de435f8d1a9d933aec6d6800f1d9147e6702802d1b3d46868d0800ea0fb32c483e51ed9e5a47b472a51f79d8a1a0a8facb711e5a4792683c75f1a0d47ce77a8dfea163351c85850e5a1ca476a8f8ce5723b547be70991eda1ca41ba8f5cc6d23d3277c720c69b1c81479e4ef8e40a3cb395c78951e383723cea8f0cd5f2199341e1dd8d069e97277c7bc51ad93be31b42b4869b235a3ad278ecf1d06b63c3a78bcee906161ebc78b8e491bce35ec7a58ccd1dbd477e5f48bef1fa147760dc8e08a30b32ec7aa51938e3230f463883791f1a388c2aa9193230a362a8edd06f1a29476684391d78fa642228eac81318e236c47784d2b84a6204c67f8d2b1f11474e79690f11c26) (q (ReplayFast.packedGroup 6 0x384472d8ee51d9a326c66a8f05223249a48ad92071c4a3aba766cf0b15de37ac674830b1e0a1a046248a9b21de0dac0b38ecf1e7e3be272dc8af09360a5c8798e7d1c6e0d8400c8fa49d0b326c782911919aa49a48ad92070e9e3aba93ec8af1f4b31fc6978c691f4938964578dc51c49481e64d8f2315de3354782911924d23cc4674895b0d0238446698ccf240e49f47728bbb1d0a2f7472d91551d9a3b3c8be8f750d2e48e47104e859e0a337488c4e5b96a243b2766d27d1e462bbc946836b1d9949f664d91191e0a1a0493e8ecf052e31dc6fb8cd524d23cc46748ac11d52334c6678c8d191630f41bc88af1cb61a6c697801904123aec71b90490cae38f486a8e851f26356c6e79165250949f664d8f231d8e4a346f58cd51e0a44649348f31189249f48bd8dcf243630f49009274a4fb326c6678cd319aa3c1488c92691e6245f414b8c77240e3884457869b24fa38bc788926f003238dc86a527d915e0a5c63b90f31c6e00647885287976e33a44ad8f051eea2f7466e4f119c4233a44ad8d051e1630f46978de30f06398c3f58ce6a40f326c7918ec7251a37ac66a8f05223249a47988ce912b628ec3408d051c22334c6678c3d24d645549038c9b19a6333c66a8f05223249a4798926b1cb64552903cecf22fa31c445792071dca0a5c6d990f31de23c2c71b8dcf003245ec6978e211bc61e0c5db8f0d19ce1fac4448e972295481e2908cdca2f71a5c6678cd322fa33a451d8c49184e45ec54e9116a4d7269466e4e5b98e20de461e928d18920dac50d8e5b1b9e07349358db3240d3c8e7a68e2f0ce14a463ca9290a4ff14f477c4f3f880234fc29e8d811c91396e6468c8b1cb630a2946cf05223233749468f3f18fe49fc88c8f631e0a34146488c8b20d6130461e874f197618dc4228c0f15de3e7c79180ab1e214a3679f874f19363cfc93f8cd51e0a44649348f311ec633a46828cd3199e33748358be5251a37cc24d928722a94a3688c8f051ec641ac79f84c1251a3c1488c8f6320d63cfc63f8aef24fa2bbc79f8c7f19a631246598cb5186a30c4617901915de3cfc63f8cd3199e312462f8c691a5e1f1400c82091dee3b148038d291c6e303c824868324e63e6c93d8eb505c63e5c83f8db524294066791836120363b7473e90191c46407c7388d2f1f1649ec62e82e30d0641fc6d39214a4fb49f462f8c69115e2be4940836100f63ecc7cd9267115e31fc6698c49102634bc3e28ec5200e4044341875f159a41fc1d090a0a4cf49ec14b926724e549f65778f3f18fe334c6248f2306c239f480c8e23203e22bc9398af924f6204c93e8d2f204231743af907f0d054a1e6bc90ad165e4582788cd01251d499e70e8d2ea50322bc5778e7d1c4649cc697881324f5485690a8f80a51b326c782911919ba334c6678cd524d23cc479f8c7f1ec641ac94691551af22f9493f8ce91a0a384471786711e9a2bbc68090ad098222bc9408df306a639f471b8ee506c2006414b9266a51b3234645849b120e3e5432b82711cea3a947cd8caf1e41458677c8f0aa50b38bc74e4f919b622dba8b8cd3f002a35ec4c291709e7f3c1488c8cdd193630f479f8cd51e0a4464934915b1d5e49fc7988ce912b61a046828e1119a6333c5ee8f911bc60de43c18ecf22fa3c2c7178ef919ce19c46c08f4d15de340485685211dca36cc94291611c413e466828f0b19363354782911924d2456c7578bdd24fe33a477c8f91193630f479f8cd51e0a4464934915b1d5e38442908e2f0ce23d347728c771b664a3414b8e37003222bc6974f919f2243aa942c29718ee333c669917d19d228ec8af853d1c0a382477888891b9e30927c8c20515dd48e65ee8bb712b605e42908c9d059a0d2c6798b4d237d459e6698ccf22cd3cfe64d8cd3199e3354782911924d23cc48aa915b1d5e49fc66e8aef19d2341468090eca03b1a942248c9ca52338143528e08a4ff326c66a8f05223249a4798915b19d2256c3408cd3199e32446478c8b24fe2bbc9489155203a4a4461e927f1922323c645874f19764a3c6ed8ed91e7e233280eceaf17ba43b44d28ddb08023b6471089a1176e40ec7508de306f23dd44c38ecea51f326c6698ccf19aa3c1488c92691e6245546bc8ce9251e37cc8e788af1b8a3892947cc9b19761d3c63f8cd3199e3354782911924d23cc48aa8f6320d64a3c65d874f18fe35e461e8f0522323d8c8358ce91c22324464583610c7239f471a8637239e38bc1a986711e9a3b9448e82971ce14a3e2608f22a523326c61e8f0522323d8c8358cd524d23cc46478c8b189237ec6df9291093631fc3a78cbb251e32ec3a78c7f093630f462489a10a3a050c75d8e75203a411c6148f5524720be44838db51f214a3e7218d951b06448c8bc8907251e39d47d2528f827a1f347c8928f24714a4657792911b6636d4942529199363354782911924d2456c7578dbf1ec649fc8358681191a322c9488e1f1e22323c6df8c8b1c86360c6a08f0522323d8c93f906b19d209f43408e111d4e3414624928715de1da49428c49240d4a1e7679287251243bc6ef8df30a4238bc75986711e9a3b9463b8e5d1e4e1f347a8851511623a4c7338afd1ac64a2a788d1fb0f9a411c79389c9251a3c446478dbf1916390c6c18c49250e4a246ef90ee9e233b3c1bc8f94a523326c66a8f052232) (ReplayFast.packedGroup 6 0x3eb693e8fac9fcf49f47f34c49a4fa3c02798cf311935439e93e8588a3e7326c77491f31e11469e8d3819b0146439a623cbf317ee311a782cb6916da3f4293ecc2324fa1a6c64d8e2f0ce23d347638f0518923bbc577927d19aa44649348f31199e4a348788ea91bb63a7475b8cd319d22b045de8e6f1b6634c468a8ec311aa43bc5ad915b0ffa1a046468c8b246e3e9473f8b9318da422c8f38dfd22ce45347938eaf1d9e195c4788f94a46f326c71786711e9a3b1c7828c491dde2bbc93e8cd5223249a47988ccf251a43c47548ddb1d3a3adc6698ce915822ef47378db31a62345476188d521de1a046468c8b1c4231b491b914f23ce378c6fe914d1e4e3b3c32b8f949f4b326c93e8cd51e0a44649348f31199e312471786711e9a3b1c9468eef21e23aa46ed8e9d1d6e334c6748ac1177a39bc6d9915b0d02378c0d789f51d5e3b3c63c8fa5251e32ec48389b51ea93e561b58f949bb7326c6ed8de324fa36ac63a8e2f0ce23d347638eef251a43c466a8f05223249a48ad8681189234146e79117243243bc76789df1c8a3abc935800f1e4e1a6c83c4d059936376c6f1927d1b5631d4640928d1c5e19c47a68ec71dde43c45778b5b1b0e3354782911924d23cc48ad8ce90ffa1a046828c49246e38844f0846f03221a6c6e288d51a6241e478590ef1a2a1f3c7938e7d1d86387c9488fe9001e0d848b88c9b24fa36ac63a8e2f0ce23d347638eef15de4a348788ddb1bc648dc34d8dc520f21f3c70f8e2108de3354782911924d23cc48ad8681191e322c1d989151d5e3b3c8bd91bb172945c66738c4517823abc4788ecf064245c46748a3b19a6333c6478c8b1c863b648aa8deb1d0a3c328b8cef922e245e47d14ddba51a38bc3388f4d1d8e3bbc8788aef1892376c46a90ee9bb7326c93e8e2f0ce23d347638eef13be31d494690f119aa3c1488c926922b61a046ed8c9b24fa36ac63a8e2f0ce23d347638eef251a43c466a8f05223249a48ad86811a0a32446468dcb1d5e06bc3c380bd1e1638847678ce70d360b048f383ef1e4e38a40078d1911323d926edcddb1b9e48647678e451d5e2f04935800f1c4e3c9c4e48f91237a37cc6fe92869bb7326c93e8c75190238bc3388f4d1d8e3bbc577928d21e2361c66a8f05223249a48ad8f63246e388434d91e70f9e0fbc7938e7d1c52003c1b092911bb61d845698fe91e9238bc3388f4d1d8e3bbc577928d21e248dc710927d1b5631d45ad8ce912b61ff46828c91191a31245e08be11cfe3c2c6988dc71a2a3b0c6228ce71a3237d40da916c9e933abc7be906a9bb7326c71786711e9a3b1c777927d18ea2bbc94690f1246e1a6c8f38e7d06c23c9c32b87cf1c3e3354782911924d23cc48ad86811a0a323c6468c8b1bb637ac76c8f491d9e2e547578cbb1eaa45e44c291609bb7326c71786711e9a3b1c93e8c750d36479c73e83611e4e003c3e78e351c422bbc66a8f05223249a4798915b19d21a046698ccf1bb63c1488c8f63192641aa6edcea31fd6376c7be8eaf22f643b4767926d22a949ae64d928d1c5e19c47a68ec71dde43c45e0927d18ea3354782911924d23cc46698ccf24c646048aa8dfd24d64a1a6e5d27d1b5631d49468e2f0ce23d347638eef21e2446478286811a0a3e949478cbb136a3d545708ecf14ee372c785529199364a3471786711e9a3b1c77790f124fa3354782911924d23cc48ad8ce912b6334c6678df324763e948aa8eaf25222f048a44b95993638bc3388f4d1d8e3bbc577928d21e248dc710927d1b562d6c66a8f05223249a47988ce914761ff46828cd3199e31247858d311df2345429e8b951d8549b650b92629c87323c6458d831b7e059c721525f9e4e497a6e5d11f19cd3e8e84181b51f314a466698ccf2521367665d8d9ca51f3c1488c927d1f4a31e471b8e5c9c231f3c5b7528799d2256c7ba928717c2388290ccc492431445e62485f30dfa445a93ed27d1c223b947a68e2f0ce1461e5ef9186a2e32bbc69f8b5b19d20c2c62491711e46388468a9237111e3b0a6edcc911916376c2008ea0a4fb2bbc946836521e23bbc7638f4d1c5e19c266ec2b92105481e6bc8353080242b290fcbb1243d3a166698ccf13fe2c048a55237976a2d6c67487fd189248da791c817238d4a3664d8cd51e0a44649348f311c22334c667928d1bd63c8c5778e8522aa481c7728cdd1ade33a41f88cd3199e35e41a98e2d188230347048e05180a2d4485652079e0a44647b19207192641aa903cc9b19aa3c1488c926922b6481c7578c7f1f4a0a5c93e8f910f9e38d43408ea319764a3a7d2cf6305a641aa93ecc9b1e463b1c5778f05189243bc69b8cd3199e335488c92691e623a148aa8d71052e456c9038eaf18fe4a346f58f6319d209f493e8c69115e49cc34d906b07de3c9c73e8e3707b20d8400c8f891f4a373c4358f151f46372c24a9010a4fb326c6698ccf19aa3c1488c92691e623a148aa8f231d8e31248778d71052e456c9038eaf18fe4a346f58f6319d20fc4340927d1e0a44647b18c9320d549f67518d7920d6247473883ef1e4e39f471b83d906c20064260927d1f3221ac6fe8fa31a4612546fc9014a51f326c7428cd51e0a4464934915b240e3abc3a7928f1bb649b2742cf052232337464d8e851e0a44647b1906b19aa49a48ad92071d5e3c8c763928d1a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8e5d18ce4a51f37cc0bc8ee91a0a39dc7488d45134a3f3c7578bad197646d47aa4ba382f23ba48678c9b089a328478551779aa23f7a5b6cdb51b663954772906e99cb308c0bc8ee91a0a433c4e58c111c422f9c7488f6b215248dc73b8f3b240635cc60f8c211e5a47bc91e924715de31b46a18b631f9e1a6c5de8f2f21e21f3c6728fe6a46f44640bc8ee91a0a433c4e58c1124f242dc91b8d7d1f4a3a8a91bc1791dd2341486789cb18223a4491b8d3516da34d46b481791dd2341474888e902ea272c6b991e122ee42f46038ff717463f225b6ce210d862d947e4523782f23dac8678e9111d2417c91b8e4f16d948de88c81791dd23a444748d691a0a39dc8d88eaf219e272c6088f3b24f23dac0ba8d731c4248dc767928f210e423c5ce91e316d240145a48d3715dd2d260ba8b6911e205e47748cbb20be3fdc85585cb1692417c3548deb1e2a34dc5774b49a2ce3bea85bc1791ed6433c82f897b14aa2db692c8fbc96d32da45b68ff6a51f35cc0ba8d69251e42dc0bc8f6b1dd23414811902f1fa635147fb8b6916922d0c5774b498d3e2d22947c1791ed6433c82f89cb16da42ac1169004a16f350c69b8ff6a46f2f9c0bc8ee91a0a39dc81791430e723f7a8b3c49b19d1480e9018aee9c330a946dd8db506d647ea7d2cee919263bea6dec36b1b79480e0bc8ee91a0a480c88c8c231f4a05e477490cf0b2646bc73b8f3b193649e42268ca11c323b3c8b38eaf246e46d485b91f906d63bec553861709363c843e68f0b1cea48849478ce918c63e6a85bc1791dd239dc7d291af0b2638148678b47168a359c5dc8b971d2223a482f81751ae64224894898f216e3ef469d8ff71812391a901d11918462d1c5a28d6717722e5c0bc8ee91d2223a4867905f139635cc71090a916c63f3c5d78be717ca2f849018c111d523abc6668e15089a49e47988dcf19423a8c6e091172232308c6b38bb91d2223a470a8dcf02f225ec285832721123b3c8f188f109de462c1b58f0b23d9445e7de829908da3b3c6e291b509de42947118cad1e1648848784d05a2322f34687d2791a1e3bea947c86b190d3e5669d8ff6a2cf05e47d291af0b263ba473b8e05205e3a648b38fd29c332d1c5a28d67177205e4867905f228e0c9c14c8fbca46f05e477490cf1f4a39dc8d785931c0a2d1c5a28bb920be3a4491b9167180e386461181791dd2433c64d844d19423a444748e4f1e1647b270ccfbd1a762d8470c8fc8a2cf2f8c5a38b451ace2e5c0bc90cf1c8d48de8178fd29c33308c0bc8ee9219e326c2268ca10efa386491e8f0b1e5939de8f38f30a35f332c6668f3b1e613e966b38bb91d2223a40bc8bf11c2a04bc7548e19089a3e9488c81790b263a444748eef17ee3ba45f891e71e62367c4e590cf1ace3b9c8d78eaf1c0a3bec24d922924f23b3c6dd8ea9089a37f46da836b1ee239dc91b51e799323bea7d2cc23194248f47858f2c9c332d1c5a28e9111d205e4867905f1c3229547de5237984631cc65c8ca11eaa21ac7859221190d322e04a9150991b2fd48ca8ee91935456e5e28bcb0aed3b0e93e8ceb97ea2fe48a54bed86ca2bba884cbc7178a39aa66accd5193234b48848bcd1dbe3ae464d4d3d90a234f47244d2da23232646498ea31a5a382c93c4c87a1e20d945774c619e9a3b1c8ab90f106ca2bba723cbb31bb2391a905c5390a1e482a678c74f02ba33c286bc2531026435a768cc6f05723b427a2cc6f0c763d12778c29718e23bc2676cdc91bee33b26c9c81318c2364a5f7cb5d1e4543365d990cca4872d9469a9242a39736c463b91caa18b2fbc86250c796da431a85bcbef216d43065f790c0a1572fbc85550bd96da42f2858cc43216130ee61d8c869bcb2f245f68de49a672fb45e48d32a0d73354675906a9df7335477d906a9a2b33ac34052799df61a028b5cf4d22d53fd65df8ff4a32714e48c9518f8aaa463a780c81f1e0145a663691689a1b31dc686513398e244ca764cc6f1d9146e63a791b89b7b36f493c4f7d98e63df2622cb5f1889341e6d38d069a57143c69551c3976e470a791cd3d1e45471e69e91c6a353261c8d4517f883245fa897cc6d225d43a65ef90e89c7b31dc71e5129976644a28d3d1a70f5d460663a9180a34b31bc8d2519f903e467a86dcdd921b5435663a90d4a25b44b46244ce991362a9c30b8f9d1cee3c82669c33106d626dc29686571e393ade40b8fc0a39b47346705157a2ae384a6ffcc491bfe34b289ed119192a326489e4ddb98921a048968e0d1df5480e88c8593240638143408f31192a3a8a754c593219e3ce2946cccf23b63d347724ccf96e23d347728f12a4d343b4102910699ab3d8c88ccc2322313bbe6b581b91dcd44e66368da52271463e4bb918f1b153b4e1788feca26730f48994ec9834e30f438c8ec89e0735ac8444ee19a8a3b8277acef51dd945660d78f74a4bb2d645aa8fcaa37331fc65d91b8a2a73b0444d881f22a5481e5f292069e0336ec65c91229c8f3a4447481751ae6391c9029088a4fb49f45e68f01225a456492e4c9ba4fa49728c5d18b1935464e93e91929a1749f439f8d0b1e063b3a696d27d1a593abe7578c9aa19f433c64d4c4ba4fa312a7d5d27d1f55404e93e90129de73bcc7694cd7a4fa335a7dad27d1f693ee693e8fb89f6f49f47db5017a4fa405a7f6d27d1fd9) (ReplayFast.packedGroup 6 0x48a47678dfd18023c246dd8bb320e2385492f8c231c9605e47748d051cee3b9c74c8eaf219e164c64d844d1942319433887cd1e4e45ac8ed525f9ee20dac6894e4ba23205e42c98ee91a0a39dc91b8e9111d23bbc6cf8ee71d323abc6008f09197249e44e590cf24523b3c6fe8dbb025e2ecc9018e4b184644645b981790b263ba46828e77246e3a444748eef1b3e3b9c74c8eaf1d5249e44e590cf24523b3c6fe8c011e1236ec64d844d194231943388f4d1d8e41c49018dcf14aa11b45b6925f23963fbc89090f11dca31dc435911b2461392e70a91b71ab6392c6988aee9c97308c0bc8ea91dd2433c64d844d194231943388f4d1d8e497c72589b72395392e76390711fde3954878906f18fe21ac7728e4b1cb948c69188e5c9dcf446461181790b263ba46828e77246e3a444748eef1b3e04bc5d98c011e1233348678c9b089a328463286711e9a480c93c80971dce44a48458d5b1ad234346119119176648dc0978e9111d2422c7738d691ab605e47748d051cee300478485931dde367c6dd90cf193611346508c650ce23d349019279012e40bc5b88b81064e2e3c2798ecf054a31a42248e6d1bf22e8c6f98c9d17ba3f4a634ceaf1d52334c1b58f7123b61f34793916a9a1b339414c846d1d9e0a946868df31d523abc2248c9d17ba3a8c5848ee5199e41bc8908e1306d6464c8784d0d984644640bc8ee91a0a39dc91b8c011e1249e467282991d9e0a942368b731b9e36ec8678c9b089a328463286711e9a3b1c838920324be472c7f7912121e23a9c7728c771cce446c72e850f03621f3c7938e371a1a1f3400c8c691ee248b438b90b2a3970dac7b880071dba15a46e28eb4a4bf333c8ab90ef21e20dac92f91ca97473b1c8388f7b0f9a3c9c5d18e53251a472c8784ba39d8e41c46895237984644640bc8ee91a0a433c64d844d194231943388f4d240649e473b8e9111d2272c6b98f3b182248dc5d18bb316d2451c6039129222e05e47748d05219e272c60891471816301c5d18bb31cee3a4447481751ae6462c611911917463a4447481791dd2341486789cb1822451c6039129240648dc64d844d194231943388f4d16d239dc79d8ec720e249e45b88b81131e453c71f84f31d9e344c611833118ca19c41b58fdd1df62814946518b99ca2e1c5c4908b2362353490251179d5e226c7549117223205e47548ee924f22e1c075918b1d9d445e672914f064e13cc6698ecf06d63f767ee90f123b63d347538ee51cce472c09d8f270f9a3c827eecf4d1d8e43f28a3cba3176605e47748d05219e272c6088e771d2223a482f914719ca263c5a48fdd184644648a38ce502f23ba468290cf193611346508c650ce23d34901923716d22db473b8f3b24f2226c7549117064e13cc7678cd306d633d41788efb0c2e3c843e68f271cea44bc7cd8ee510d62ea288bcc2302f23ba4867914719ca48dc64d844d194231943388f4d1d8e41c488b8c23223205e47749279139634148678ce51d2223a45d1914f24523b3c5d9898f210e2da473b8f3b246e326c2268ca118ca19c47a68ba506d63bec6118ea911363ba48678c9b089a328463286711a0a39dc2c98617154e3c843e68f271cea391c6318f9b10d645ac8378e131b7a2bba88bcd13184644640bc8ee924f2272c68290cf1d2223a45d1914f24523b3c5d9898f210e2da47548e771e76226c64d844d19423194338806d0b260dac67a82f11df6185c79087cd1e4e39d48b58f9b20de378c4358e13227643c27eeceaf1d322f7c7ee4ba9a0de45de70990f099a73b1c8388d129b7b2d6c8784ba59d8e41c46895147a2322da45d18bb3246e05e47748d05219e272c6088e771e76480c93c8e9120be35cc8a38c23223205e47749203246e34148678c9b089a328463286711e9a2da45b68e771e763b1c8389279053211b47678331174a36f474c8eaf1df6185c24d8aa719a6446461181791dd2341473b8f3b16d249e414c8ecf066211b49019237219e326c2268ca118ca19c47a68b6d1d8e41c41b089b51cfa3a94790836b1fde44848788ee518fe3972669ce4718c63e6c4358cd321e1451e8a381791dd2341473b8e9111d240bc74c8bdf22ee46c28a3ceaf1d52462c7679143228e35446a78fdd17523f22754cee909363bea8c5cc2302f23ba48678c9b089a328463286711e9a462c6119119066205e477490cf193611346508c650ce23d345b69279175e318c65b8ea31a8a0bc477d86171d52445c748806d02ea378c43590f116ba3d0445d8e7ea22f3e6c1b089b51cfa3a948978f211dca0dac88b518b9df60cc45b68617154e391c1b089b51cfa3a94790836b1caa41bc7728c791cb9445e8378e549d532db4763907119a7384c7f7915720de334c7728f27225d391e6398f989b7b308c88c8e9111d205e47748d05219e272c6088ba317662d2473b8f3b16d20cc464d844d1942319433892790b2640bc8448fdf175e2f8c5ef8ea31d5e33d417885a31f320d844da8e7d1d4a45ac6de9120969335446019088974b05e47748d051706433c5d189cb182240bc6b9877d075e108485e8ba51afa3f4a5d2d02f174a05d25b4cba3176605e47748d05219e272c6088e771d2223a42c9902f02ea35cc8f18d9f225235ac6bb924b217a42245c68ce517062e1c5d2cff7174a3f7a672c179219e3dac4e592592009)) (q (ReplayFast.packedGroup 6 0x406e7ba8bdd1f49493640f924ca3e737dc7748d051cee028c8f94eeb902e3a227a2c5691e8944e669d829922a1325664c906a9bff3b5c6ff4d0f9a1e446276bd11917ea343a7d2d1191dd23e9493c8ea297f7308c5fd8bcd1e9a37fc76b505f9a262a6c5774ee795362bba817cee9219e326a5b2d06f1c26395446a90f09daf3b5c3384b75839a14e45ac8ea717fe449c763912b16ea328479c844c9e631ebc6828f3096eb308c92b4b598a7243d289fd13f2231382e8ab90f097eb1ebc5fa8bf91c163334668914aa0531ebc79b8c491c1633346688ec29a9b3abc68a8e0b189130065fb8c0124c33ba47848e76993f308c4788cbb199a279c27790a31cea327c7aa8ca724c12fc68458c1b1c4235cc5f88ac106ea3ba47b590631d5e2f8472f897f2446350c5774bf1a232306c306850b1bae2fdc5f88c0117f238846b991ab1c2a35446a68d4f1ad235ac8148b5916ea45445b2902f22e63f047578ded112a296c7e58d1521863124767844d1dce19c47a6905f18463d345fb8bf11802325465f8e0d1dbe36ec89c9191214a3bac584901b0286345c7728e4d1cce41bc7968e551e660dac6838cf71b1a33ea82fcea3215e41ac6f98c991c1a44e476f4b5997f238845ac8e2116c62bba5accb5917c23f2c92e90bf1f762d1c5774b59a2322fe47108d1520d6324c7518ee115de2d6485f8b471f7540a66a68bf91c423ba47b58eaf17c240bc92c8b7f1f7a3eec33d90cb1cbe25fc8145203968e2d145fc832705323eea8d8cee523b53b9e6118bf91a2a31242268ca118c940be7108be11a9e2d9481790bb0dfe3b9c7e1502f9c422d945f08d4f1a9a40a48198fc50cf63b9e10c8e5ea15342a47e752379ae605e40ba8e911dd223a46828e771ed648dc7738e21215240bc8d88c23223240bc0bc8ee91a0a39dc91b8c011e1233048678c9b089a328463286711e9a480c93c8e9111d2272c82f90231bfa48a48f18c131d9e36ec277913911e242cc8db86391aad408e88c905f205e05e47748d051cee48dc6008f091dce3304867920324f2408c2748e9111d2164c0ba89cb1ae6492c88c905f205e3b9c710923702f23ba493c8e9111d2408c8c98ecf2486356c6a790b7184605e47748d051cee3004784881f1b7633046668bad19ca11bc33c919f214e18e42eb90731f323dec657903899cb2eb45cf81791dd2341473b8c011e12207c6dd8e9111563d5478086391bd642cc6f691031f92339285bd08b0a1633945b290b6a487308c88c81791dd249e48c98ecf1a0a39dc91b8c011e12207c6dd905f205e3b9c6608e21219e326c2268ca118ca19c47a692031d2222ac474908d211e2eb42858c1d19ca490c54e8b6d1cf230946f58de32245492e6cf8d6b2496423c5ce8b9f175a2ef4285860d19ca42f47ca8e2124862a747e48d3b1b8a073a7cacecf09de279c4788f550c7242cc5778d5d1f2946c67578bbf1d322f848d8908b1a9a142c7a08b6519c942de54e8fc4a327308c0bc8ee91a0a39dc91b8c011e12207c82f902f1982433c64d844d194231943388f4d24063a4447484ef227223c48cf8d690c7242346abcbad1ea9417e6119119205e3b9c71081791dd2341473b923718023c2466690cf193611346508c650ce23d34901927920be273474888e90b26408c4e58df31d52478c6cf8d6b2496423c5cf8bbd0a16305c6728c891aae38046bc8fc51bd63a8c54e83c51d9e3b9466789e720de464c8bb502fa23205e47748d051cee48dc6008f091dce3304710927920be273474888e90b2640bc0ba89cb1ae6373c85b8f571d9e13bc7258df3231a3a440bc8f6b1dce42a47108ee91a0a39dc04b902f02ea35cc5df8e9917c23dd44bf925ea31b3abc4f38ea911e2478c6cf8d6b231a305c5499089217a3f4c5d08b9d1af242bc7fb8401165e2e0c7c34e4ba23205e477492791eae3b3c7488f6b1dce42a47108d051cee48dc6008f09205e05d46b98e4b16ca334c4f38eaf177e2f847a08d451fa5334e88c8ee71c42392c5b281791dd2341473b923718023c2493c8f571d9e13bc6608cd3184644647258b831dce38845b28b7302f2164c7748d051cee480c8678c9b089a328463286711e9a48dc6008f09216e49e47ab8ecf2272367c6b591e309de373c7488f6b2152417c4e681751ae635746e08ea31a8a2f947fb8f4121562efc5498eaf1912348c478928f1bd64922669d0b3214618e4669911902f23ba46828e77246e30047848ee719823a447b590a91c4249e40ba8d7311e211bc7578f43177e2f847278ea299a7334c74881791ed63b9c8548e211dd2341481781751ae62efc5f0925e99a73abc6398f54a31b32247008d5d1bd6463292fcfd31c9f35147a04e4b984605e477490cf193611346508ce517023c2c7034f57864e0a64672513996da36ec66082a509de46743e7891b0bae3dec7b8836b121239548378ee5225e44e47ab4ee7984644640bc8ee91a0a39dc91b8c011e12433c64d844d194231943388f4d1d8e41c490192791d2223a42c989cb1dde367c6dd8ee71bfa48a474c8ecf1d5e32e47548e4b19ca2e047278b6d24be373c2798cd306d6394c9468f7121e23a9447e886b1c1d497e88c8c2302f23ba490185931a0a39dc91b8e9111d23bbc6cf90cf193611346508c650ce23d347258ce51c9e2db47638ee71d323abc75492791396) (ReplayFast.packedGroup 6 0x31bc6108c1f187a0de47c687c50412389c84081a720253d2e7268e319d4e3a2285ed0bd205e11346508f0aa17b308c70390bd1c423d945d88fcf1dd2341473b90cf1c6233c475792051e9639548378ea72456272c0ba8e91238a3fc47fc8097089232745ee8fa4a457308c7b28ee91f9e341473b902f089a32846788eaf240a30f40ae8e2118ca19c490f8e671b8a48aa7a5cf6515362bba718cfcf217a204c76450bd984640bc2268ca1217a3c2c91050bd990e3d928e0cee91a0a470473b4f6598463f3c7b2902f089a32846d58d171c9a3c2c7964f6598463d940078f271d7642f47e78c6f15de40bc2268ca118ca19c47a68dc524223b948378e891c2634c4878815d22653d9688c8c231dd249e47b28ecf1f9e42f40d38b8118de3414817844d194239dc2c98e31210637f48f991931d5e367c5a48f4b1c422edc5778b471ed6433c3c3901b0dfe34c48024f4b9e16474a7b2cfcf217a069c6378f65001e40fc7938ebb1ebe3d2c2408ee91a0a39dc92791e30d36397483c8c2b233614b47848cc109de15fc8528dc11b863bec6dc8ca72046317474f51e3984640bc577844d194231943388f4d1dca41bc7098e5511aa43c27a5cc231f9e42f47a58d171c9a3cb4817844d19423c2a85ecc23217a3cb4817844d19423c2a85ece4d1d4e3b2c7894ea9a162368285bc81321e13f3e6118fcf216e3a0a880cc6d13be44026c6cda71b1942de817844d19423c2a86bcc3d2481387614b82d31c7638749394fcf9f9e2e0486b90b71d5242f42c98ee91a0a39dc6cf8d6b23c638845d98f3b1f9e2e0485b85931dd2341473b8ea91b3e478c6b58d7315de350c5a38e211ed6433c777816f0aa623a4802905b1a763fdc6bc8fa49e7746bc79d8f4700de42346e79014a17b164c7748d051cee367c6b591e31ae62bbc6a18b471c423dac8678da51b6242f40b7855311d23d1c802905b235e34ec7fb8d791f4942f661185931dd2341473b8d9f1ad6478c5d9902f089a32846328671225242347338ea722413d1e2c98ee91a0a39dc6cf8e051aee2bbc1ba8fa517c62d447a34ff79fee322454990bca02b435c7748d051cee405479383d9121e39f41f7869b090240c44ef85691d6a443c8088f8519f2360c45e8cef0a5a00ec0988f0919824292818cec51dee164c7748d051cee367c6b591e321ae31b434d8e21176635cc2408b8115de350c5a38f6b219e3e9477d8d79206205bc1ba855311d2401482d8b611a7632247fb90bd15263cec60881d917c61a0c5cc8baaa063308c2c98ee91a0a39dc6cf8d6b23c638845d9902f089a3284632867122523bbc8468f3b22423a9c733843320614056636869b1b8a41e2818ca79192d3aa67d28ee91f9e435c7548eaf1c4234146b98bb30d3631b485b924b1b6639741f78e37003239dc74c9031202a46bc2248db71d8a2ebc6c38b8115de2f7464e8b87173231347d8501598463b142408b8115de38847748d05205e113473b85931e1238140378bdf0d0631745cc8b87203632746f187eb1df6185c80a8c2f019634bc7a98f331a112e1e6a18b471ed6433c37f8a57200a2d847a050319dd2341473b90311c421e3c7e790d7216e36cc9258c6d1cba0fbc7628ee91d523abc5d78e371b0e36dc6268fb0a0633c240ec8efa989b308c817844d194230f47858d08975f3ba46828e771d3231b434d8e21176635cc2408b8115de350c5a38f6b219e164c5d78c5f189a1a0c6fa8c9d0dfe295c33d900520622d847a0814121162e1c6608e04989b3ba46828e7700de33047844d09a22a474a754d24b18da36cc72e83ef1d8a1a6c2408ee91a0a39dc7548c5f197234247844ea9a49a492c6368db31cba39f41b08ee91f32130477d50b7984640bc2268ca1216e3a9c7268f0b1e5942de817844d19423c2c7e78df321ae308c796906f1c263c7c85b911915de3ba47448d3b16c231b434d8e2117661204817844d24f234147b590cf24e60a5c61e83ef1cfa38dc9208361003248f48908ea91c7634bc9278f891ad242347578de30f063b3c626816f1fea3d4c07590112002400c3f58c111bba3b5473d50b7a22a43c2926cee91a0a493473b511190d614e49164e7b911239ea86bcc2309023ba486b8df3222242dc817844d19423c2a85bcf2d248e48147578dc5190e38ec3a78efb0412303c7be50d7984640bc2268ca121ae3c2c91050d7984640bc2268ca121ae3c2c79650d79c422ecc91b84811c9a491c7538d671dce487c6798c8720de39547408dc51ba231c461e82530ad2369c1d690d71f114446611902f089a328478592209b1b0eec1d6856918e230f4129881321ae44ca683cc71187a34aa7bfc3ad1efe363468350d7a1ae1f146c691109f9f308c817844d19423c2c7034ff19c422edc7d28d451afa2f8c85c80971fe235d47108419193a39941a588d91f9e2d4c84c524386a63e928c9cee91a0a39dc38486871e11492e7748a051df53ab663782f122623ab47cc4c43987e310c6d04fb39cfa3eca8dbcbdd1af232748db8c889aaf30ec75051b7a0b6025a609c2851b71408e820903b049a1f543668c3a969326947d252058a423e926aac36515dd2e161698efa9d53446477492791a0a39dc6fe914323c63a647678eaf18e632ec4788ea91ea92e1e7108bb31ae62e1c5c28e651aaa48145a4514f864e453a67dd0b90ff1))) (q (q (ReplayFast.packedGroup 6 0x47363af91cd075a381a6b6cd6d21aa3cb45778d431a7239347538bcd1f4a3da47898e891786477c8e98e4d1d4e3aac4098c7b1d36003c5958f271a4e34a48798f7f1ac2491a8e9cd3123a535b67968d6d1c9a3a9c5b891daa34b1d7c15c91d7234943565e98f3117ee2fcc3848687229544363af89df0362443486a4d6d9e5a3934753906f1caa2bbc6a18bcd1f4a3c4c7448bc323be35b492390d31e5a39347538b6515dd3da67968e4d1d4e2dc48ed4d39979a3e946ad8daf23be35cc8644d21979a41ac68a8c931d45370665f87c5166608246078f83202e279c6e050379e6e31227b3c63b1eb62cac6938d291b8a3dfa603d11915822ecc6b48a551f82301c8464c379b5204ec7bd4c39987230dc7f45251983e30847d54d1f994211346ff8ca1089a3a445e68deb074624241548ef91e62347c6248f3719363b0466a8d8109fe37a4817830b1c5e19c47a68ec720e249448768d4d23123d9c650844d1d222f346f583a312120aa477c8f311a3e312479b8c9b205e335492890ed1a9a462471786711e9a360427f8de906162ffc81b8ec3154e348469c8aef1ed22d147828de523323b527b3ce0d1ece38247fd8e91179a38348c4867119aa360481783f11ae234e46068f171be60d4c6f68cb91e9a130472383610c7239d473e90b30cae365c8978ee515de41bc46a8e1322ee43c44358f929ff72bbc69f8f171ed237947fd87b319e236041858d3d1a2533c66788df306a637b465c86711be240bc5608e21212a31cc2608eef1c8e0d8431c8e7d1ebe42cc6cb912f1a2e333c726922b1d3941a68dc90f09e0b3604650844d205e35146ba8d3918923cdc66a8d711fa23c146fb8be3193637c4185887104fa2d0c5a2820511aa43ac78b8f691be637b41738de503ce28d42ea90c120d2206424c5069a0d22dfc2e590931eee3c546e78b8f17163cd467387f71f3638ac7c94d219d8e41c47488f311a3e31247b38c9b24a22bbc69f8f1705ce344a81bce911e62347c64d84b1165e3c5c69f8aee99e33a447988d1f18923cdc6788c731d862ffc5e68c9b23123b047048cd51b0237a46f8902f07e20c2c6068d5b1a9e35946b88d6f24a23c5c7b48de51ff61ecc84a903709823b1c7798d2105a623c48b45037a0e243bc5778fef1b8a34c424a8af90902090c878903700324442928c20515dd3a4664c91ab9bfe479e8148efa99e337fc6788c992052479a678cdff179a40bc4ad8f311a9a347c5ee8c9b1d823b7c70490ed134a40745978e209a3f347c69f8aee9b83370427790b2a2ef41bc5ac9176a3c3446456091e0a44b308460f8eb523b615a46198ee51fce1f3c912503b9f9e3ba48378e1315de2d8c68291af199a40bc2268ca11cee43d48ed8d3b153a40ec8788cf11e163cb48648e4d05323f148128e392356345a81dd1db15de40bc2268ca11e163b6a5c3cee91709406e6d591311c2e44ba85eccb921793c760508d22a36f21ac9384fa18c2e3bea882c7e52209318e7858d171e5a39327cecebd1ee53c666138b8f1cd5336e7b88cdb1ea13fe67748d051cee3f3c86791af1e323fe27cdcf9b18c63e72784cee91a0a39dc19882a51e11370e817844d19423c2c8f64f8d8d7e382a7d7c5690a1e3ebc67f4ba99dca2ea2776c7c500323bdc904cd291efd40d66d9912ea4b736bc898503f878a31e47aa51c1987a3bc285ece7d06c242f280ecbb7203942f61698c7909823e62606ce2d181a31027b2cf2721a942e66bc8401217144666cd8fce9d5718ec7554f599eb24462703cc231c0d41b68369118a4af308c92b523b984648ea71ccc231c7148866119220a3eb308c8fa51d39846474a8f6cc2323d93b3e767911898cb308c6324e8d98463a327f5cc231fd53a8e75191189c5f308c717511598464452796cc231e5943266118e829e832d8c5a88f411aa643227e7d11918463ba468292791cee40bc2c98e211f9e31bc7b28bb1217a3b3c8e0903f24b612040d388d3210223c41ad87bf16560f847138eaf1a4e40d490489c9240a3bb47c691af19824104224919d1b2e37046e18d9f1df63a8c7d08d6f0d4a46dc57c8f1d1bf22a4c3998c53192e3a047198f331e593e366118eed1eca3ba47c68d05205e11346508c650ce23d3476390711cee164c702901b170e35b481d4b87a2323ba481f9279217a3b3c92d88f11d5e2f7c6ba8f65240a2e047108bb115de025c5c38e9124a1406e88c8ee9207e49e485e8ecf24b623c475785931a0a39dc7028bdf1e1214b47b292051f9e31bc46991c1034e42047af8de31c422ec480d8e8b0f2a37d46cf8cab0c2e3bea81dcfef190d410666090b29ddb44647e78c6f1dd249e485e8ecf24b6234c8e081a721022cac69487bf207e0d6c6828e771b5a3a3c2b4852d13223c247768cc119f242ca92dd11918463f3c7749279217a3b3c8e08f6518de308460f902f089a496c50b8f2b1fce1efa81fd11918463f3c7749279217a3b3c8e08f6518de308460f902f089a40fc7b28aef1536410281fd25b142e3cac7f387bea083308c8208f8d1eca40bc2268ca118ca19c47a68ec720e23fbc6435041a2323f3c6378ee924f242f476788d32382069c840800f208240fc81d8f5f0f7e341473b8e8f0a5a05547848c3b09de3304750918f216632946dc522b834e234c8404f8da2323ba493c90bd1d9e3f3c0e688af2382) (ReplayFast.packedGroup 6 0x3c2c7964f67936e46b288acd611ed239448378e13199a33446759115199a33448be8d611ed239448378e1324c2256c5f086971eea2f048788d0721e944567108f6121e231c488a8d0723d14456748844d1942491c7858f2c9ac33a442268ca106d63c2c7ac8f2d1ac2491c88a8e5120de384c8788c77248135866668cd122fa39447968f6924c205e466292091c42487c6b08e8121920eec3af8eab1da1490686b91e89ed339448378e131ed2490488a90f099ff39448378e1315de33fc8ed8d3121e14456748844d19423c2c88a52419d2211346508c711e1630f47969247248247a2728ce91089a32847538e4d1e163cb2904cbbb17c23334668926112b61a5c7b48f74a12f30e461f901297130d4c89e4f7f9aca3dfc5c48bdd22792e267b78bb7199a334493083f112b644f46a289a51af243b464e8f751c5a40741a58e091c0a35d48c38fcb17122d4c84b4f7f999a3344930913d134a35e48e7840115dd3da6290913ca2cb459464a4d61976233346689261158205e46b39089018e33ca89fcccd19a24984744829915de2d848e34f81999233143af8f809edf334466686a50f2a3e9a663ccc5198e0e343198f6e9c2f2f8c8564bfb9af244f2886cf2d1c9a3a9c6ad8d6b1aca35bc8648e81248e3aac88651df99a233348ef4bcd8f7e46027c6c9b71f19311e0038edd136e15a475a4d6d999a33448fcd15523ba47e27c7c5690a1e3ad44878ebb06f230f47c74f3188da47828efc9ff16023e9a915c00f24563eaa7d3ce091c09376e88c8ac11d823b7c7778e089cef332c6688e0c9fb332ec3a78f549a0b34145608d731c422f845df8e15211a3f2c11090c31fb133ae6758e769d873b0c73b4f639a0a3d8c6ed84d522b53d8e39f8f630b263e9c79c51af9a0a46ba8a9cd0522a547e68fc8e76a3ff39dc6ad91fea2cb459473b4e6f9cde39da8d9d1b31ced3d8673b8d051ec148a668292289cb3341472c5155a2aa39da8dad1b51ced3a6674c8e76a32334148c85163a2c639da8d1cd052345460e6829182a287450c73b514da29a39da8bed17d1ced462668291889c1b34147064e059c0a39da7e9cd051fa54176682905c979f34145e74bfd9a0a2ff27ebcd051fad3b066828ec0a18f34148634fd59a0a3f52690cd051fb1367e6cf8e769dbf341476f51c9a39243228b7c09522dd428e6dd8cc109de428a66ac68718de420a66ecda319b9419e6b58bbd2119440e379910312023c3284bc95501b24264833909699b7496c6d78b2b1d4a336a85bd0d1216e442a75cce771d72335479b8c489e3b22bc67651cd95de41bc70991cd1ca9474e6828dda9cef34143d78e7697a73d647f65261a4c234166828bd323a63c7469091a718fa477c7988d6d188e2f346ff844d194231943388bfb1c2e44fc6b090f11ed2356c6b78d711aca345c772928d1efe399c8378e9b1caa2cac40992089ed32bbc5e68dff089a32847b491db1d4e39347858f2ca413349c9044d619e3a348470b913f15de2f4c7988d6d188e2fec7638e131ac243f270bcaef1a0a2f4c8e98f1d1a42469c63e91df1e6235b46238bfb1d8e385c5e68dff089a32847288aef23a62f4c7988d6d188e2fec763907121a63d9c82f8bd31a0a474c78e8d21234e2d7c40991b8a0bf35bc7b4905e9ca33c2c7034e17a1e2384c87e906f1ed2356c6b78d711dca3dfc72e8e1723013d9e57791d317a63cc46b68c47179a37fc2268ca118ca19c45fd8d171dca4a3483791db1ed235c46b28e551ece399a78ecdc51e3a39445fb91d323ae31ec5f48c1f18422bbc6898f2b001e1efc5958ebb1fce34a493885691d6a26447474d139a262fac5e98f311ada311c5fd8d7115363da48d84d1397d62f4c7988d6d188e2fec76390711caa344c6b0cd6120dd2fde8e98bd31e622fdc5f984752295475e8ef8bcd1bfe113465090f123de3c2c7964be9a3be474c5fd8ec7039a234c7054beba3be474c7658ea71c9a3cb45e68dff089a3284785514b8afe452a78ecbd31e6235b45fd91631e3a2fac5f48d6d17a63cc48b18beb17f6475c7828ee51026474c76490f497d339548378ee523be2fec76390711fde43c48e990d321dd3c168e991df1e0a39345f48f2c9e0b3a9c765cecb21b9475e8ef8bcd1bfe113465090f123de3c2c7964be9979a37fc2268ca11e152fae5e98f311ada311c5e68fa507e22fac5f48d6f019a32226b0cf691ade3b927bfd1df23a62fec763907116be3fbc878815d21dd3c765e98f311ada311c5e68fa507e22fac5f48d711e392d7e8ef91d317f63b1c31d82e31c15489e5af92269ed3350c5e68f691f49477e5fd8ec720e22f347d28aef1a862d3c46a91df15de474c5e68dff089a32846d68d3123b63a9c7268f0b1e59477e6898bc31a62356c8ef51d3979a37fc2268ca123a63c2c8644f299e5248928e9caef1ae62f4c7988d6d188e35ac5e68fa51a862d3c8ef513f85a60f1489f51e9a3d23c9c9284f69978634ec8ef50d5a11a2e348444d6d9ada2d3c5775125a2723a728e6c8d521e133766378cdc9adb2f346ff844d19423c2c6b64d398c2e0cc47904d6d9e5a35b48648aef1a862f347d28d7323be35a491e8bd31abe3a043af8d67248e06c44ef8d391c9a3a9c63691e90f9e0fbc7938ef7121e47341b5906d1c0e476c1d68b610532325c7e0813b139e09ec6f690412249)) (q (ReplayFast.packedGroup 6 0x39347858f2c9ef32bbc7bc8e91089a328463286711e9a333466892611caa41bc7729207227932667bc8e91089a328464c8e91089a32846b88f0b244135c66668cd11f4e45546b88dc51ca23a442268ca124c22b048788c3d18ee44946b68f0b1e3e3cb44578bfb1c6e00647c48e3b1b9e45925fdcc771ae23334668926115823a4471e92731b4a37cc7408bfb0476028410f908f1eb238cc6eb920b23c94496748844d19423c2c8644c99a47a3c2c7964bfb999a334493083f117f638b27d3ce511d2211346508fa715de3264748844d194236cc8928f0b1e59449661e8e511c9a3a9c7788e8922ee44947ac4c999a6a3cb4748844d19423c2a7d3d0f11e16488269acf79247a2a6c9234e319c623de46668cd124c22b0479690c9247a29546b48bb315de34d470a8b61180e3e9a892cf791d2211346508c65199a3344930916f15de449491e4e319e5a39347184e5195de3a442268ca11ca23c2c7964e519ef2235491e4f799b8a3de4728906f1c262bbc748844d199a33449308c991df633846a08d8321ea476c7a290f11ac239448378e131e8a43c45778ce123b62d846c18ccd19a23c4c8aa8e91089a49841b58f1f1eb23c8c67b4d619ac2001c6238edd1eb2331c5f78c231c9a3a9c5c08bf5225a11346508c8b17622ecc5da8d1721ba3c2c7414c8b984647bc7268ea715de476c69d8bf5225a11346508ee91c42322c8a8923d0532205c87888131d923c2c7414bef97de45348e44f459ca2338487a8d83199a334478991551d2211346508f1f1e1633dc7a2913f1eb20dac7b34f459ca243d476490c8a29b2d846668cd124c22b0489c8299229a38847e0908b01d604bc7d34ce1999a334478991551ca23a442268ca119c2059c1b58f1f1e163d6467b90f5227e3d148644ce1999a334478991551b6a39446b080071dba33842b490f49ac333346688f1322aa36d46b08c95198a330c7a880ab1a393de6748844d19423c2c7964f139e263944748844d1942333466892611582476c7bc8eab0d1a441c7ac8e2119fa3c2c8644f799d2211346508f791e163cb27bccf791ca2476c748844d19424354728906f1c2633245c492471b62358464a8c7913be37cc5b78e370032443465690f0a1ab3c2c8644f799ca243d46648b891ef23a442268ca11e153de6796924713be3de2789ccc917123a442268ca11e26491c7858f2c9e273a442268ca11e163c4a883cdcf1ca22bbc6668cd124c243d48ed89b71a7645447ac4f139ca2277c6b08c9518f236c46648df316de3c9c4878cc721923c4c5b891da998f3aac6634cc99ca2358464a8e91089a332466191071bd643546c38db118f2277c7c08c811d56331c0d183ab1b42389c6c18f2b1e3e33dc57089851eb13e06748844d19423e047858f2c9f0343544ef8d61192a31e46d88dd31d2211346508e4107de3bdc7c091a521aa277c6b08c9518f23904793890f1b62374c8838deb1aca37ec748844d194231943388f4d199a33449308ac11ada3c4c1168b71211e373c91251a59e16432286ad1071bd635946fd8e91089a32846668cd124c22b047858f2d248e43547288e91089a32848838deb1e163cb49238aef199a334493081791b5a3aac8d28e81243e3884903913ca1ab43246b68bb921aa3c4a6b2cd5b1ad635946b790449e2739448378e131e263a24683910d21e1441e7288e91089a32846328671199a334493083f1198a441c7ac91df17f631047168d5b1aca35bc7688e91089a328478589df1e5a43247408f8103623d9416b4ed1a48e345c74e8e671d561d7c1dd8ed0a08b41147288e91089a32847858f2d21923a049238eab0ebe277c75a4cc79d6a15a487a50459d22113465083ab208a3e047858f2c9f033a0492381b11f01441e883913ca21b37ec6668cd124c22b046b6846d20cd31066fd8ccd19a249841f88d6b1ada38b2883cd79220e37ec7288e91089a32846668cd124c20fc478f8f0b1e5a31047288e91089a32847858d79220e2b348868d9521ea331c4108edd19fd31067198c4115de35e46668cd124c21ccc7048e0517c62d448564c419c0231046b68d5b1aca43247408eab234944366fd8d61192a39446668cd124c20fc48868e2d1bfa35b48648dad18fa3aac77a8f2aa20f2bbc748844d194233346689261220e1a341d18f1f1e1635ec7198f6f0e6644f470482051c2e38127b7cf2d1bf6358464a8ccd19a249841f88e01188237f46b68d5b1aca35bc88690c91d02491c2828c7d1e5606c40078f2720f135865778ccd19a24984748844d1ac245547b79269199a33446b091551ed2394457792611f1e38847b08ccd19a249844ad901d17ba44f27b0ce091c0a46a48ed52699eb249a489e4f6f9ca23dbc87a4f8f999a3344930913d080243b27b7cccd19a235848aa8f6f1ed239448378e1324c2256c6758f8f1eb2341c8788f6122b238827c7ce5120de384c4db8f8f1ca2476c2b48ccd19a235848aa8f6f1ed22bbc748844d19423194338926112b62b045e0836522b238848d68f7f1a2e491c90b8e9d08da39ba7c7d0f110263e3a8accbc117c245626b0ce5120de384c6b0911520be2d7c728906f1c26417c88a8d611ed233346688ceb22fa48247108f611a0e43c25afcf59190e3d9e4db88131f1d417e72890f4a22b358488a8f591d221134650905f1ca23d9c87a505fa48e) (ReplayFast.packedGroup 6 0x35cc7328ee924863abc7e786971692367c87f924b1b662f8492c8f6b219e40b45bf92270de631146e38b911726426c6888c150b2635d470291af198235cc7328ee924863abc7e786971692367c87f924b1b6640bc2268ca120c60cec8a091931e81305672f8c15220604ac19d900120c23b8c2bb8ded0a7a34cc75e8f33232631d48ce8e109e6743fc6e9902f089a32846328e9d247a11346508c6521923a7479992471d023d4c719869b13562a148804c198cf602cc72f80691836305460c909b1a063094786853d1ee634cc75e8b6b2282464c7a04fbf91563efc8a091931e164322911d0332152488c33d80b30baa1a843ef82d1217234848258e5f17e23a1c0348c15183234c484d8c251e1a3f34881853d1ee607f46ac865b05ba39ca6acd0c71ab1440e3798e6516923f3c8818f9d1c053d0678590c8a177350c7328ee924863abc7e7869717c244647b58f750dfe295c04b90bb1e82343a87fcfcf1dd2490c7578be124f244647b590ff172e2eec902909d15de43fc2c98efb18062a6c8c0902f089a328463286711e9a3b1c83885931aaa429c5ba8f8d1e1d429e6e285931692367c7848cc109de46743fa85af0f7e36ec8538ea51a52332c8c0902f089a328463286711e9a3b1c8388d1d247a3fbc74e8c8718f6498a601ce0518063ba49218eaf177635d48198fcf17c248145a890af1a1d3bee2c98b491b3e3c2487f902f089a328463286711e9a3b1c92c8f6b219e3bec6a98bc31aea381466084ef233a1fd484f8b7f1702355454d91ed1f1a0dac6c583791c1547b6817844d19423c2c8f6509f9dd2490c757920517763f3c5f0867b1eea2c948578fa49df73f3c77492431d5e43fc9028bbb17c240cc54d867b1eea32745928997097a3f3c2c98b491b3e3c2477492431d5e43fc9028be122323e9477d909f215e30046ae8cc109de429c7528e191b85427676786971cca3dd437f8a57012e42ec5778f411a1d3e760848d331f393c3e7f78c869a3b36d41b58d1d1b163ad47878a730f26314c84e51819dd2490c757920517762e5c7e78be122323dac6b98e991ace2bbc5b19033244612f433d90891eea327482dc9971836427a87fd02f089a328468b8e4d1e163cb285ccfcf1dd2490c7578be10e723f7c6be8fa4a47f164c5a48d9f1e12428a5a4cee924863abc817844d19422d245dd923f169240bc2268ca11d963a9c7268f0b1e5948fe68b8e4d1e163cb25a4cee924863abc5a48fcf17c248fc52b8fa521722bba91fd23f21fe352c6a9905b23023ba49218eaf16923f3c5f08f75193a2c9460a8fa519f6322291fd1811dd2490c7578b491f9e2f8433d8f75164a48fc7d250ffa0662bba82dc593235e381482d90ff1aea40cc57750ffa0b6164c8d78e051aee460477492431d5e2d247e78be10cf63f7c10c8f74a0673f3c5b18d431dd2490c7578be122323dac8619032a0b7416c817844d19423b2c7538e4d1e163cb2765cee924863abc5df8bc1205e11346508ecb1e16432282dc593235e381482d902f089a328468b8e4d1e163cb282dcd771aea460477492431d5e2d247e78be122323dac5cb8bbb1ade416c77492431d5e2eec5cb8d751f9e2f8488c8f6b139643fc0ba505b99e62bbc5b18b4f2152416c6ac8c890646431a8c0cee924863abc2c986a50f2a4602732cee924863abc2c9859f083246068d78e04a1ef492c60f8c2121ee3c9c0078fab2302313c8414c29a0de45dc7098c2921e145066dd86f3220630946f58ded228143fe87f8e64a48740bc2268ca124863c2c7965243a4863ba48a18cd106c2491c5c38f7d1df5490e2c99243249a367c8f98dfd1dd249e48da8ecf205e1134650874f1dd640bc2268ca11e163cb2775d1ef1c9a43c47538eeb15de350c78590c91ae635ac5de91452119490e9219143205e11346508b8718c5450e774927922863b3c8dac8f1236a33441b08cbb1dd231cc7cf84c11df5450e6688361197640bc2268ca1228631cc7858f2d246e39343a78ea71f3e40ec1789260a46f4884643524398e633441b08cbb1dd23e642608efaa28747cc817844d1942450c6398593249a367c6b79243205e11346509119246e2ee46798aef1ba22a6c7858f2d2442321c726923d115e3a9c7e1903b0f8a498476282f119be29728a1cf0b219145162a9914522863fe28a2c55302de44647e78f6b22893346817844d194233446668fc518e639f4817844d19423c2c7968f2f0d36491a666d23d1e163cb27e2ccd115de388c817844d19420d947858f2d244248f47e190f098b7308460f8f5f1e5618ec6254fc38e9e204c7e14cd19cfa2bbc817844d1942371454d8c731e163cb4923869b170e39c27e1cc3d18fe22bc69751439f9e2d8c92c8f6b219e450c7e18a5b0bee334469d8c5b1f8a02cc8128ccc99a3334480286f30a16309490e908a9f87450c6b98fcf16c6350c88c8f6b2446422c846850b1a9e3f3454e8fc31f8e42ec5d54cd182de04ac666cc25183a422a7e6cfcf16c6350c88c92591ed6433c8028fbd21963f32718cdaf0d0e3a6a728cec31bfd34d6384913099333c9c00787cf1b76335415c8ea89d232bbc748844d1942326469a8f0b1e59326664c8e511d963a442268ca11d4e39347858f2c99333a442268c991c4238c46508f0a99332bbc64c8ccd19a23e9c8aa8e91089a32847bc8a9b1a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ca64ef8db11e524842920cec721a2490281bce911c421a5c5f08ccb15de2d8c7048ec11936456c2008dfea2133a449258bbf177643bc7108697199637f48848e2115de2fe481b8bbf177643bc34391271e323ba4763907115de38845b1916f1a763f045b68fef1caa373c878906f187a470281bceb91d3240dc2008d2ca21338247608c9b178e2ddc8848c251e32373c0648eb1221643c47798c3d24013c667448ea71c9a38bc74e51c19de23b92667cec7199e47047055241a48243c25c0d24b1dd236d46108c1f17021bcc78c8c251bd62e347f08df91ea2312c00350ef978243ba7b1ce911dd22f946fe8ec30662353468586971ec635f48cb51959c4227d45778b5b232a2eac8ad8be51bfd46567748aef1c4237f48ca8d7f1d6e27d48e990ef17823b5c0cd8e891d4e39347178e9c9daf3b5c68a8c48a1df2bbc6fe90ef1c423adc70290cb1d12207c75c8d7f1d4e39347178e9c9757388457784011bfd432e7108eb71d123a9c72689f516b6350c5a38b451dae31247de8d1521962f845d58d731c5e3a72702cdfd1c0943be7488ccb1bfa2bbc5bc888f16a2326c46a8ec11c123f7c8778eb9103e353469f902f24863a448098dfd1c422de48778eb9103e35348ac8df3111e27d45778b5b1cfe2e4c8458b511fbe3c1c1b28b81206631b49464d3f9a7e48f2877d02f248637f44478e2113ea2bbc5ad8e7f1726422c5bc8b511fbe449c7638f0706ca371446a8c491702308460f8e991a2a31cc8778fab251a3c9c7205033a05e490c6fe8aef16b639fc5c9908b16f22d447ef8f0706ca37145c08c21183e3eac9468f271f213a6674c8ee89fbf3a44774868703363ae46a68e99a06e43b46964e058d0e066c7024eb79dd22d6c54e8d3b1d6d35fe921857120cd3b5e7488b4916c6353487084011dad381675c90131d2238148098b47168a49e468a8bf522b23ef44d28bce9c0b31246a69159134a3b5a69fd2431bee2f045f88e2f1d3934864d28dfea4fb49f46ff4c5794ba315c3834bc397863b026f3d0ff05ce379a5e1ce771c113cc672686711b56369474e8f311ccd2ea65e08bbb1751343e6879279220a3b3c6d98e2117ca31b489789f707de39f476283611b023abc34b8aef16c610048ad8c9b089a3284928848117862f045df8f0b2442432486990f097873ba45c08e2117ca1a5c5b1840122b62d1c5a28d451e163cb45e18fcb173242fc1518fbb034e44e48644fb59d22003c69a81a719aa3ed25e1cbc323e1430e7748e2117ca1a5c8ad8d45239e354c6be90c29b033a442608cbb1b023e62861cee92026388434b8fcb1eea430c2cf8d20a2b72d248ad4d81903e226c7da5105a20a343c93c8deb0fca0dac6c08d3f1e5a48f45778a9b248d441674887cd1a7244141528fb4a20b1f3469c91049d2b22c474a4fa19b760a947b851059d22428c7da4d3f95de340469f8f0a9b031f94687927915de36041028d01220a43647d04d8195de36cc8978e37003231b41b587e51bd634fc7858f2d23de0a5c91f4ea99d2236cc6c38f7b0c2e22c47f68db71d5134fe77c8d3f1b0147be8f7923d11aa43c27d0cc9b0899360687f8ca11df211346c08c49178a392291fcc3d115e0de46974ecb95de41bc7098e5511aa43c48bb8dc506f248b2784c3f11dd1404e4ad8ee8a49728ec77450ff86163ba26cfc8711dd12d2626a8ee8a4872b047744fcf82f23ba2817c7fd1dd3164c774902f1f9e113465092431d5e2f845a48d9f21fe492c8098f0915de3c2c60f8c211e5a393475390f918da3b2c793923f1f4248ac7029105219235d46bf84b11d3240cc7ef4fa18b262d246cf90131e1243fc9258ee90f9a48fc7908fa124c1404e77492791d9e2bbc6e29013205e11346508fcf1a862d8c7e68c3f24ae39947e78ee924863abc5f091191ed635cc0c78d692465495e78590c89f9b37142c98b491b3e43fc9258db31b0e3f345d68b6f0f9e0fbc793800f24ae32048c9908321ee44c462792611982425c64c4fcd9f9e3ba49218eaf17c23f3485d8dcf16a23f3c5b18b431cca3ba49218eaf0d2e43fc6e985931692367c5f08f6b219e2dc4193888f1d0e083427485e9205640048138ff32172348472f8e0500d2330477185771bda31948c9919d17993196817844d1942319474e90e49f9b3f3485d8fcf16c6350c5a190ff1ba63ba49218eaf17c244647b58bc3102e42a48258e86987f164c5a48d9f21fe492c6d9919318ea2dbc793800f210643dc6279250a027164c5a48d9f21fe492c6d98d87175a495c5b78c8123261f3c1f78f27001e420c87b9131189e49846608c39202630fc64c52579dd2490c7578bbf21fe40bc2268ca124ae3a9c76550f78b262d246cf90ff1b66464c74d4fcd9f9a35cc2c98b491b3e43fc6d9902f089a32847448ea724ae31b48c990f6a1772d3c7e78b631a862d0c7328ee924863abc34b85931692367c87f8db31ba62f8488c8f6b219e42ec7d28bd72446399477492431d5e3f3c34b85931692367c87f924b1b6640bc2268ca124b23dac8678d73178635d47028cc1235e3efc2c98d751c0a46bc88c8cc11a9635246b98b511f9e2d8c5a18dc51cca3ba49218eaf0d2e2d246cf90ff249636cc6e98be1205e1134650904b209a413c828905520ae416432d848ea0b3416474390851832164c6ba8e05235e33046a58d491786) (ReplayFast.packedGroup 6 0x2a6c6e28b4d1be648f47c48fcb003208246028ea5181e3e647578d151c1a39dc7678ddb1b6a0dac7d04bfd9dd2341491090c915de3cb46af9133173231746a18d731c422d8c5fe90d3248e2ee47708fcb17ce296c2fb8a9b247a3a8c7038e911b9e31c445788131f12082460780191a521f1469585691bd649147c28def20da37047c18c9f19ad41b6925906d0c1a1df45e18e6b1d9d3a8e774922121922bbc7968d5f22662ff46a18e2116c6434c9238b991ae62ee477090fb1a2a3a8c649906a9b2b47846e791d522423934753506d9772476483650d39b9e31748ea90d324792ff674890c915de350c9108f2d1abe44cc5cc8e2116c643ec6828c5d115e31c486c8bfd1772491c34d82971c72365491090c915de3cb46af91331732381c7748dcf16c6350c29c9255177e3454767913923e136567c491d51de21f1400c923d1b2a365c7628e371a6e315c7388f1f194e3f046518e8c9f833ba468a8c49089a39347538e891f8245cc6f6900b19ed2ff69218ee91c422d8c6a18b47168a35cc7e58e15211a421c6028a5b045a2ff48ba8fbaa1f73ba46b98bbf21f5341691090c915de3cb46af913318ba22bc6388e81077634145778f2d1d0248848648d5f2266317486c905d23ea373c4578c71246a3d2c52a923d10263bb47c4505da4862ecc6af908d20ba421a682cdc51a0a494c91e8a9b248e369471e83ef1dfa48bc77b8ec5201e1e0c62b8e070866483464b80bf0e9641f292acee924863a446b98fcb1c2a42346028be117863abc72c8ecea4a748846c68e069a0b2bbc9108f2d1b8a3a044578c711f12006471b8d0524a64882682d23d1c7a2a6c9234e3d9b4a38f2929cd8d1c0d434e52a8e891c9a3a9a6afcd5f21a63a02899d133244222bc79690c924a634147679255185247846e792211e5a22bc8998d051d9e495461490c924a63e3440992211e5a22bc8998d051d9e49546148f8b0ad2381a7c5cfcf1d22495491090c915de3cb489992531a0a3b3c7c588af18e243646198c931d463ad48f5910107de32c48fb4eb5a48e2f3c9328eaf1dbe0dac75a890f207a2d2c6588682986744cc6828ecf244231c4577925521923cb49298f8b115e30cc92391eb23d246b488083ef07463b148048f85190a00fc3414f8da3c244847268ea6985b3b7c1b58f2098530de46144c33a19243648358bcfa48644a41108925179d49569108aef24aa3b1c79691331a0a3b3c6e48af90d3630cc6169247153648f47c68d88a48b365c9224d899d2231c461e923f0f8a00641048d291d1a362465f8c6b1b2236627c5ce9118e221ac7c58af90d36491c54d923d24e21f146e08e8c9f17490c7488fcf10d622bc6388c2923c244a46e78dfd1f161f141048ec5181e1a0c2608e8d196e3d5481f8df3243e491a7c5d2711f1648f414b8a9b248d30a66388dc9054630f476287c51cae30a2682d25324422bbc45790c918e243646828d1524f2474457c8f36a3a3490c7e79253219244a46fe91e11b9e43649108aef1e5a341468a88af23a23a446fe9221115e43246388ed32486488414b88af21923bbc7f5822319d93b4e5e18bff005a3fac87987cf07de3b147698682a3a3491c90f8df31b8a47442608f36a4f349e457c8f36a4f30a8c76287c51b8a38ea8e8cc710d063b143e2825123a23e225e1ce91178534169218e911a0a2be479b4d059a0a44a411089251785341677488af1a862d146388e2105462d8c61e8ec50f8a34146e78dc51f112f0e5e19278979f3f3c90f8521179e3f52929cee92266488457788af1e5a350c5a290c918e2436474083bb24a62bbc79690c921b247d49218ee91f9e2ecc7408d43168e35cc09780c7028248d47a58e4d1a762d847538fcb20ba42346e791212226491c6798bd517ae30247e890c51fa52f5e5ea8bcf1fa9494e71082a316c630f476287c51b8a3e2471d923f1b9e3b3c6828d14a3eb3cb47268ea71d12490c7968e4d1d4e43245d990871d0248848fa8d8d22412f6e7748fcf17b62f5c929505d9dd205045d98d431ae63d2c5b08fcb1a7604bc6028fd7218e3f445ed905ca267490c7748aef1e5a350c8648d73244243648998bb3219a3a0486991d9025e05047a58d3b16c244e414c8d251f963f048468c0b24523f5c83a90c717b63f42899d0c915de3cb47748e21227239347538e88a1a731c46b48d67247a491c8f482532225476692191d8a19343249108aef1e5a381c0ae90d3248e44cc1048e271eb62a6c91e51339b8a44ca910caef244243c476d8f2d23b639347534b85970a3d5279ecdb51b663bcc8854d9f9b3e3284673844d18922f1c5e58f3c9fd73a4476f927897eb2ddc8684bd19d223a247538e4d0ce23a747a68ddb23573a247638ee521a243c46ff8e91115e46ac7748e9115de38842008be517a235cc5b18d43168e2d145df90ed1f963ae485f90f31f761f3c7938bf51fd648ec68751ab9a9a38748d550ef977e43bc7108cd915de37f488490371fbe449c7838dff1692492c8098d9f1dd2388434b8aef08022d8c5f2857717762eb46658bff21c23ce470490ed1d7237c45a38b45168637346da8dc51d0e08348328ffd1ffe40047718de1111201a47358c251cc637ac6e78df317023ef45ab8f25212637a43318fe11bae333c2b48eb5121e27b4793900d1cba41ec7d78ba89fbf2fe47ef84011bfd)) (q (ReplayFast.packedGroup 6 0x342c5778bb50f0e2d6c6a191271be637fc5ee8e8b06963f2c5a88d532159449e6858e7f0832167c5e18c4915de1e1c46a8df71d5e449c9078cdb1b76479c6758af91a6a185c0ec800f2086367c7854cdb98de342c73f84190b3e2f0c6248aef0f0e23546fb8eaf224e37f49078cdb1bd6492c6e78e9b16563a947bd90471a161e1c66d8deb2496373c6608c6f1d363d7c8528b2b1d4a3dec00787bf207a0f8466d8c811842307c7f38481034e479c57c8cb3195e22c437b8683216231646d090111b09411e675861723cd367e0658d9ea02315a4282901099b7308460f8f7119b6001c0f49047202e3d7c66a81a71f5939fe6ff8aef16b6342c3c38bb51e36483c5ee8f751bae23546f98e5f0b3a39fc6e28dcf0ae23cf47448ea71c9a2dbc7728f4d1c5e19c266dc70919b543a639c90e896df31b45b783ef1e4e003c7308e2f1d3939867308e31202d483e5778eb9241e3ae4685902f1bc629dc83c850113fe2c045e18c4916f238bc79550799a1635fc6398aef06ca23546e48cbb1c5e3c2c3388ce71e9a371483c8c4f248e3b9474e91cd234e316c1b0911ca0f319c47a68cbb1b92447c1b08e7d20f2491c7728e9d239a469c7aa502f95de3ae46858b5b205e48f42808e2f1e5548f65778b5b1a1640bc75c8d7f1c5e3caa907cd4d1bfe2d4487651a7a34e066c0518ceb19353bce20091cea24f2ed478d8dc9224e36ac6d6910b06ca3bca893ce89224e3b1c868910b1b62321c7724f1b96b63c6c40b8e7e9e572bbc46a86711e9a3cac9078e9d247a36c41b292469e5719c47a68ec715de23546988e8922163a9c7268e9d18fa3cac7c88bed1dc9483e76390711b9236ac6d68e551fde41bc6438ee49f23277c7c88c4f85a6479a795cc7d15de2d1c5a28c21183e1f3c793800f1e62420c7958c4f241e439a798c19b01463fb2817c88f205d44d68718c9b1d722ed46b59135211a11b488550798d3631b483c91eb1caa41bc7538e2f0ce23cc47a68ec7221544d675c927d9bb600b473b4d75a3ce428c30b8e50a16708844928bc29a5b34b464d8c490d3638845db8bdd216634b45ee8aef1aea2ffc6be927d1fb62d4c75c8a050d3631b489a8f0b1b66185c6f68f270f9a3aa479387cd0f9e38d47f28fe319261a6c63686171b663ecc69c8f7b0196304c6ab4ea99ef6342c6df88d91df142ce7068bc31982112464e8df3134a3ae46d990351b761f3c7938efd21661f347b88f7b1d5232cc4019251190612047d44b5397ba38845db8d4321da26945a98c9d06963f2a809cd79134a1e547845159a02645626edce911bb5419e92190669e07490c7814ee9a2de3ba280ed013203944a692191289a9b3a446a65187a30e3ba2777d2431ddd2fc69218bf0a29f490c8a75139a2723ba292ed25d1dd1454e7489152a2bf457c7744f3fa1fe3cfa8e7d1cf1dd1481e9038ee8a1db43b47744fcf9f9e499293bd24324ed47fe92191fea34f3a448d3521f9f9e487a91dce912475433692190cca38f471c7744e599d2239628dfd1bf1dd1470e80991c2a3233a448c851a39d22468a8c1ce91230546a68d48ee8a2bb490c8ae517fa2fe3ba2817d02f227545468a88ee8a3133a448c4524ba4963d72706ce911c1943ae8758ee8a15b42b477450e9a1d23ba2910cd01244138569218e149f6f3a447db50179d22405a7f6ce911fd93c2e7859220a1c32d248704fd19fa23ba27edcfdb1dd13f2e7e58ee899fb490c67e4e97a0263a5a679cfcf19e534969218d24a11f490c847508da4864232845d24321153c267848e2ca113490c8445087a486421a700cf091c0132267848c889c9343fc7244e6ba49639aa73cd24b1cf12e6e87f8b9a9a473c246914e5fa026397a7bad0131ee9309e9258c26984b492c6124c9da0263272745d0131d1539fe8178e7e97b72d346ff4fb38c2e3ecc89a4d17a48619c468b924717b6399a67cd2431d5e49da8f3d1e71bfd32f648787cd197a33e48fd4b5596aa414c84c4b5596aa2b3c5b34dd78a4237fa7dcce9105e23ee27d4c56913be3ea2703c297245938764578e1c97b744a474e4b4d9dd22f747108bb71a8614845a890ad169a35446a98bdaa2673a749234eaf9d22396444f8eae9eab31f465d8f5518b60d82910d2212266313c7035221a4863a449108c3d2266375c8648f2d1abe38e46e2922118ba388489990c91e5a381c760924318a231540378c3d18e222bc7c48ebb0cae082460780191a522ccc6eb8d5f23aa34ac9228d93248e2ee484491d91bfa3b3c6fe837906d63e4c27791f89d9f3b3c5e98db717fe33048208fe9178606d44928d150cf23e7a760d1211c9a3a9a71cd087211e2efc5dc92471de236cc71c8eaf1c0e3b0476f806f23b92f4e5e98b3298bb48848648f2d18ba491c6ca9133075a381a6cace81187a365262ed1331e5a31749218fcf244243247968d5f2266375c5d990891bfa22bc90f8df31b8a33b49218fcf15de3cb454d923d1b8a487c6f990d921922f3c6ea91331bae48846af8bb3210e373c8ec9089115e31c47578d151d9e30f47488dfd1f121f1400c90071d4a41fc73b8ce3005a30b283fce911bb241fc6ed836b1a55317674083ad1c0d44ce9218fcf1dd23a4491090c915de3cb46af88af1a8635cc63890d92266317462f8b991a0a2ff45d990cd23c244a43c78dcf1bfa3654923921f179e) (ReplayFast.packedGroup 6 0x3b1c7728dcf031e0a645dc90d12216476487888130c1a1d3c9168e671d763bb49284ce79bfe481c57751899982454c75c91b31a16469c6fe8de30c2a4624685861519ce0d846978ec71e9a38bc3384d2f9a1627d46f18d2f1d4e43c46858e4d15de43f489c8e2f1d39339e6738f0aa313462488f8ea71d9239346f98c4f1c5e19c474e91331e9a457477285ab1772380460b91d8a313339c7854d2f98e6388c61e80b71b8a34ba8d9d1b32312326a74acbe1177e049c7ba4da9976e35ac0939089036e327261bc789186e36a43bc8d8f1d29319e61e829718cd3ee60978bc2a33f31cc3e78e7d1c6e467c1b08fb89e1f1f947d052119e4e37149084ee79dce3c3a7d6cc1f18423eb2753cea71d932bbc764906f1c26381c5b28dad21e234c47444ec99c0e2d944098ec921e92d965778b65180e437c68a90f50a1e371471d90f51c0e069c6038d1502ba31ec59982091c4e3cc484050dfa1be31242268ca11e15301e603844d19423c2a603d06f180e39545b08e0720de301c72a8dad15de384c8788d3123b5301e86f8c49180e381c8378e1315de37145a888d521e230f46078feb1b5e43d47038c7b02ba143c8d08e9a980f2bbc86f8c491936381c8d18feb16a2303a5b0ce0710263b2487a4c0fa1da37fa703ce071e16328422690df1892303c68a8e991fd63c2c650844d16c22bbc6038e2120de39549238e1311aa43c461e8db31de22d646858ee923b5449e2cf9126a48f437c7858ca1089a31246078d1515de301c8378b611caa2a6c71792471efa37343388e9d1e9a35a45df82211dca44848464f7d9d3a2f0c8908bbf124a2fc2607cc0720de384c5b08e5515de388446a90f11b8a437c7858ca1089a31243a788af1c7608246078dff23ce473c7be4e0796a22bba603cf0b194211348f38aef21be3c2c650844d18922d846038e2f1d3a381c92391ef18ee37148bb8feb2052342c502891d1ce238dc00c8eca9c0f41bc5b08e5515362bba8bbd0df1e1632842268c4916c2301c7178e9d2052342c8378e5519362bbc5a888d5153647bc8bb924718ee37fc8f390ed1a2a462443582d31c0e2df47cd5029a1be3c2c650844d18922d8460390291c5e3a72814cf0b19421134814906f16c2395454d8aeea053491c6ff8f0b1942113486f8c9b205241bc7098df11cfe43c414b8d9b18e222bc6248c3d1c3a34545ee91c31a5e00641048e37209249cc8798ca71d7e458c69651c3976e378c3c191c319ce2f0c3f58e9696c3437c7858ca1089a312464d8aef16c238bc8c88d0b1bfe3adc4098e8b18fe435c650844d240e3fac8dc8be50d2e14845da51b9a372345286bd0d715de44e474450d79d3a435c9234c7f9d6e3a2c4098b6115de3c2c650844d1bfe10048c88d0b16c6437c6248c9b168a435c63f920721863fac8dc8d1498ff3c2c650844d2322342c7178b6115de491c74e913923b5435e86b90f4a18714845dd90c29d6f3c2c650844d232241bc70990f11d6e3a228c8d0df1e1632842268c4923223fac8378e1318fe43c47178bed20ce356c6d891faa0cf2bbc8378e1318fe43c469891daa3f7491c74e8bbd23f6419c70a8f4ea32341bc7098c7f21e236d45778d3123b531fe5b090df1e1632842268c4918fe34546ff8b5910262bbc86f8c49193640a420090ed1fd636d41b59191197a3aec1bc8c7124e131fe5b090df1e1632842268c4919362bbc63f918910d646dc1048c0f238e40a48e78f9aa38f3c2c6508dff0899473e2008df30936473c6bc8fea9f3713047cd4b61a0de384c5778b611b623cfc8788d3123b52d867858e2f1c42437c650844d1892326c8378e1315de43d48ed8b61238e2bbc8ed8d3b21ea12042b48f0b1c5e437c650844d189241bc70989b7249e476c7178da71c41493e878881318e2341c9278deb06d6097468f8b3300323fac77c8e931a5244cc6bd92451bce48846ff4de79bce39245e191d31bda1ccc8208dfd1a45471e6858eb721e2204c68382531b1a471c67e8e9d248e345c74051c79fd646e40b38d151df2471c14c8e9d248e3a046eb921e9a2f3f3c6ff4da79b92437c7858ca1089a312464d906f1c262bbc6438da71a62491c68b8db524fa3a727edcbe51afa1ce47ed4e8b84a643d275bcd0b15de39fc75b8e209e3739fc8784ef39af23bca7dccfb91f31435e577906f1c26476c75b8ee921e2435c72a4f3f98da435c8f451fb88da3a2293ed27d1fd5369e577906f11aa34c46d38e54980f41bc72a8aef23b634ec5b08d6922422ecc6038e1517853d3e0168bc2a37334e48a991b89d7f3afc6658f4ea26735bc6b591329d5b34e48f391a718fa13047568f991ca226d46dd8ea523f5467665d8d3923ce469c63e84c11d5a3e6472886391cea467485186f71a163cfc77c4ceb8afe11d46754dbf9b7e1f948fd4bb5976e470c7ba912788322f0a5b6c7090d0e33aa7f7cc8715363fbc71790710ce23d347634ce991e232ec4838d3919d23c8476185d709de467a69cc49b23cd3e8679387cd1cfa3e8291dc36b23d61f3c7938e7d24761f347d0cfa11f6e34e48f34e7f9cfe35349078e5d16d9360640f889b1ca139766398c4f1b6639747938e7d06c236048f34b6d95de0d9446a920f16da3d34717867096db2db47728d311d1139fe5778d0b1bee39fc7579127176a1e1c78d8e891d4e39347178e9ca24f))) (q (q (ReplayFast.packedGroup 6 0x359c6e28aef15362d8c87d90b501ea2f8475790b31a1631245fa90e3190e36d41b58c71247e3c84752801897c32f8464e8f7520b64222898d13121da3882898cea7226239347178e9d18f235345df86711e9a3b1c79f8aef0d3635cc6658eb91bb635ac0938c9b211a44a45fa91ff1b9e399c63390f111aa44d488991ea9ae73a9c8768aef226239347178e9d18f235346b98b531d4e1a6c5778c791a9a38bc3388f4d1d8e44c47268e9d1e7e36cc87c923b07de3c9c73e8fa11dee1f3450d90a31f6e30dc733912923c242cc6e78c4918ce2fd493b4b539d72049c5a98dfea227444c77e8fac986f30dc8f350ed9d4e2bbc63c8d4d226239347178e9d1e163cfc5cf8dff0802479c8768dc5123a3ae46d98ccb20ee3c9c78790a3220a3be48af8e0c98f331e46278d811e7e36741b08e7d23ce27dc6e28e709bb73ae46908ddaa4ef43c446a90e29e7f38bc7538d0b2262393474e8f3f1936396462492771d7219c45c28e21219a399c7a68ec718da39fc72e8d4d176643446fe90f11b1a47a25d9cbb31a4a0a646a8908b22fe3ee279fcea724ee3ae43388f4d1d8e44c47268e9d170a38846858f1b1e7e397467c90e2a4ef3a9c3388f4d1d8e342c5c28e212262393474e850124ee439c8718f3f1e352e167538d0b226239345c28df3189e332c74a4b859d4e342c8988e4d1c5e3a745c290fd0ae23a9c71786711e9a3b1c8988e4d1d3a3c2c6858c6d230a39f41b08de31e4e1f345cf90fd177a35fc8468eb91ab6353c6b48f2122a2442c6f5816724fe309a5c2d1851cfa0d845cf8c6d1a163abc2808e5919762e1475c8679233d43f675390fd1d4e19c47a691311c9a3a746858c6d230a39f41b08de31b362e7c6e98dc91fb22ee46a68eaf1bfe2efc6be921317e22f645e190e1189143f63388f4d1d8e44c47268e9d1a1643c4577913921f946166368dc51ce227dc8f350e1a1c22d8c5774e959a9a38bc75c86971d2a3a726f1cb9f1bc61a5c8c28d4c9e372fd478d4d7d9afa43a2898d131199636ac63a8d87206a2db464087cf1e4e003c7da925b1fda33046dd8c38a06b40d48f34c399872310c7f34ccb940a479a898cdab18ea3ae46ff913119962ffc80d8d4d1a422f745778ef31c4240747048f3924222f145e38c21183e3ae45b6800f24563a6c685920f1b9e261c73c80a121b5406e6ff91e7189e406a898ce511b5631d45b691312422003a790d1e71e423dc430b8dbb1ca149de2809276a037360480d8dab1d8642f48974dfd9cb249dc885515f8442457a5cfcdff173e342c5778ea71b0235346fe8be10d2e397c7ba8bbf22b239347818c9b234638bc74e4b9fa2b20a941988e5096db45648d18b6d1935397e7538d811a9a45647268bd91cbe2e7c5df8f630d0e38bc74e4e5f95de3a9c72f8d8117b245647268b631ec61a1c7178e9c9cbf37f46c08d4d0d2e2f8472f8fdb1a8a35cc92e8aef16c63c0c87d8c49178611245f890bf24052d1e5a38aee968b2d145774f0396c645646c08d4d080243847b18697054a342a8acceb922b23c0c8ac8c49193636046a68eb91836460c6858bb717ba37fa60dcea71d72456464d8d811a9a34847268ddb1c5e3a72781ce2f1d4e37f46c08d4d1a4231247108f031936393460d8d811a9a34846fe8e21242632348e98e99112a43ba60dce9d2306342a781cbe1177e3c0c74a8c9d0432306c8c38bc2976f36046a68bb71a4237f47ba901d1bfe1e1c5e191872352236406c8d4b2025376e6ed8da917be39da8acd1591a163ae45e48e2f1d4e3b246c08d4d176e33ac75c8dfd1c9a19c474e8f4d1ad644a48468ec71cce373c5778bf519ce3b948ff81b118ce43c446a9135222644aa633c37918cd339e6738bda979336046a68ceb16ee2f245df8f18979336046a68d211bfa38845f08f75164a43b46ff5159978a2f1c6c08d4d1d7234846fe91591d722f246f88f4d1c5e19c26f8cec91be22fe45bd8b771b02353475c8d211bfa3b1c5778bf51a8639fc8788ee518ee37fc6bc8f091bd6028479490e2a2b338848ac8697242639ac5d68bbb014249047a68e2f0ce1484e5f086971ee93ca69098f28979337fc6fe8d811a9a34845e48b7717ba2d545db91bf1a952d567108ef315dd49067648b771d8e3b9492090e2a37f1e1c7ba4d4b97ba43b46a58bb71eea327434b834b16a62d548df4bc9978a2f246bd89851736353c7844d819b02454c75c4cf386a633ca8a9d1531e9a38bc3385153a2a62de45bb91b31a16469c57791951d92454c7638bf515de2fe45bd91b31a1637f473f90f11a863b946e28c4f115e49cc71b80191c75465671091952356481c6ff51aba3563c626a1cd431ade37fc6bc8b5106a63f3c7848c89215a1e445a78ba721223f448628610a2a73a9c8d98d0b234e37f47268c9b22a644cc710914f1c5e3a728a7ceb9193635cc6b58ddb229e433467e8e7715de35dc92c8f6b1a863eec8608b4f1fa1439e7538e4d0ce23a746bf914f24ee433467e90d12216399c92c8f6b21e2307c6108d8d21cd44ce6cd91331ba6326c8a98eb92366342c64691d318922f0c8c491a71bfa38bc7538eb9191a39dc72686711d3a3d346b58d7f1772423c2858c1d184a2a745e84bb9864e0a648d551339d923a9c6398c9b22a63ae48d98d0b191a31245e191a71bfa393471786711d3a44cc7a68d7f22ba) (ReplayFast.packedGroup 4 0x375c34b9213224e31245778b5121c131ee764913118f63b947a68e2f0ce131ee7538c7b1bb239347178e9d1b5e479c8b38ea71bfe479c5778b511c5e19c47a68ec71bb2393474e8daf16da3c2c63d8dd717ba43ac6e283651fde455c77c8c3d1b7e311c70551679a9a32ec69c88f122ce31f47808e5098f73a9c6ec8e4d14360dac7178e9d1b5e3fbe7648e2f0ce23d3476391311dca37148ab8c3d1fde2bba61ecc3d18f60de470d8d1aa2af234c0e69157190d376676491311bb235346c08d391ace33a41b58e2f0ce23d347638ee520e2371478e8ee699d3359c6ec8d4d1a7232ec6c091e71bfe33a46ba8caf1cea391a6b3cd671d8e3d34717867099db031c7104d679bb2353469c8d811ace22bc6e28cec9acf342c6b38e5919362fd457790f11e362d6c71089f516a2456c5f28dfe9acf342c6ec8d4d1a7236046b3915d1b9e15c414c818f21a242dc834515d9d9244c48ae8e2f0ce1359e76491311ace3b947a68e2f0ce1376676491311bb244dc7728f4d1c5e19c289bcbdb15dd37667648dd9226244dc6fb8b9f1be62d1471786711e9a3b1c7728b971ace2bbc5b18a9b21f6366c85a80f517c23abc8598d0b18922fd48718c8706d6341c8954b9f973e38bc3384b9f9d92366c5cf8dd9226244dc6fb8b451e9a3b1c7728b971bae)) (q (ReplayFast.packedGroup 3 0x2a6c5a78b51215a2e9c5f18fd12182431c2988e9d1d923a9c6ec8eb9226238bc3388f4d1dca38846ff8aef169e35bc5cb8d7906a62d448568ba71fa2351c8f38bdb1a9a13046398cbb176233cc6e88fcf1cce45647348cdd1b46003c5958e751a4e47f47cc4e9d9d3a3bbc8ec90871fae2ddc5bc8f6c9bb33a9c6ec8daf1c9a38bc74e4daf9b5e3c2c63d8d4d19762db47108dff1d5a37ac8ce8aee96db3b2463d8d4d19762db46d78d3918de44c471786711e9a3b948f384c11f320d8473a8e231ebe3ed46e2908318c213ec71d4c7b9d9244c471786711e9a3b9463d8d0b177637fc5a68aee97773b248988ee51776) (q (ReplayFast.packedGroup 1 0x38bc3388f4d1dca376475c83531bfd3a9e7538ec91c5e19c47a68dd91d7244c47728d6f172e2d1c7268e21176237fc6bc8fcf06a633cc5778ced06ca) (ReplayFast.packedGroup 0 0x1e1632842268ec91d4e376475c8aef1de637fa764cec92262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002100040080041000008000000440000001040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002100040080041000008000000440000001040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,58,66,72,102,106,135,156,162,175,186,200,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b67,b78,b81,b87,b93,b100,b102,b117]) rfl
