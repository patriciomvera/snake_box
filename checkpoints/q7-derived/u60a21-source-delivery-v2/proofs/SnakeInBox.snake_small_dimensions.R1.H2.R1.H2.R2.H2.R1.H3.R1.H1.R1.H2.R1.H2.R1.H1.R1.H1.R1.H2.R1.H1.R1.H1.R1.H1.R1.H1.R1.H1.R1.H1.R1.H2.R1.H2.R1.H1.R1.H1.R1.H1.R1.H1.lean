import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4456895)) (leaf 139100905971885)) (.fork (.fork (leaf 57465681) (leaf 85218258296859)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4424089)) (leaf 4399639)) (.fork (leaf 129207986053219) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 124807791796355)) (leaf 136905775440087)) (.fork (leaf 4473267) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 58039191)) (leaf 31339772813337)) (.fork (leaf 55204413) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140204578824415)) (leaf 129208120270947)) (.fork (leaf 469013799703) (leaf 53002939))) (.fork (.fork (.fork (leaf 4260137) (leaf 1247920940039705221737177874552)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 67626072694811)) (leaf 4522491)) (.fork (leaf 57105189) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 49796268086) (leaf 141304224768237)) (leaf 110510650499207)) (.fork (leaf 4243763) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53332555735117)) (leaf 645)) (.fork (.fork (leaf 136905775554777) (leaf 4489665)) (leaf 55024167))) (.fork (.fork (.fork (leaf 42817151055) (leaf 649)) (leaf 56892171)) (.fork (leaf 4407711) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 136904835670185)) (leaf 4456961)) (.fork (leaf 58384725) (leaf 4325687))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 99509896421429)) (leaf 792339655980340863884071403552)) (.fork (leaf 1059748007188411278803332268172) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 51132727140421)) (leaf 965653078595662189055595044870)) (.fork (leaf 444985893593) (leaf 475322802985))) (.fork (.fork (.fork (leaf 57285435) (leaf 112707257475149)) (leaf 56138415)) (.fork (leaf 4424129) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 114912724066501)) (leaf 469282267927)) (.fork (leaf 1005271995260933923337441165334) (leaf 44025258081))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1129071441495734758279226654792)) (leaf 106115691372703)) (.fork (leaf 55401045) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1158785629216065251710269030484)) (leaf 4301323)) (.fork (.fork (leaf 56548065) (leaf 473711993635)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4506029) (leaf 4366867)) (leaf 134705544077493)) (.fork (leaf 70927023825015) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 52642485)) (leaf 639)) (.fork (leaf 64328477483107) (leaf 4358465))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 140202699514015)) (leaf 136903762026697)) (.fork (leaf 85214231748619) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 95118293082253)) (leaf 70926889607285)) (.fork (leaf 4473321) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 117110136348821)) (leaf 18144022437905)) (.fork (leaf 4211023) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 46574649350)) (leaf 629)) (.fork (leaf 124805644050563) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4407791) (leaf 713101823203226734181224775704)) (leaf 851768033450220264447797690392)) (.fork (leaf 80814775779332) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 2698708711537573147103288501221146424141955106)) (leaf 99509627953173)) (.fork (leaf 4473237) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4522395)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1257824460501553204927940493436)) (leaf 4407743)) (.fork (leaf 99516339658901) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4309347)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4473337)) (leaf 70926620958785)) (.fork (leaf 4473239) (leaf 43085619283))) (.fork (.fork (.fork (leaf 56367819) (leaf 1010224360840251973481320742936)) (leaf 140204444672231)) (.fork (leaf 130) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 53328528744465)) (leaf 673482905652376172523805573128)) (.fork (leaf 136904298930329) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 53017886822) (leaf 732911281978543932467369508872)) (leaf 4325657)) (.fork (leaf 468879565591) (leaf 57596769))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 6 (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54712833)) (leaf 4407759)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 871577492225609516479219892256)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 54139323) (leaf 445120127705)) (leaf 4210959)) (.fork (leaf 136905641238745) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55237185)) (leaf 4587989)) (.fork (leaf 34636696870935) (leaf 56711925))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 693292363247137775041065943048)) (leaf 4260129)) (.fork (leaf 1223161534459014884902752075886) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 55974555)) (leaf 48934106603603)) (.fork (leaf 141304224751841) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 97318390292525)) (leaf 103915996749877)) (.fork (leaf 136901614297269) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4243741)) (leaf 51944013910)) (.fork (leaf 56187573) (leaf 54483429))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 455321920243)) (leaf 122606218076311)) (.fork (leaf 4391241) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 138004750229731)) (leaf 4506061)) (.fork (.fork (leaf 4292909) (leaf 140204577906811)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4276597) (leaf 577)) (leaf 42336097181701)) (.fork (leaf 123709622509721) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 140204444672215)) (leaf 136904835801289)) (.fork (leaf 4522451) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4211055)) (leaf 4301323)) (.fork (leaf 807196751205662006868798095366) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1109252612881106658073752371264)) (leaf 57088803)) (.fork (leaf 58203051) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4325659) (leaf 86322064891931)) (leaf 69823350956087)) (.fork (leaf 935920755438411884356153589818) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 42334217674757)) (leaf 123709622509769)) (.fork (leaf 128106594902153) (leaf 4260175))) (.fork (.fork (.fork (leaf 4424109) (leaf 140200551833759)) (leaf 4506063)) (.fork (leaf 139103053652125) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4260151)) (leaf 54494462076)) (.fork (.fork (leaf 7194383321030331514884) (leaf 109410601984131)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 15971647750865510403)) (leaf 4596271)) (.fork (leaf 110511187435657) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 57072417)) (leaf 439079592649)) (.fork (leaf 4292907) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 69827109511223)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 4243755))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 99517816152117)) (leaf 98416693764227)) (.fork (leaf 106115691372719) (leaf 681))) (.fork (.fork (.fork (leaf 435992208065) (leaf 121510330736797)) (leaf 53332287332425)) (.fork (leaf 101716972740661) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 141303956299993)) (leaf 53330676293649)) (.fork (leaf 693292364427837485998026178580) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4276569)) (leaf 4243739)) (.fork (leaf 732911281978543928618877485064) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4456951)) (leaf 1015176725534081272640691126410)) (.fork (leaf 92918464454791) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 990414902064898750246649167888)) (leaf 139105067163771)) (.fork (leaf 100617059360903) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55630449)) (leaf 4276521)) (.fork (leaf 53008689) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 737863646672391243276268879882)) (leaf 55433817)) (.fork (leaf 4538783) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 139105067032699)) (leaf 69823350956063)) (.fork (leaf 4587981) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 54352341) (leaf 46173003905)) (leaf 4473301)) (.fork (leaf 4555201) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 469148033815)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 4243813))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 105015105872015)) (leaf 4522391)) (.fork (leaf 35737416605737) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4292929)) (leaf 96217938911367)) (.fork (.fork (leaf 123709622493337) (leaf 4342031)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 460020114175) (leaf 673482905652448238364382052364)) (leaf 891386950410734484999266664488)) (.fork (leaf 123709085556881) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4588003)) (leaf 4555181)) (.fork (leaf 99509896388629) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4211031)) (leaf 970605442699177659059233914888)) (.fork (leaf 4276533) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 891386950410734484999266664520)) (leaf 4210987)) (.fork (leaf 1064685864255900868649226977326) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 58384737)) (leaf 4571537)) (.fork (leaf 16079734143533146123) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 119311307448473)) (leaf 4358525)) (.fork (leaf 66526426865689) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4538769) (leaf 135805726941411)) (leaf 35736342700049)) (.fork (leaf 80823433846787) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 4489647)) (leaf 53778831)) (.fork (.fork (leaf 130303739125805) (leaf 4407779)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 827006209981051255601953849414)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4506031) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 123710025179345)) (leaf 955748349207967563039883952259)) (.fork (leaf 140204578660475) (leaf 53401953))) (.fork (.fork (.fork (leaf 48453926946) (leaf 18144022454287)) (leaf 54680061)) (.fork (leaf 69827243729007) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 466060649233)) (leaf 35736342749201)) (.fork (leaf 44535388905489) (leaf 4235779))) (.fork (.fork (.fork (leaf 4407727) (leaf 1064700371882249584611597336622)) (leaf 871577492225609516479488393296)) (.fork (leaf 46734143692805) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4555237)) (leaf 4456879)) (.fork (leaf 641) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 56515293)) (leaf 54335955)) (.fork (leaf 4522421) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 100615985504407)) (leaf 141304358985975)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 585)) (leaf 56859399))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 70927023808609)) (leaf 861672762837928402911926845468)) (.fork (leaf 128108608643271) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 112705378295821)) (leaf 140202833862815)) (.fork (leaf 127008828317795) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53762445)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101715094462601) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 30239321546759)) (leaf 44535388905541)) (.fork (leaf 461496689413) (leaf 460288582399))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 5021876)) (leaf 4424093)) (.fork (leaf 99517816021045) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4227369)) (leaf 110512261111943)) (.fork (leaf 4235779) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 57056031) (leaf 4292941)) (leaf 35737416605713)) (.fork (leaf 4424161) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123709085573325)) (leaf 52229017165851)) (.fork (leaf 42334217707533) (leaf 452771472107))) (.fork (.fork (.fork (leaf 56679153) (leaf 1109271653573455062323789299776)) (leaf 250)) (.fork (leaf 105015642808479) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53286355050)) (leaf 4260161)) (.fork (leaf 53332689936415) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 122) (leaf 125909316690019)) (leaf 4325655)) (.fork (leaf 437603017411) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 26)) (leaf 56171187)) (.fork (leaf 647) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 106115557138605)) (leaf 74225826193411)) (.fork (leaf 140204713140347) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 67627817787491)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4456905) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55614063) (leaf 127005338427527)) (leaf 15976151900248694787)) (.fork (leaf 66526426767385) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 72019286777859)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 33538661785629)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 127005338443943)) (leaf 653)) (.fork (leaf 4588027) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 40266702889)) (leaf 43432789811215)) (.fork (leaf 464852542219) (leaf 4276579))) (.fork (.fork (.fork (leaf 43756789853) (leaf 643)) (leaf 106114751766697)) (.fork (leaf 48934106505241) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 101717107974297)) (leaf 98)) (.fork (leaf 4210971) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4588005) (leaf 4587987)) (leaf 123709890928845)) (.fork (leaf 112711552868493) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 87421577420827)) (leaf 87421443301511)) (.fork (leaf 443643552467) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 110512261243017)) (leaf 39033669476355)) (.fork (leaf 56531679) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 673482904471784551806394269704)) (leaf 4407731)) (.fork (.fork (leaf 51407077454) (leaf 4555257)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4563499)) (leaf 990414901474535384244131266576)) (.fork (leaf 18143888236565) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 76424849481731)) (leaf 464315605771)) (.fork (leaf 117111747322053) (leaf 4555183))) (.fork (.fork (.fork (leaf 450892194535) (leaf 464584073995)) (leaf 72018749874179)) (.fork (leaf 455456154355) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 990405230067978467210733617168)) (leaf 66526426865737)) (.fork (leaf 141304358985951) (leaf 4506087))) (.fork (.fork (.fork (leaf 4588009) (leaf 812149115899509319876720754696)) (leaf 727958917284696619459446849542)) (.fork (leaf 4424105) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 92919001325703)) (leaf 138004616012003)) (.fork (leaf 57613155) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4440533) (leaf 1188490447982663666200514658400)) (leaf 476799378221)) (.fork (leaf 35736342732817) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 53385567)) (leaf 457066963705)) (.fork (.fork (leaf 4489697) (leaf 56924943)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 455724622579) (leaf 44535522664463)) (leaf 112705109843981)) (.fork (leaf 121509793800269) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 66526963769429)) (leaf 106114751766673)) (.fork (leaf 1247920940039705221736103870584) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53332555702301)) (leaf 125909315919971)) (.fork (leaf 123710025212113) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 762606125262424593148619816980)) (leaf 53332690001951)) (.fork (leaf 70927023349823) (leaf 4210983))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 53025075)) (leaf 85218258313243)) (.fork (leaf 56908557) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4440571)) (leaf 822024830477183337389646970892)) (.fork (leaf 66527500738601) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 56122029) (leaf 89619258433539)) (leaf 56351433)) (.fork (leaf 138004481663099) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 478275953455)) (leaf 46732801122309)) (.fork (leaf 53330676293661) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4563499) (leaf 4358443)) (leaf 1153833264669796396540917596242)) (.fork (leaf 53332287348809) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 438945358537)) (leaf 58384685)) (.fork (leaf 112707257344069) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571585) (leaf 836910939368709853920291733522)) (leaf 41877512257)) (.fork (leaf 106114751783085) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4358523)) (leaf 443509318355)) (.fork (leaf 136905641205941) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4260135)) (leaf 455590388467)) (.fork (leaf 4473315) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4292891)) (leaf 931005867666333555936184696888)) (.fork (leaf 4243811) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 53565813) (leaf 1262776220732490710621275799678)) (leaf 668530539777937239348428750854)) (.fork (leaf 812149115899509316028228730888) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4211043)) (leaf 5014110)) (.fork (.fork (leaf 67626206978075) (leaf 136904835899561)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 461630923525)) (leaf 85214231765019)) (.fork (leaf 4358441) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 50064736314)) (leaf 58006419)) (.fork (leaf 575) (leaf 4440451))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4268551)) (leaf 123710025162911)) (.fork (leaf 101716973494325) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85214097530899)) (leaf 54876693)) (.fork (leaf 21441483431939) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 58384681) (leaf 1049843277800703140339202981928)) (leaf 4555235)) (.fork (leaf 85214097530891) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1267728283084220674327277469824)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4374789) (leaf 133))) (.fork (.fork (.fork (leaf 4506083) (leaf 1158785629363652716749034913876)) (leaf 435857973953)) (.fork (leaf 123709622493385) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1025081454921766890906921844766)) (leaf 4505993)) (.fork (.fork (leaf 58384665) (leaf 55531042086981)) (leaf 4309291))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 85221748859011)) (leaf 30238650343447)) (.fork (leaf 57416523) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 56154801)) (leaf 136904298930377)) (.fork (leaf 44) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4465183)) (leaf 4522465)) (.fork (leaf 4424149) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 140203773255855)) (leaf 52822711)) (.fork (leaf 70926621024345) (leaf 4522493))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 57219891)) (leaf 136901614280857)) (.fork (leaf 48856629288) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 43435608825863)) (leaf 39035280089091)) (.fork (leaf 55761537) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 44964896879) (leaf 87421711769627)) (leaf 113811198828687)) (.fork (leaf 24740152582149) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 135805324288227)) (leaf 105015105904807)) (.fork (.fork (leaf 4374801) (leaf 103916265447477)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4538837) (leaf 105015105904783)) (leaf 473443525411)) (.fork (leaf 52212482138) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 35736342749209)) (leaf 35737953542169)) (.fork (leaf 48051224604) (leaf 4374825))) (.fork (.fork (.fork (leaf 53926305) (leaf 4456841)) (leaf 89620063739907)) (.fork (leaf 4358505) (leaf 59930430972003))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 441898509007)) (leaf 124808194449539)) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4440501)) (leaf 112707257376845)) (.fork (leaf 473577759523) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4538849)) (leaf 4210999)) (.fork (leaf 58022805) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 66528305913909)) (leaf 141304224751809)) (.fork (leaf 792339658304644129070137081888) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1188499817268455151218130681952)) (leaf 4497955)) (.fork (leaf 453979579121) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4292893) (leaf 56875785)) (leaf 1049843277800734667185996464168)) (.fork (leaf 56482521) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4522453)) (leaf 46843117578)) (.fork (leaf 1079557465668652625655670014100) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 58384741) (leaf 47380054034)) (leaf 4268551)) (.fork (leaf 970605443289509498214958530568) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1049828770395719859609753681960)) (leaf 1208304440598833875861399470184)) (.fork (leaf 457201197817) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 56302275)) (leaf 473980461859)) (.fork (leaf 4555177) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 130306155323469)) (leaf 140200686117039)) (.fork (leaf 4432411) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 931005867666333557036501762104)) (leaf 891386950410734484999266435112)) (.fork (leaf 1064700371365736244199323451438) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 137997233135739)) (leaf 53331750395977)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 657)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53331750395921)) (leaf 101717107974313)) (.fork (leaf 58384693) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53332690001999)) (leaf 693292364427837485998026178568)) (.fork (leaf 4440475) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 119311441272983)) (leaf 470758843163)) (.fork (leaf 57039645) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4260111)) (leaf 1247920940039705215139034103928)) (.fork (leaf 4227457) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 51809779796) (leaf 97318389293101)) (leaf 599)) (.fork (leaf 655) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4211019)) (leaf 131407277777123)) (.fork (leaf 45636067449) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 40132468775) (leaf 633)) (leaf 57269049)) (.fork (leaf 86322065793051) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374799) (leaf 4522393)) (leaf 57645927)) (.fork (.fork (leaf 4276503) (leaf 841863304062557166928214392852)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 470893077275) (leaf 99509359386645)) (leaf 129207851311203)) (.fork (leaf 76425118900227) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 57990033)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 470356140827))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 120406926254107)) (leaf 58384669)) (.fork (leaf 100615985488007) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 881482221023039860632889884708)) (leaf 4309253)) (.fork (leaf 4334095) (leaf 4211015))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 68726792429613)) (leaf 54122937)) (.fork (leaf 4497955) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 625)) (leaf 4342043)) (.fork (leaf 123709890896077) (leaf 57826173))) (.fork (.fork (.fork (leaf 846815668756404478286534066198) (leaf 1105924)) (leaf 96218610196615)) (.fork (leaf 434515632827) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 92919001391241)) (leaf 4407703)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 112705378295877)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 136904835915945)) (leaf 52231030431771)) (.fork (leaf 437334549187) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4243717)) (leaf 4530727)) (.fork (leaf 137997233119323) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 57629541)) (leaf 463241732871)) (.fork (leaf 665) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 39058595863)) (leaf 55253571)) (.fork (leaf 124802288099427) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4505991)) (leaf 70926889394241)) (.fork (leaf 83022322917507) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 72019286745091)) (leaf 67627683438675)) (.fork (leaf 127007083520135) (leaf 55990941))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 99517815234611)) (leaf 4506089)) (.fork (leaf 72019286728707) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 127004935774343)) (leaf 464718308107)) (.fork (leaf 53205321) (leaf 5021748))) (.fork (.fork (.fork (leaf 4227393) (leaf 55040553)) (leaf 95115071070253)) (.fork (leaf 58399683) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140202833862863)) (leaf 114912724066449)) (.fork (leaf 53330676293663) (leaf 4571545))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 137997098901595)) (leaf 24740957888517)) (.fork (leaf 57449295) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 119311441764563)) (leaf 87420906365063)) (.fork (leaf 827006209980988204657079271438) (leaf 471966950177))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 443777786579)) (leaf 807196751205625974773244248070)) (.fork (leaf 55530505150469) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 21442020302851)) (leaf 114912858317001)) (.fork (leaf 29138736029701) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 970605443289473469417939566600) (leaf 53332287348761)) (leaf 55827081)) (.fork (leaf 68726792233005) (leaf 906244044492249402425136169006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 127008962797667)) (leaf 54303183)) (.fork (.fork (leaf 107211712913411) (leaf 106115288703129)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4227425) (leaf 2163392811492445440261135065858036871672676356)) (leaf 55958169)) (.fork (leaf 137997098901619) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 85222151577731)) (leaf 4440573)) (.fork (leaf 4530727) (leaf 4473289))) (.fork (.fork (.fork (leaf 55941783) (leaf 4555261)) (leaf 53582199)) (.fork (leaf 138003407855771) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 16084238292916330507)) (leaf 137997233119347)) (.fork (leaf 851768033450251791294590943256) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4489723) (leaf 72018481422339)) (leaf 452368769771)) (.fork (leaf 4292879) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 107212249784323)) (leaf 121510330736837)) (.fork (leaf 141304358969569) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 55220799) (leaf 118207768879239)) (leaf 121510062301261)) (.fork (leaf 1129071441495703231432567619656) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 70926620958809)) (leaf 29140078370853)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4456849)) (leaf 172))) (.fork (.fork (.fork (leaf 53598585) (leaf 139104664461493)) (leaf 64328209031237)) (.fork (leaf 4227417) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 443375084243)) (leaf 4325661)) (.fork (leaf 95115071037453) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4506057)) (leaf 732911280207620468745741565960)) (.fork (leaf 52883652708) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 47830836387863)) (leaf 4522397)) (.fork (leaf 100617059377319) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53332287234073)) (leaf 671)) (.fork (leaf 55073325) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 454113813233)) (leaf 141304224555201)) (.fork (leaf 31339638497305) (leaf 442032743119))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4260113)) (leaf 57727649128487)) (.fork (leaf 615) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 42280214599)) (leaf 4227353)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 138003542139035)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4342041)) (leaf 99513654485013)) (.fork (leaf 631) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4440477)) (leaf 114912455172233)) (.fork (leaf 990414902064898750246514917392) (leaf 58384695))) (.fork (.fork (.fork (leaf 4571523) (leaf 4440525)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57809787)) (leaf 134705812644067)) (.fork (leaf 673482905652448238364382035976) (leaf 4342113))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 34638307581975)) (leaf 4227333)) (.fork (leaf 583) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 123709085556937)) (leaf 436126442177)) (.fork (leaf 4489725) (leaf 4227433))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 57432909)) (leaf 119311441764553)) (.fork (leaf 54532587) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53331750363153)) (leaf 4587977)) (.fork (leaf 623) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 46734412161093)) (leaf 841863303177095435342177665044)) (.fork (leaf 1188499817268455153417153937504) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 118209782145159)) (leaf 4588001)) (.fork (leaf 139103322218653) (leaf 4276553))) (.fork (.fork (.fork (leaf 4571561) (leaf 54843921)) (leaf 4506085)) (.fork (leaf 68727329169461) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 841863304062557166928214507588)) (leaf 45501833335)) (.fork (leaf 55528894341157) (leaf 53746059))) (.fork (.fork (.fork (leaf 4325695) (leaf 4366867)) (leaf 4440493)) (.fork (leaf 95111849844781) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 105014032031887)) (leaf 985462536780692576485103419406)) (.fork (leaf 120406926319643) (leaf 4456897))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 7129)) (leaf 136904835915977)) (.fork (leaf 141304358772929) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555259)) (leaf 58186665)) (.fork (.fork (leaf 120407060602907) (leaf 53975463)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 475054334761) (leaf 58219437)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 109411541508227)) (leaf 1084509830362490931464203714614)) (.fork (leaf 99515801968661) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4407775) (leaf 66524279119897)) (leaf 67626341195803)) (.fork (leaf 4432411) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 43891023967)) (leaf 4440531)) (.fork (leaf 812149115309177476872504115208) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 55450203) (leaf 48934106112023)) (leaf 91819355463811)) (.fork (leaf 53959077) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 14844950634499)) (leaf 454248047345)) (.fork (leaf 44535523123217) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 437468783299)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4309265) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140200686117023)) (leaf 68725718556749)) (.fork (.fork (leaf 47834058006599) (leaf 4473257)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 34636696870927)) (leaf 55056939)) (.fork (leaf 4260169) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4489645)) (leaf 45631544647683)) (.fork (leaf 50601672770) (leaf 4260185))) (.fork (.fork (.fork (leaf 4374827) (leaf 29139004465157)) (leaf 4407803)) (.fork (leaf 635) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 451026428647)) (leaf 123710025179351)) (.fork (leaf 4276505) (leaf 55777923))) (.fork (.fork (.fork (leaf 4456857) (leaf 1208304440598833875863278780520)) (leaf 53331750412365)) (.fork (leaf 58384761) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 53221707)) (leaf 4473241)) (.fork (leaf 99509359501333) (leaf 39192829977))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 54499815)) (leaf 141304358985919)) (.fork (leaf 114912724033613) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 67627683438643)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 54663675) (leaf 47832447000599)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4571575)) (leaf 131407143362735)) (.fork (leaf 68727597867061) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 1163730740281207899548793618518)) (leaf 53332555767885)) (.fork (leaf 1049843277800734667185862017064) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4538779) (leaf 4588033)) (leaf 46440415236)) (.fork (leaf 473846227747) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 78624276406403)) (leaf 139103322218701)) (.fork (leaf 113811198697607) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 35736342732825)) (leaf 119309428007063)) (.fork (leaf 30238247673863) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4358445)) (leaf 122608365592731)) (.fork (leaf 53823291506) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 51129505521691)) (leaf 673482905652448238364382052360)) (.fork (leaf 940910596906454227163330347068) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 48934106603545)) (leaf 4391267)) (.fork (leaf 105014032031895) (leaf 4473223))) (.fork (.fork (.fork (leaf 54696447) (leaf 137996964618331)) (leaf 4325755)) (.fork (leaf 140204578824383) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 97318390276241)) (leaf 130304007577645)) (.fork (leaf 4571549) (leaf 4227345))) (.fork (.fork (.fork (leaf 4391269) (leaf 58384705)) (leaf 767577834835439091427274276886)) (.fork (leaf 1267728283084202655529647472768) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 688339999733990172990103502854)) (leaf 1143928535060736335292688089166)) (.fork (leaf 57662313) (leaf 4555265))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 124806046703747)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4506001) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 16084304263614980227)) (leaf 58383297)) (.fork (leaf 4325697) (leaf 4424081))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 70926889590881)) (leaf 43488321625)) (.fork (leaf 1010224360840251973481320841240) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27dc56c8ad504d205f43688bda983f2ffc5378a6d14ce307c5368a6718260a4c5938b2b183a186a60fc9b316522cbc149861b0dce02e260ecbe70dce08ec60dc9951833161c4e74c1791de0faa60aca0f14da299c2128605006a3022609cbff069e02e43bc86e70b0e186c4e78b31182308ec5f34c0f8b96162c2158ab5073e0b7a606c9290c1e0a5a5f3c95d17ce28c451988d1096601fc2314be7979e224407a87b900fe234451b84b2981730145ff8c0b0a1e26542c3885301722f844e7823b00fe2f9c2598a6116560a4a5f3c6770a1e26542c380b910a62f9a605cbff180a214c28780b914ca29ac604c293180f2c9c30d4c058cee2ffe0fe8c03903a08ec4ae8c01180628cc51b8bfe9807300c15c8741103a0c6c11d89b300fe2bdc2594c0381ea118c4488bcf146223445778af1096626cc320831b0e81300651a8a3917ff27ac5e788d117fb1ee44484bfb952a26e25fcc2d3073e10aa5fbc4e10f812fd6212834f02121d844f785a501a624ec074888297e310945998b2d17e12fce44c85cb11f21f045f44bf1941e00d43028bef8c3629841494bed87d612ca5f5c16108d2191c2708be9874e2df40f84be78c362f8459889cf096608ec03f4be392aa2f8a5f2c63b17c71d7c2014be197c229845348293165226ca5f0c61b164e2cbc1498a6313652f7e20c8ad10ee12f765698ad717b710645d5877097b30b7c56988b5175a10625ebc1f1170a22d25eac98117a7243c5e8c9f706752f3e361859e979b1b4c29a4bcb867e14d25e4c8410a692f1e0bf8534978b17bc29a4bc384da14d25e0c76b0a692efe20a8534977b00ec29a4bbb938214d25dcc6990a692ede1138534976b14d41ee81b4976714d415281b4976314d43d181b4975f14d443c81b4975b14d429c81b4975714d41ba81b49753165c3134ba7841a189a5d2c7a10d7214d25d1c7a1105214d25d0c7a109da14d25cfc9c50f412e7618a87a09737204c3d04b9989961e825cbc6310f412e563d687a09727115c3d04b9181ca1e825c7c6fd0f412e363d0852b08992e2e3d081a908992e263d0861d08992e1e3d0829508992e163d0844108992e0e3d080d108992e063d089b508992dfe3d0830108992df63d0880708992dee29a81cd01b92de629a838701b92dde29a801901b92dd629a8a1701b92dce3d087a906e12dc63d0845306e12dbe3d080e306e12db63d0888106e12dae4ba862696d312743134b67917e189a5b2c58d0c4d2d8e38a862696c30ef43134b5f809a189a5aec3a10c4d2d6e313803905452d6631384bf05452d5e313814505452d56313822505452d4e313873105452d46313806905452d3e313894905452d361b880a50f412d2e1b8897f0f412d261b8865f0f412d1e1b882d10f412d1626f80dc9687057c06e4b4191ee037259fc5c901b92cf611f80dc96771d1c06e4b398872037259bc0dd135621d259ac0dd05ee21d2599c0dd095621d2598c0dd119a21d2597c0dd0b3221d2596c0dd041e21d2595c0dd079621d2594c0dd00aa21d2593c0dd13c621d2592c0dd0f5e0dc2591c0dd08b20dc2590c0dd01ce0dc258fc0dd110e0dc258ec6e50c4d2c6e1a68626963321443134b1786e2064406e4b1586e2248c06e4b1386e2180c06e4b1181e60dc2587c88f06e12c362a783709617006c1b84b0994320dc2583c6f306e12c161ad83709607217c1b84b0186e204c40004aff86e2231c0004afd86e2164c0004afb86e2081c0004af986e21c6c0004af786e20f140004af586e2013c0004af386e227740004af186e21acc0004aef86e20cac0004aed83de06d2575c3a503692ba618881b495cf0aac0da4ae58f4e06d2571c45103692b860da8a290a692b7e0da87030a692b761b481b495b706d449f853495b306d414d853495af06d4223853495ab06d44dd853495a706d4183853495a306d44058534959f06d440f844c959b06d426d844c959706d40ae844c959306d447a844c958f0fec1514ac5811a0a8a561c96b05452b06293844c957f18642264abd8522113255dc79308992ae6226859d0f412ade10b844c956b113412d87a0956706d40968874956306d44608874955f06d42c78874955b06d41018874955728341514aa98baa0a8a553c74f05452a961fc82a295470a8c036862695430a8c4a58626953f18ac1514a9d85460a9c3134a9b854614ec3134a99854606e43134a9785460ddc3134a95854603543134a93884e0a8a548c51b10e92a3e0cc8874951b24bc43a4a8b851221d2544c78d10e92a1e21a8874950b030c43a4a83934a21d2540c68510e929fe4ef887494fb1ad443a4a7b865a21d253cc8750eaa037253bc8750116037253ac87512d20372539c64f10e929c643a87c901b929be43a810301b929b643a855d01b929ae43a839101b929a643a802301b9299e43a8a0101b9299643a834301b9298e43a884301b9298643a850301b9297e43a84af0001297643a81370001296e43a88cf000129660a882a294af23a41514a558b760a8a529c2350545294639c82a2949f0f8c1514a4d800218dc43a4a4b89c60002524c1630001291e47d8000948b17340004a4384860002520c74b000128fe00088ad06e128f6000857506e128ee000880d06e128e600088db06e128de00085ad06e128d600083db06e128ce000806706e128c6000894706e1) (ReplayFast.packedGroup 6 0x2c945b98b790375367607e89329b3724ec6ccc76101a616944f74d978f8214825ecc20102562f642154d9583d22d726bfc07313c235fc39a4d938776162c5ec87809b232e8c1c44d8f80ee0e046c6c6211b1726dc10f86c9080e34826c4c9eb11a12f5e5ec842b04022f5c16f84e10f822ad41d38b7f1169361e685847d0ec227bc2d280d3127603a439b81f50afa16e422d87b106ce14bc3cb8443101204fc1eb806302f217944bd82cd006a1b9c2128995024e161c5f088ef180226cc4e7823b1a9a0aba6c2c14b00e2240c20e8d83914621226c0c519036d35fe3ee82f49afb34dc37b4d7b993206c26bcc73b027a044a6bbc2591aeb220c0e087b110dd35b66b68a3111a2118c605847d0ec227bc2d280d3127603a44414d7395be0f7a6b8cc9b17062e041b086f705e6268c3fa857719162c4c58b8b5c98272ffc60986e713662cbc30d4d6f8a662c1c14f4a8382e62a0c12b4d6d979e224407a8c0b08fa1d844f785a501a624ec07488829ad730144d94d69932a143c23e8d678ec2220c4f780e90b4a24ec0694d65946628c444180e91276034c2d289ef0ec211f46058c2b08c6170c46886411ac72bbc2594d618b0e1de41494d5f84c235764f785a501a6356e49d8d5981d2220a697cd2f145d355e67982ad118a324c0a44d55987e295c62585291875354e5548cd507da095a6a8c379027a234a5f6ccbf10e5300651d8bed18012f861a786a5076a161c4ca87790dce2f826a1cce316c6350a6a7c5eb10e5353657a8afb17cd352e49681c49a772c6c1828d491a7624e26a4cb1b1752117c18287ee9a8f0dac5174d458fba265a6a1c17510d135060e9889713461ca427a4d3f871e102269ec92d06f134ee4cb87dd144d34e628c85449a6f1f740f64d3583da1f742984d338e52234c4d1892d112e0de40e98ca70c2d34c63438d2f86d60042696c37f0936002a695ca2f1a530dac5104c1795fe2bec4d98a3b14d230042598c1707d62f8447786e71a4a1a92693c03f0e6e0eb41578af515f62c045f381a5047630ac23e876113de1694069893b01d2220a60dca6114c6186c4d986e7183534964ca85869a4704241a78bff0ef2143c373858708fa186c0d28a6915e626cc5f38c05939e08ea690c56b1a42229c0c98c049a4330ac0d2823b1a3f2bcc57c8be69a3b2e045c38d1b874e07c447c80fc97b322d45d68bb117b234343b88ad115ae34625ecc6eb090609a42f682d3073e2f6268cc41905be2f4468bc2d3073d345668687709a2709a4169839f08560eec2c5899b116a28445d68d11890617b420c4d0f83ea02cc42488a30eba27944d685210b963084234835d08760f342ee84750db61dcc08e82ae9a1b27dc3684bd197a205f25e9cbd3014d342e4298c0497ff02e45ff4c03917a300a684c6c3120d341e04c89789a0b19641654d038f9e11da680c56703c533fe1cd803099fb282c3704cfb8696213a67cc50d031933de49085fe99eb09d43bb4cf3884202da678c98d0ce133be17287ea99db12440904ceb875e0102674c9cb0d3d339e18b881699cb13440a94ce391d616f2670c2370e79337e1f3807a99bb03b44464cdb8a96072a66cca150ddd335e1ab885a99ab24a43074cd385061e1a5f1c51117c533460ca8be2999f249c5f14ccd8c122f8a665c27d17c533263bf8be2998f2f8c2008626998b2f8c04a862696d72dac5f14cc38ac62f8a660c1df17c532fe1cb8be2997b00b45f14cbb940e2f8a65cc6dd17c532de1a48be2996b21345f14cb38a162f8a658c18917c532be1598be297cb2f8c3d98be4995b2f8c0758be499572f8c2a48be499532f8c0e48be4994f2f8c1c18be4994b2f8c0098be499472f8c5098be499432f8c3768be4993f2f8c1aa8be4993b2f8c42c8be499372f8c3b2862699332f8c2068626992f1b0c03a4c9592a22f8a649c63317c532461588be2991f1b0c2c24c8d8d860eca645c6c3094a0dc2644c70d17c9321e1db8be4990b011c5f24c8393a62f92640c6a917c931fe18f8be498fb2f9401982a295572aac5f24c7b97ca1b8c1514c79931e2f9263bc67317c931d61738be498e71fb45f24c7189262f92637c12317c931b62c08be498d707e45f24c6987622f92633cbe30de22f92632cbe306b22f92631c85d17c931865f2851717c5317e5f2892b17c531765f2861117c5316e5f2828517c531665f2878917c5315e5f1843117c931565f280bf17c5314e5f289a117c531465f282ef17c5313e5f289db17c531365f282770545312e5f2877b05452a4e5498be498932f941478be2988f10f45f24c4581962f92621c9af17c931063458be4987f0bec5f24c3d8ffe2f9261dc6c303ad30e633785070ac21d7412a88a302962124462841d00e130de5fa8126986b1f9c1574c3397c6206c1cb886d0ca630c60088c2f86d613ba5eacbd517a227dc01b857305a60b7c134817d0da22f7260bc34f15fe2bec57a8c130ef226cc2c38a3b18021a9460b84b2985730145ff850f10a6265405c8587139e2f82616cb8b116a1a242908c21170e2e042c5842b185a2f444fb8bd5170e09a40be8c1d0da20c4c5ee843b05be0d742b9846904fe04ac6154c2d85a600dc1cf827f05be04ac55a8bf7874e2fdc0f84c2b89c207c2610c899170e3082614c1d51712309e12081f0984b2e24611c899184323e40f84c1d97a2)) (q (ReplayFast.packedGroup 6 0x30946b681a49d5303d4231889111a228c45e74ea7815a128c2b88e789d4b2ad4611cddb17f23452711cb011712388c157835d023a1dcc36d84750bba0f34344843b0a420c4c6cf8c229d472f745ec4ea18e8a0f3a74fc1f511ce35b40d28b011d120abc74ec57d04653a6e55c8cdd189627c40a0898311361be461d8c6110d53a663d882cd1d2f14bc6d1cda30bc92c2667489e1161216525ebc4190ee220f45eb4c09869e26543bc86e71811301e2878d0b17fe3022609cc1308fa0a4c6858c069d2b2dac67188689d272dc45b68ba90c7a1fba68bcadb183a345c16f4e9183ea16e2747caf51ada0692746cb0118520abc49983ad05f219bc35e85070126158260ccb6b19c624d260dcb37166a2ccc596834f17c2306c477829318021de460c89b29d172ecc5d78bdf84d22f446868bde9b3703a46cd4e899b1a220a743cda10dfd3a1624d837e9d072d2c5a48af316562c9c3a682450d8e334c27b4c1397fe143c084847d17c206944778af315f22bf46008d2314ee304a740c05b0cb6091273fca510c8620b273ecd2f10e539ee40d8bec9cf3112c65489409cef338c63d8a871522168273aca931496169a739ccdd103639b2737cce318f639ba738c7df0c5a0452737c89318e21682736cc9910e639ae6978c0c9cd339746988c0c9a970de46a58c0c9abf33cc5b98b6d1b5627b46af81ec9ccf239c3d54e6584d21982731c1851076250a730c4691c0e2e140f84e5f96d6185c09c88689cbb2db45b7820a9cb7235c6a84e59998e117c5d488b09caf0bcc5128b8e9cab05e44bd4e5399c62dac4344db786d621c261ac3131b8608440b882c9005217ec45c8c350ee630b46db4bf997562ec420c8bf905bd33ae5198cea9ca30f3c3a282fe9c9f0e3c1904e4d96c205d47124e4b88fa342c30d4d799af232ba724cc2f1441391e4628c9306da1c1c001837305e6268c143892d01be07b441580c51b5602441058cf103022c926fbc0270c5e27825f5cab517d5303e6078df69aa3338c5b584e708be3542722ce0d15a2376a721cb65165e2cc40ba8e2506c2288417984330fea28bc64585eb17d9383e0c28e0e9b3f2ed445a858b1b3e10aa5f4cad317d137262218dc906c539061c780b49b3f2ecc6cf4e3f992623143294d9f9b3e2b44569877105be34346e9c39f04d20b4a6cfcdd31b3d38f64628dae9c77321c5154c27984e075271bcaef15f638da71ccaf115fe38de7028d6c9c6b120c20785ed107a2f7a68ecb8b116a2e1c0ea86eb0856162c68e4e338fe625c268ecd1d05be28440f8899b1c631c4c1204e2f8eba0412716c1f511ce08cc6b6857d15ea0aba5f9cbf30a4138ae16a800915b938a644c85209c4b2dac7124e2797462e942e74e2599c621a2706cbd908560eec2c5899b116a383416f4d7f8c5e35fa711cb8908d2381c0f84e2199e628aa6f9c89918461d245c28df29c3f284405d4e1d8a3206f270dc4cf0f55386661085209a07340c3b14e178bba1f2c1164dcf9b9e22d26a8c4f51aa2185a70ac8830f6214ba709c0ad08322f443304d7f99961b646bf4e118e7632ba707c2db00a138365088bb11c17120c3b88e09907a103a5ecc4ff04d20b4c1cf82de9bef11a46df85cb074e2dfc6fb4deb99e637aa6c6c5471b19362e0d68d8a9b83370400e4bd597aa182a690c2611a412fae5ec8bea9b87370c1464dbf9b7e191a703cbd909c1305e16f87e5073e1e0268dcb831712346a5edc4ff17b537be6f788aa9a3b2ad468e4da79336284416f4d5d83ea16e422d83670f2e20241eb84f91aba369c16687370b0e15f41578d4d180a305a702c2af1c0715f439b4e01998e2ea466888b11aae0b5c6ffc36b0af137f64158dfb8936000a6fcca9514c2334c5198a31083e26e442585b30f3137de16f88b5073e373a6facde31b5d37ce38988b497ef2f645c18b8917ed37c6424841c9bdf1dc46f6c83d0ecd37ae5648acd000937a60628de7827a0dca6f2c9330a0e0be42b086bd0125378e6788b249abb35746904d1386d61a1a6e9cad7175e2ecc5da84190ee2374c45a4be98ffa24cc55a8be915ae344c29089ad06262ebc5d98bb508321dc445a883d0e262f5e3b3899b1156215a5f4c1d50e92090407e8be89a272f7424186eb085613fc55a8bf31a26162c5eb4bdd89fe103c2f6883d17b937862418bdb881e17b441e8bda9bbf275c12081f09bbb0a1c3314d7f993635fa675cceb0e3d376e68982de9bb31e043f24dd7859a1b9a6cfcd9f05bd357e3ee87289b631b6c6d84d699a4235a46018d5f0f29375614389a69ba734342c585ed0856120c3754dd18e261d226e7c42b0b15356e690826113de16946ad80d29ab3356449d4dcd998e22c26afcbed1abe0d8a5f6cc9917d9364e5ea860b1b25372e166813f00c617926e4c13f00c624226e3c9ad13c9371667a81ea9b8728746e0c2c11b7f05845eccbd917aa09fa6d7c0b3109236bc4514dbd99fe17ca6ddc6db0ee536e6212834f059a36966d285e49b6f1b6c1e68db58bba11d26d9cc2310ca00f26d8c27300e12f4e1cf8bd3015936be2ee890308ea052c36d8dab04e60ab40384dad8a321aea6d5c9c317ca1a6a6d4c7971011369e4ca850f08fa24246d2c063110604fc3d8852f0885368e221813f00c536861c781649b3f2ebc5da841917f322d45e88bf90b1535766ae8260964b) (ReplayFast.packedGroup 6 0x2e1c613871315ae0b7c1cf87810fc930963dd890b005d361e5938b0115aa10647478737007e19bc283856101261af456c88830ee2361c68689330bda120c68e4d87965a2cac59487fd05f22794189875d14da0694451861b109202cc6c34eab99e62dcc5b6812f199a2042607cb19165a2cac5948c9919aa3984607841313f221b437f8a2705e6268c3fa85af0aee322c5ae8b8b17762eda607ccdd193239b44398e7d0e0e244c4d1857711e62d72730c7d10bd639f25f5c46917d6398460788b49cfb337464c8cd51cfa21b25f7c63506cd2a7661f8a9d15b6312c61d855705aa200c55b4d0b95b62b6456a8c229a47341c3a94bff97fe0a4a6b4ccd904a538de55c8c4b18b238da6aecaf5055e15f439b8cd915e606946ae8d6911da0d8a608c109069e10940938b3718222bcc0d28b37166a2ccc596847d1a46342c5f74c1198363042711cb01055e388c08e8ad515b21dcc7558c251d4a2fda755ceab0db5362e0748d8a964b33c443d8b2497b329d41044eb58eb6329c4b84e0d939e170a5f4c2f516113b1e5d88ec701662124451875d13ca1ff449981d5010a2fa416f88b50096383475a8483142202ec3f24e0d9d8e02cc42488a30eba27945f48ae11c1a2f645d98313135a14846f987810fc938de4358c57037e30ec28082c297d32b6c5f44e3993061ccc54f4e2d8b5212e2763c8831d8e06946c684ff04d22d845af8b6315422ecc5d88ae11c5a357471c8e371b261eac1b18d870906198463d8c6f17ba3a8c75a8bdb062622d47068db9147a2bd44f582af0afa1cdc6b280e90d1e24ec6c58a4f01a616944f7876108fa30a475689eb149e220c6c683e11a4e28cc6378a9318f62a845618ea711aa050416a8983088a1ccc5fd8a9e9d5b3ab4603861b14ea310c2028e9f0b42017c5718ae70606082448887f69b7335b439b803f0afa19bc1578507170e158404986bd05f224cc61387130f021f926c9c88303ea16e43d8852f088604fc03185e517660b346c98b611106363471687ab16be35741b18c6f18f638e471b8d8703ea16e46dc812716c62a8451e8af513d60abc519857d0e6e3594074868f1276362c52780d30b4a27bc3b0847d1852343c4418d8d07c2349c33785070ac2024c35e8bb317622ad445a82df1422304c5d888b5110636341f08d270cde141c2b080930d7a2ecc533831305f224cc0ea8085009602ec3f24c13982629b418982f912660754042804b01761f92687cead180e186c62184051d3e168402f8ae311aa12e416a84110a1201644168d0f04ad364e6b68c1f0e6e0c4c01f857d0cde0abc283856101261af417c8d1d12653a9e33785070ac2024c35e82f912662ec445a8a9316be2a844f885a719fe19a416e8cdb0fca02b43c082c71be61c4c2908c27135a06742b889e50eba228c424841d00e23a9c16d870502320a1c3364d0f923a107a571ca4f14662a4c5af8b63154227c42d38ae308220d1c02c882d04ae247420f4ae399b603fc04f8385025230ec2b6800d01de318c5648c6715c602840ff4e9f949e2a4c5b18aa1096a0bfc4c1826b11360f3c61d8a1b04ad3ab64f58a4f147a31bc5498c7b16c22d7c5b18aa11d5a27ac5278a3d18de2a4c5af8b6315422a340f2882d03821afc02c833905aa104432e84b90ada169a756c5a10276201417f82d5082209ac32e84d3100612e41e785a7105a2adc66d8a8915962b3c2b68ec199be16fa614c46507da301a763cec715e630a45b0872f028612f44df8ec11d5a1eac5d98ebf06263a7c059884911461d744f28d0f1b261f92756cb6315fa2be45798be71d5a1a3c11d8b6116be2a8463d8bd11106356c074836312762a4c63780d30b4a27bc3b0810917c223bc60089b3139e161c75d8eb91d5e2b942d085a714a620b412b8a9f14862a3448e87251bf230225e8cbb315e63afc1898bb1116a2c041578bab08322f4416987e51b263a241f083ad1d1a19bc38985070f0215841cf809305be1af455a82f91a3624ca614cb01055e2ecc5d887370afa02cc42488a30eba27943fe89331852307458082af0e6e15f4059884911461d744f289ad0a4230946c987e4983b0c4c56d8c1d05be0b4c1cf87810fc93b0676085b91766049c44187b10a5e110c09f80630bca1f4c60a8313024e2c041578bf50e6e15f4059884911461d744f289ad0a4230946c987e49d8f3b1c5d888b51bca2f645d98313110636341f08e8d1d861c4a763cde505be2c041578af317623afc75a8737090615f450880b31336212461488a312661d74762c7fd13c93b0e3c087e49bcb2c041578bb317622ad456d8bdd116a0c4c44184831b1a1bac1f0842b075a162c3378d1b1bc93b0658082af1c46047456a8adb0ee62fe436d8c251d553afe60f88831b36042275ec75d11453aee63d8c6f00be3ae623283ed18112f4e5e982de9d6f1b0c0fd4d8381661d746c14c2998521c4c45a4e998d120f342ee84750db61dcc5d98a3d055e04740d285b91ada1cdc2be80b31092228c3ae89e5135a0c4c60f8e9911053ad656a8ad917b53ace2458c570ccd39ee66e8e7a9d631e043f24eaf94ca29ac60481090ec227bc2d280d3127603a44414ead8086135c0ac8c01076a26ca610c5cb08d20d74064821102e20b2401485fb11721f9c3b982af0db63084755c4750a42177434483cc9a1f26b4687852111ce))) (q (q (ReplayFast.packedGroup 6 0x200c55b4a738cca09345394fa58cca26127d1c66506a13e8633288ca9f3f19943354f9d8cca14227cdc6650f353e66332865c9f2f19944d44f958b660bf455b4f938b66005c6314f918b6617645394bd98b6623245ec4f8f8b66226c61d4f8d8f2a109424c4f8b8f2a26546014ea993661a3c1da81589c1b26cc3478e0d1d513e263ee88dd176d3e1e3ee800f171d3e163ee8953195d3e0e3ee857716b93e063ee828b16713dfe3ee868319153df63ee844e9ef71c246b94f7981c22b727bbc53f15b93dd621f8ab69ee70c2c6314f7184522a7a7b7c4bd153d3db60998bd89ed7129c5ec4f698fee2f627b3c5ab17b13d9647e8a729ec705a45394f6189d629ca7afc7c318753d762ab8c3a9eb7019461d4f59828e2eda7abc30d176d3d562608bb69ea702bc08c4f51910a2e3a7a7c3e5195d3d364578b5c9e970ee47894f4980923c4a7a3c19f16713d164988b389e87184c6454f4190ae266a79fc9d70e913cf60ea89329e7721240594f39911214ba79bc109069d3cd621281269a4327bc6904bcf89ae2f3a799c8ef179f0fac5e74e9b99aa1a1c21980110a5935e66798d79029139a66748e689c6f38dc74d4e5b99fa396a6a8ccfd1aa134ee66a8d3a9d2f337474b4c2599fa30926afccfd1abd37de6748df69c6733647194c1b9906306a6bfcce915722e9c6bf4e7199b239c273fccd51cfd2a0e66a8a829e63337c63881e50a4616fa71fccd91c7d38ee6798e3a9e5f33cc0024f2d99fa0cda795cced08fd3ca667687d49e4f33644c44f2599fe11ca791ccd50a593c8666a89389e3f335430f4f1d99aa21b278dccff0ca13c6667b85d09e2f33dc1234f1599be047a789ca7710453c4666a882c9e1f337c2bf4f0d99b21f7a785cd0509f93c2667984c29e0f33140e94f059a0a1e72781ccf310213c0667981489dff33cc1874efd99fa1b1277dccfd10653be666c83fe9def33640484ef599fa13d2779ccfd13d933d667a889e9de333a41e34eef99d22782776cce904153bae67480509dd333643294ee799d2165251eca3d08c13b9668289f29dc72d3405e4ee199be055276fccff0a093b7667f88449db734143124ed99a0a036276bccfd14113b5666c81149da7336416c4ed199fa0782767ccfd0ac93b3667e83989d9734143664ec999d2023a761cce907f93796674896c97eb33a41274c159a0e0efa60ecd071185346e67e86de9d1b33f40174df999aa095a75ccce90ead3aee55c886a97c333544824d5b99aa13c25e8ccd50bbd304e66a81729a1f33b43034ae399da249274fcced04f5301e676877c97f7326c0394ea799d21c72561ccd50355393e57089fc97e331ec5f84e4d94ee133465d840502ea39344118e4f06c12f7e5b58bde9ceb337473a4c1996d230625eccaab17b1389665d8e249cbb33a472e4e5f99c6397a5f6ccdd17d936ae6798daa9cf3341473c4c7d99b23ad264bcb1f192d30ee6258c3a9ae731f46b94eb399b23aca693ccf310ee318429b4d4396d6350a73dcb671cf53ab665d8e4c97ef2fdc1e84c2999d2102c0d3896c9acb33cc5568ab106ca311c29b4db996d632ec5ef4e97952631d44f84ddd8296240c4514e5995be2dc45b68d491cb237742144dcb893617a260dccf3126e11b45154bf199c6017c12e85a09d57324c7554c099802161c5808c09059a0692701ccdf0fd1305e66f848e9b37366c39b888303ea15f42dc8c171c062fc43d8823b024e14bc60d84431b9606926a7cc9919ba08e46a74d299a5221c25f8c88317e21ec474b87d2983f0dac3ba4e8b84920b1c6c34d638992228c390875c9b1303dc0808114946f322c1c787f49d53190415c84631d5228dc5198d889d53358c7544e558f2e20241eb8e5497d705c41088dc39b8603241ae8beb05a63a2c2348c1f0b9536366c6888297fb0d7421d4d9b9106366c6084bdb97b62e141918bfd07e207c25edcbdb0d5622d25edc96317f92f7635e8d8f812630d62b08e898a0e19bc6b6cd6d07c23a22610c14f185730ac6108d0b1869307e68583129857367c6104bfd871618545fe81350d7a024c2b085070cde30ac5798d6d07c2071c49d80d30b4a27bc3b08109183d2ff609a86bd01261584283866f1ada0f840e3893b01a616944f7876118220c4c09a86bd01261584283866f007e1cdc5fe8d8f05c6061c0ee8973095a0cca6c7c9c91b1d30ae0d28d6d07c2071c49d80d30b4a27bc3b0847d185608ec70188831b1a0eb41f04d6d807e1cdc1d68bfc947f28fc39b857d15fe0aba51fca3f15e235b251fcafd03492ff674782ae9d471bac75184829c0735341574c05980a380c5fe4c0595f60aba5fecbfd15de35b25fecaf903492f3e5fe8bce9d5f364c75785869b27364c6028a3f146637ca6c9ca3b17ee26ca6f9c9eb17cd305e58082ae9d1f2c047474bf797ee305c06e88ff06e1305e60b8875108e037260bc00112320dc25fbcbf7182e00042fa8370982f21d41a280dc97ef03740b583709aab1db44c1889b1aa93436682829c9803353411d8aff15f61a944e788ef180226ca605caf51d52302c580847d0349309e67f896e9a3b0aec55483d3152230925efcce30c2d361e5808e8f0e6e00fc33785070ac2024c35e8b2d1b0e0c4c17c8b8b116a2f7c16989331a3a120c5c38c270e2634345fb87709a1b34342f6841915a6305a5fbcb8b116a) (ReplayFast.packedGroup 6 0x3672862d08715b6369a851d0a3141e29bc5368a67218a430c85250c5a03629b453390bea1873e3480a8b27201543065f1806f0a9a3c0284ccaad155e3b443858ecea17f3e2c6018b271bad425e5378a6d212e42fc5338b2717fe2cbc5379019212e426285fd0a51c9542f60fa8e050b7242ee6d2908ca173324477450b7980242947c350b59bb2374c854d0a91a3142ce5338bff214629bc536900b1ac230048528dbb1bae16e46d250b1a14629b48058f8b1f1a375c600909f9b4636ec84f50af963e2c846b450ad95b22b54855ce651c2642a65d58d14a14f11c45e98dd8a14b2bf484c4af7985638546d18a6d14ce349484b8d991ab2399c711908ba116375a706ce0d15ee1a3c352815895ef2bc457b8be6a1472fbc3e98e551b464286711909f8b72385284ec47b099a3c746188d68a13732445b38b1d17da39cc38385c720d942666b58d1ea12f34945368a671e6e4256844900ca12732e4814505b9316416a848ccb916be099c12c908fa05234ac74a508d94da299c604508ba03642265938d609a1329c45378bf70e4a0864684508795b22b5427f8de0a10b42145378a6d14ce406c6eb8b31165e2c9c6f98d611ad542165378a671a4a2ffc841cb2b165235ac6f950818fa629b48058f3514de38347548d251a3e375a723cce919e6391a6a0ca75198a350268ecce319fa3472699cce316d634ca684c9eb00ba3422619cb6719b230ca728c5c519aa2aa47378e51105939b65b38cdd1cd9390e66e8cb91c853cce02e84b311a226cc1da8f32979f017425988d10d1e010c5e74e7396ce32fc7394e0f89aa33a47074d5394a2354a83fca950e8a188c4dc507d989e16a438b86b09b9b2b7c09e89871b9941ee54a80cf035e26e283cca9512ee24f44dc4f0794ea150415f8f06a0ef0e3c2168ee2a0eb2a543328445137141ce62785b307821ac2838cadf0fba121c6e6506f8fba1e0c771506d94ea1f7444b8f069d7731340d98ebaa0d72a5414c89b8a0d32b7c0548dcca0cf2b7c3318dcca0cb29d42aa8f06a0c729d43df8f06a0c329d407d8f06a0bf29d42338f069d6b336439f84cd1d69398e64c8cdd09aa398a700cadf0c7a380282ecb2119ae0b8282dcb2119ae046a82ccd010ff5415e5498cdd07b141565498cdd0e59414e5498cdd13e141465268cd3083d413e5268cd30bf94136673857aa0972ab467c8514a093339c1d4504799c2026a52dccd714b621fa822cc7b19c61c9a821cc7b19c6017a820cc7b19c60f4a81fca9319ba27c281eca9319ba169a81dcc7b19c6086a81ccc7b19c6168281bccdb0ad933c66788b790a7940d66718b6b0a4940ce6718b6b126940c66708214a05f338c5b581a29b2334046c8502d99f62ddc300502b99a62c5427b5029993233744394d7b99ba35ea6b7ccdd193235ba813ccdd19320a7a812ccdd193214ca52fccf114be26f264bcc4906d608c464b502380ba12cc46886a51e6533ae5598cea97f72ae409e88e517f5408655c849b0b6e2fea80fcab90fba1cd45fd501d957205345fd4c219106070461086350e01362e4418d8b03812fbe4418c2117dd36a61b18da907ae13e2690c3631a42034c2d24dd7834a375c30d4e4b9c96069272ace550349406e0d282cd069d40660d2847d0a1d405e0e0888910dd405614987950c0a1262601c2930f2a1de46014bdb852618140934ded85be106405687711bda2f6c087851297b71fc45ed4e1f85be387c3f2501385be1f945ed83530cf5374e6e982dea0230b7c1a982ec97fb0e9c01e87c110c936fe1d383131b7e2ff2807c3a7007a36fc37a4d979b2e0e9a6cecd9d074d363e18984c91b1e26b402b4dc1862600f46e0843a9b1b0c4c2348bfc9b8f371c1894bdd97ba0be41894e89829608b47448903020930d661a825502952fae5f58655045938be1168e2f1d113a7615787ab1d3a36326ddc2af1b760472806c61b02121b9a805c0350c35402620c80ad0bda1f626f7cdef0831382605687711c121f62732ce650159370e6e1859b0991401e39084c89be301c46f88d6c9c6322d471881f097ab22d43f28bd50b1537466e888b4a00b22d40258084a00723e40f84e079c0e07c2800c03d08d21bd270dc03d11322192615cc2b1c352ade3a289b1156d2a7e3a285b1153d30ee3a2846b18753ffe2d4868d156d318e2d4838518c53ff62d480ff18753fee2d480249ff316a44ec4ff78b521ada7fac5a904dd3fce2d4822a976f04f44078bb6971f04f42a18b8e9c2304f47084b5d827a12145ae4ff1827a19fa7f7c13d14593fb609e86ac9fd7126c0e18b8e9fd3126c0888b5c947b126c4ad8a3c9917126c3c58c8a9fcf126c07c4fe58936176a7f1c49b06493f8624d872a9fbf126c2114fdd893610a27edc36b06fa2e3a657c36b00f232ba7ecc36b0c7e28f27ebc36b0182322a7eac36b04a13f4e1b587a49fa30dac1384fcf819e0b0c61d4fcd819e1a4a7e5c0cf04253f26067802a95bb25dc43e8adc9f8f25dc0668ab69f8b25dc46f8a9e9ae725dc2628d729f8725dc1c94fc192ee1a427dfc97706053ef62a087db16b93c4e2a087111e253eee2a0819719153ee62a0891e9c9f0e3c00f8e4e9f6f0e3c2d78bb69f6b0e3c1908f1296730e3c3c88b389f670e3c3db8a3c9f630e3c0e84faf871e063a7d6c38f01bd3eae1c784b09f530e3c20d4fa78cca)) (q (ReplayFast.packedGroup 6 0x3004580901b1f1a31c4604908d239a2a4482190451dae2a6c23c8a8b020e195c3e68e2b1fea19f48db8d72a39b04ec7e086571dae346c31c867d1c552a466008b01203630247c68a9118e241128e5cc431ecd47268c08dd8a38f31143c28f66a38b33340898fef1db1470e24f8e20a37f2cb48df51ad8e5e088c8d6517d9ef241ec7b74af798022c0484690ff165a371a615ce8f180230ac7338af703ea3cec75e8dc7165a45f28d1d195234638528e0d193141e2c0479a8bdb20362cb45938da3201646fe53691a4a37b31d476a51bb987a45aa8dcd0351a5645128dbcc611da546d661f91b394ae453a8d8c1a11d6546be5d48d18a35b2f445448eb2a357068410c51a9988244228d3cb33234b371c70a91a39d7a16e479d81f4a343042c717517199f215347b38c451869459e5808f351c2a459a748c18b1e7607d42dc8e911d4626fc70a8da322e13a468a98dd9229145c66718cf718022c0480d8f8d18e204048b89042a2e743648b991951d7a3a428cfc9bf0e5e2aa45298f11151a463c81c8a5f233b315c7ad519b9f82299c61e8c7117b2410c5f88ae715b9466677b919797ca3b628cacd0b1b3e371a8c9cb0117de39528c8cf3b1b8e3af28c7ca4d15fe2bd453481f71e652f465e88a991ab546368a9914917163a8c8628dcf1c2a38642dc81f51e763af46e38baf176638d2528ca511bf1462e3069186a31310bc6438f7aa30f30f452c8f66a30b2b1c7bd5183a0862a9470a8dc8a3032ecc5d7917f9ba645de8bb8d18a17730046928b0122f545f68be8b332176371a8becc011a4a2c0470a8da322f7375c53090fea2f3384c732917795a234528b7ca0f202a3e34752ca61201545ae52c899d1ecd44162ad8341185b3454688517598022c045c5901b18123e348ba908d185a0f346da8cf71d1e2e2c0808967011244148b891211b6238640fa8dcf1cce3a8c638916b137e25147529044a20b454c8a48e8f18162dcc5b6910517162f52882ce1921b2371c8ac91211b4e3af46d58f3b116607d46ea85b91cce3854638910522de33fc74b8dc91142399485384ff137e410a8bacbd522a945c65c5917117aa38628b8d08d1d1e302c5b78b7316da371c8ac8ebd1b563cec45981f51baa16e47338e15154a372425d9170a2e72e1c5c0915ea2e31a8c776516f96de2db477884971dcd44160a18e2d1bc22014821516d94a62a0a62aca6b14a62aa463d8c5514d629a45298aa918f62a3454781f72082086409d82ff1f82312c83a8a9f0cae45b262acbe10d7e1c8c4f38fcb1f82025c68ed0431a3a31544b09104a2db25847464de189fe156c1a08de09d4b45ac70c8b87170211e45488e8d0cfa3a928b5ce19170e2e042ad83411d4b3a947038d96a2d32cb45c58ea31b9e385470c8d838b72371c6c181f4a2cf368c80d4d4d95fe353457a8bcf9d5228d451c8a3b179d459600690e0a2c730fc8a75161a03638546d14d2996c232f4454864d1a1a34a4897515f956a45767038d96a2b72e1c86a4e919e763a4470a5159985a0f347478c351bba432e8658dc6a1b3454c5c38b8121b1455e2e98d86a2ab454c5c390031c35454e7478ec517ba3af4865515196e62db46688f08a29f14a47ad5077989e41da8a6d06d144e3c728a5cc99198a2c6c40d906d20be426c5138fe90ed23c728a4cf3d170e2e2c71851479e4e3fd4402514584ce40928a1cba700de40828a0cc7520ad44fe5988b2f1efd44f65be8d96a277310478651399a16172a89bc67d0ab63dea89accc1204944ce78390fea263196c78e512f89e640d2896cb2b1652322a841cf8d2106300a895c90d204944a65338a6d1bae2ffa5e2cbc117923cb25e6cbcd178a3cb2893cb331f6d3b8e627836b05023b8a844cb5d0389449679b9125214a34947c6900d12be4222892d0191c963e2c593895f17fd448e11c88ed1f1a3832890cdf11d7a1a246e383cd1b36447e6da8db094bf293c50d8a829f3738847978f1708920c9c7cd8a5e9e2f388479784491e2d44766179060a237375c5ff51198a9a235c1568eed1b561f846f14d85a032392c5938bfe9adb35b400685291b0930e661c8d6ca22f1a740bd88ed197e2d7c889833517da327c1b691159c82380a889cb5f0bd632fc47690291bfa35a285fd01b217d4446637903ca21f369c6e8510d9d7a38bc08b8df0a21718e4766510998e23b52883cc6f2079441683a80831c71440e5a48af313261c1c814902505d2323a880cb1d20d93ce66928f391b4643fc5938dd6a1ff406c6b050fd958e38aa84acf371a4a11941f69094a1f73cec87c90e11bb943e679d800d1bb943ae80d90eaa1ef2d7c87accc11add43ce725901914c22ffa875cc0321d63e2a878cb631982353a877cf35141e402c5308bdaa1db28d451c89eb204543ae5308dd697bb3b145ee8ebd21d33cec6cd50e78c1a35ca872cd591a41438e6448ebaa1c3295c6238f5a9c9f393c1ea8efaa1bf027479050dd969a2d240868c169c6b13fc71a50db97122e0c86ccab521af400c6ce50d59c0e4002869cf3721a335646cc50a595e6364c8528a351472408a867ce1b1712400a5fccb8d17f2373c0108bd2a19b3cf45c48b8d1c613afe5798ec517ba3af475f90cb9e7642f2864cc91164e416e6b4905b217133d63f08cf4a18f431456d8ad915aa3cfc6e89011175a2ec46f750c39ba2) (ReplayFast.packedGroup 6 0x47bc85d8b3322b2406c0e791871f1a469479a908d112a33bc69d9171040a35346af810b024a432a873d0e71ed1469659991a49d9b454c8a48ecd1e562e2c8e6922922d22f548aa5229a3de3cac8e68b3317b61cbc6158d4d14a62aa46fc4ecd9d463762643c785188a2f6262fcc5f1f8945a68f79153229234ec6c18dd8a34b42348d24d3b860a2c6c8f78c0116022e2c5b88b6d1b46423487f8b630cb629648b88d3b1e421bfc5138d391b42449c6a284b700b61fbc5e28b55010d488e5b78b6d2445360e68b91ce9a5f34bc814516787ea3a3a5edd193141e2f6c8b38a671b0547368a991491e5647bc34483cd1b6a42cc85d8da3239e3762528cd4d155229428b8cb751b8e45c290ec8671b1d3cae795921d23de30ac5c591cd22d22f5486c5169a2a645248b491532292341c6ec8945137e47bc53a91c11216353458c840b1d1e20846778b27165a345c6438ecd1b8e473c9148ebd1b463a4454851699d4637628e6cb8b239a2f5486c51cda2a645248e6916923de30ac90e8f2b22a645246838b271d9a37628e6cea31bb13b364df91ef180234945808d171ba62f4c8e7920318e6368c68c90451bae2eac76651f9958e44da8b4d1ef185648747959169163233f46838a7522a645246ec8d1723f2321c8e79229239945a68b48f2ba43a47bc6158b8b1e56467c7458bd522a9467e79591ef14ea47045c58d4d233e2aa46e78d0922a93a2e58e8d07164e2cb48f79153229230046928c0b1b322c047458d09060a37645528ea31a2e2f4c11189bf1b8e473c6398ebd1b4637248228f3b2036375c0f281f50b7235d465982671ce639b47c686a31ae63a3a795cb8b17aa4362684cd0722a645247458dd91d462f4c4df8c73208548765c5921d17aa436284dc81b2135350664880db163a2cb48f78b7116da1ed4182906d20be35043948fdd19ee1fcc10283291e5a352474791591b0e24dc45d90cb17ea438411788e31a12363a911c7f31dd931566fe8beca43b454c8a4921d1bb145d68df8dd6a39b368c8e68c011602406c7c68a75165a47bc8ba810112b24562906d20d22b145a68f78a75238230ac6a6890b14a6454c8a48da7164e30046928b0122d22aa43978df8a2d343148b48de11b4631546eb4e8f8d120f346da8e8f1b6242f48904d7387ea35ca90ed1ef14ea47045968c2b16de2dc45b6921d19de2c749118c87121615bc6a690cb013a2d8c7958f20a4472c7467791ef1a2e2c9c5808c011a4a473c6d18dd720363a8c1118b7116da467c911922522a9487668b91ef239e368c7518c2b16e22db490e91df163242a48fc8c87245632449148f0717a609e490191aea43b47bc68b8b271602300469291cf1b46375c80d8ea304462dc45b6921d1632488c8aa83052449467e5938b011802349468b91ef239e368c6eb8ea314ea47048cf8d4ca45733f453a8b2d23de30ac8ba91cc990f3a8c59683e912b234648ac8ac7190d48a66488ea323de2cb45b88b6d1e0e09e424487ef1d562a8c5d491591a32321e6439136a3f32c645938b011802349468b91ef239e368c6eb8ea3128a2cb436584bb2196448415a8e8d1dae127c67b864b244f45649068bd2a153374c1a0855b2151477e5938b011802349468b91ef239e368c6eb8ea314ea47048cf8d4ca44b1ed49128bd323be3e349138c73163226fc1118b2d23de2b1c0108c7f1ef641142178a8b22b232546a08cf71d65489e68c8d491cb209e45f28f06a3bf345c7518223160247bc8e78da320362c9c6008d251bae2c6418287b5244a2f4c5968b7116da32446a08f07040a09e48ac8d490fde320c68c8aa30042477a912c7b5060a2c6459691ef18022e2c9128f8d18e2489c9068d411dea45646538be51892234c8fc8ed51cb22edc454883f1b1d489e67b8d72a44b32441788d40a4472e2c5ea5221954a31bc5f8521fa2a6302c5c38b810632206c8908dc9154a31bc81f8e070cd22ff290ecb27160230046928d1723de473c6d18dd71d461cbc53a91c11a9a2aa48b6521b994e41b290cc2591d2945de6e9864d0ba645da90bd2031a31455e32691569d9b11e468a4a9195223b328d7d1af0fdd485631e9150a4273a1478e5211985e42e2749ccd11d2618f47ee9066a41f3ed41b0520d992a2564902920b9e0e12226becd7d17bd48264858d4ca40f34f483152038cfa2b1c4ff9202a40b2dcc5b68c95199a3c0a8fed1fd1ba5480e63f8f7aa3c7478c5e9520196c6196c24a8f211df647fe69c84b6a3c730047c68c3d23c547f6163824922ed471e52c91c694a329446a651fb9a5a40ca71dc9371c7547e66a08ef517ca08746db8d0ca3ef34b45ef4caf9dc632ba8facd331de947ce64a80f11a8147c63f983191cd147be70c8b8b17a947968f28dd2a3db117c7ab51eb85e22f4a8f4ce1d1e0e329c5ef51e796c22f7a8f2c3f709ce45da8f1cc791da9478652982651bf1477e2178f7aa3bb3f7482f51dba3b22d8477a9033056e13cc6c351d987ee139c6c351d799722f7a8eacbab1a31474e61e916b1d4637628d5cb8b17aa4552874d0cb1c2e43a28deca6b14d246f47598c3f235547465358a69044646c48da8218a16b454c8a483410ab642d28e7d181234935ce5358a692362086461f9108a36f406c7c650cb8d120f347478e2f1c2e432a795c6ff144e34fc6a28f2b0fde218c5d48d86a39b)))) (q (q (q (ReplayFast.packedGroup 6 0x2bde8a9914915ee3a8c6ec4af7a2a645248f78af72176368c6c18dd8a42b19a471b4af7a3de454c8a48af71b06376257bd1e316322cb457b8945044647345b491ef180234946058b0115ea368c80d8dd7242a3a4c00586f71d0a3f7c7908c0d013a43a415a8bc71b922d547c68c8d237a33dc080920d14a14866658921896ab2c6459691ef19220c648368e8f19f225645aa8ed0978f47bc5e38c009d272c046d1901b16322cb411191cd16d247bc6008c0b16e62db478a8dc91d26455c8ee8f8d1a8246f47478cf7020229448ac88b312b236aa749cb2d239a47bc6008db920663e3427991bd1b0e04045d48e9322b147768e68b7116da324465d8e5f1b0e2eec5de91dd0fdd3c568e68b6916d647bc6008b0119722f7c74a8e5f181e2f1e40d86a3178d48565808da32036478c58c8b2d128a47345b491ef1802171c36584bb21d23a3c15a8d411f1a324465d906d1e0e1bdc2448db91cbe341c6c38ed7242a2d525e3cf8d1d1e35064b391d095ef47bc57b90bb1b46360c8a98dd92291464e63a903c95ef478c8f78af71b46468c8aa91cd23b2464c8f791bf20162c6453a822316d230045b88b6d15ea0c143da8d4123ea47a46998f2d1f1a33dc13c846f1a92361c5e68bc720661bdc510906d1fa2307c6538c49193e417476a8f1518da308257bca7523de30046928b01211a406c6eb8af71d7a3cec0fa85b923de478c5968223239a30045c58e5900161bdc70e8d37096e487458c8b8b192241b43da8bd522a948767c68ea51b9e455418291d90f6a3bd47968cf708de487272cd1cd23c62da45c58e5923de46fc8f18b1914ea088c8e68b691802302c5c58bc5239a478c5b48b8b1b7247945ea9154978b3e345e291cd23c62da45b591ef181636645808cb91d2a2f7c72f8d77181e455c29186a317a6459c7594bc59b9246f467b8bc517160c145ea9154978b2f545e291549cb3373c8aa91d920662f7c2798e589d4b3a148f791bf23c62c6453a8223239a2da46058b8b1d4a3a3c25d8c0d0d4637248de8cf714a22f548ab91a722a939666548e591b0d2f168ec91a78f6a47d2913ccf723c62c6459691ef07ea1f149134ea5965a47bc8e88cf707ea1f145e99205a40a4562612cc770ede40fa8f1d1ef23c630948e0890b1a9947065808f3523823a9480d8a67234e368a612d153229230948f7915322922f146c18dd8978b47bc5e28b33164e478c8a99149239a30045808da3203643fc8e3899d22d645648c38c491f1a3ab437b8d371d56485490b8dd8984b3a8c6ec4bdb988614a4604cc3b1ed530ce5fa822f1b1d485e90b8bd2978b454c8a48bc523de454c8a48c3323de454c8a48c091b46360c6ec4c09a39a478c8f78ea51a9a30248ab8d07163a25148a9914918023494580901b1bae2f6c61289450e5e454c8a48bd11bb22a3c6e58bd2984b3a3c61291ef0e5e2cb427d90cb091a2f42612cc250c7237646e98bd31a2a480c8ea4c33a176368c6c18dd8978b3a8c6ec4ee7a0da1c1a8c7d1bd1b9143a634483cd21d130966128ed719f233dc528905e9b97192c76b4c09a3de454c8a48c091b46360c6ec4c09963a2cb44a2872f23de3a948e68c011a4a302c580901b1bae46fc6048dc916c232e45ef800b0dee37545ed906d19f225642e391591b961cbc49b8bd121c2463a6e5ce8f1b9630045b78b6d11423b9c67b8681235a3e326e5ca5119ee3b445478bd09e571bdc624906c97b72cb48f78c01192a32448ac8f8d020246b25aac55922b1478e8f191ef16aa2ccc5938bdb1a9a3cac8e69153229242d46e551e3a2aa2e2c5ea4b5597162d545ea915496ab47bc795915322922d546ec8d831b452d568e690bb23b22d52528cb6f170e2db45c08dd51fca3b9c72e82e91e3542d68f28dd89e573cac85a8b8b14a247348a9914923c647946ec4a5197aa455285ad0b522a6452452891cd22a645245e291e51bb129467518dd8a16b45545c58bd49b9733bc59991cd23de2dbc5c58b7116c205d408590332196002c2f18dcb1e520494904cbd522a93cae75191531bb245228f1d1ef22a645248f18d831bb1478e8f78b33164e2f6c6a68a53044647348a9914918022c045b98b6d1b46423480d90ff22e2471c6ec8b6102ea456481986f71a6e36ac67b8719040a478a815ca71234d2d566778b8b17aa2d548aa4fe1a0da0bd2604caa722d93b369038db8978b454c8a491ef178a1cbc8a9914923de29d47668c091b46360c6ec4bc5a176368c6c18dd89d9b2cb48f78ea51a9a2d548f788351d992d563da8b1d14ea47345b88b6d15ea2d848f48d3304f21fbc7968b551752361c27988bb178a40cc0058fe11fc640ac0434ecda19612345e8521da43a3aca69dc22f17e93a968c98f351d4a470273ec81b1cf947365c591cd17aa43628e6d1cd22a645248f78d3b1b06376269dcd3b1d9a45ac61e8c571892471c4ce8a67137e1cbc79591ef185630046058b011b46406c85d8f351f1a2ccc6e38ebd1e7607d42dc920919aa2c6c32d90b523062944619840b187147368a991491d4637627b4cf691abf41e47e24a5199aa25144df8d1b230633dc6195209a412294269dcf2b23de454c8a48c01160243fc6d18d831bb129be53791a69d9b454c8a48ecd1d4637628d5cfc11ed13b368f7915322923b346d18d831bb13b367668f2b2356300458090ff238e) (ReplayFast.packedGroup 6 0x30d2932c4bb24c948c658e8cc5168e2e345a58c9512b248c478392351cbe3d5a932ccb90d4639b27e8cb4d16922bcc12c8cb1243228847e88c1f20bb305c70180b120b9498e61a911987864462930c2391972398292fc583158647fc779525b8bd6326458d8b63097617045618a27002207146a38d4f1af6328c6e5925aa4bb40fc55e8f94a4b706140138b8e957731d481f8abb1f4d496663685231e4d495e58e8c9512b241b292ac8930a46451a7ecc4bb0fc22b0c7ec8010a28f31c48a39038a4a73bac3f08d8ea4a3050c81f524f99ae3c9a923d2471e39493653092371ab242946cc900d1a49492e58d83051819492658d9241248f3a1465d800b1d29491668880211cc9490e53491dea48312ec6065213a426002a5fdcba70c5e2fea91fc55f161e3baa91ece051ce642948698f8c9ce739cc7c5523b98fa2c3c7765239960a3be291bca611c0a48a27decb47171a2d2c65d8b6b244a324458e92311cbe48d47ab8f07008a3ef291acb1d07d22ea4919cb5d20c548c658e8b4716962dac00586f71fd201148364a3d822e097c51e4bc5988e2f12917cb611976096434e8e95245b39246b451af963a32445b08cbb16d632642f58e910e0e351c6fd8dcb20da28841f48e5f1ea941be79a8e0521a5313e627906ea457467c8ea50d1a1a2489a8efcd591b324032912cd67244d35ce6928e73a1a24062684d1d51d172d7c8cfc8ed0bd62fb2748c8ed17d92a466cd8a3f180a1c1c6fd8f8119222c743da905ea453359c72551d59ab23482865c3651eb5372e5d28ba11f05469e4f58f32a2cf324c1028ee8978b0d947c74f4b824a178c77e81db1e9537868668b8d1d46373c86d90cf1bc2369a90ec3391c05390e57988ed1c8539668088dde9843050c7ad903f19ca33fc7774c5591da2d7c26685eb18aa31f28e8cc4723a13bf677d82eb1df935061178d0ea3b7386c2e5900316fa2ff2906c2db1f653a965648acf1ee52fe65c68dcf1ba62f4c5fc91ed830634528e8c36518763d743148deb23a23882900c65b16362d8c1828f211a7212dc90091ed1de947466448fa6a02b405485290bea44f2ffc79b90191ac2429273eccbf1cf9477681c870b207530ce39f8b63197e398275bd03f0cd23e9a5accb6318ca31bc6a78dc896ab43b46b551338e7e3ad46188f1ca37f381461b4af5947e30147028eaf1c1a2bd46928a631ab23aa46cc8be715e6406257ace051d5e38345938d611e6e46f46cc4e0da1da38328c7cd67212d46f67028d58a40b324458e87b523b23b325e3c3e920d9454e8a99149178e48146d19173237a463c70c51bd9b06376278ac6431a99463e5c58bd4978f454c8a48c011a4a2c045e391c11a9a463c5e39153229230046928b011e2a2f1c8a99149237a47046a691ef08ca30ac5308a6d14a630045808b7116da2bd459691bf163a1ed48ec8da320363e3465d8c91226641b413c8489132605bc37b8b5517be45645508b5916ca1fbc67788d7106a3a3c75b90e9150624dc85c805919ee0ca47fb8c32a37b42ec6d191731b06376278acdd71b4645cc6c18dd8a31f463c8f78b8b0f762f548aa518f9bae368c8b98d831bb1438600690e0978f38645c58bd4a40b47bc6008d251602406c6eb8f350aa235328abc9370ab237928e6c7e323c72b1475d4b5596e62db407882051b5547be8f790d917162f528b4cb3b1df147be8a9914923de45a46c18dd894a32da432d8ead1a5a3c828b4d153229245a47518dd8a2d345a46008a51164e2c046d190ff133a406c5aa91e3239a461c8ab8f8ca2d3454c8a491691d463762749cc9f1c0545a65288b2723c62e2c8b48bd522a9455e5b4865b1d5a002c7428b1b1e41485e65d8ead1c9238fa8e7c81b204d2d568a9914923de2d546c18dd896ab2d545288da318022c9c58090ff239e406c7c68c3d22a645248b58ea31bb1473e5288b27166647348f79153229230045808b550b8e37647518d17239e368c87f8ead238e45ac37b9159189234dc7559151242d438e56290e2a413454c5c38b8121af19a486b4b55a3c62d547518a51164e2e2c8b4920896ab454c6ec914894a3454c8a491ef14a242ec6d18d831bb12bde6d68e3e94a3454c8a48a5123de2bdc5aa840b1d1e478c58c8cef239a2da48a99149180234946058b010446455c6ec8d17239e368c80d8dd71f1a3a4c00586f71d0a34dc6069205178e463a749cc0123c62bdc67791ef16aa102c74791571602454c8a48dd91a2e473c6d1901b1f1a34946eb8223239a2da46058e931e2a46f2528cea31bb146f65e98dc9011246f25aacb5523de454c8a48a511b46360c6ec4a51a3c62bdc67791ef22a645246008d251602406c6eb8a5123de33bc8f19153229230045c581e721d237645ea915523ba3e3491391d094a33a3c8ab8f8d14a2002c37b8d371d4a3762528d1ef1d1e46fc11191e3239a2da46058b0114a233dc8de8dc9197248345ef4a51a39a478c5b48e9323de3a3c5c58a510b46476c5ea915496ab3a8c8a98dd92291455e58c91cd16d2324465d83191a9630348ec9157144e07148368d3d1fe22d526a5cb691b720c646a551dda39a476458c8b691b72002c74290dea40b33dc9028a50a41b2da45b58cb90d463a5472f8c0e96ab397c5de8c1ca40b2cb467b810124093a4e8e68cbd22ae2f7a614d153170e2e0461490031b39)) (q (ReplayFast.packedGroup 6 0x43847ad914f0f7a448461c8f6702ae0fb4967ce491d394b367888a8d20713fb66d383baa59738146358c6f1b163a742f08e249e931cfc648905f20da3a140b78f2325872c2c6b4521192b24842722c69d1ad1376e6ed8ad31c893dce6858d9f1b8e3af479d8a3f180a3dcc5d88e051d5e35646cc90191a4a3e2c5aa8df317ce295c61f8dcf1d4646d489090ed164e101491392c51c1a2d8c58d85c109762b0c37f81c51d0a368469e92c316c6016c202895f1d3a30645e18bc125823d22961cf670f7a3d6a960cb0d12c943b61118ebd1e76301451f90191a4a2d546f98c3f17ce381475790ed246e392c5ff8b1d258247545af85eb09aa4b0c70687d109762b0c6978a270022319465c8cb31a263a746c58df71126148c67b8ed29ee7342c6cf8dc71d7a3cec51f8c051c0a3abc6ac8d99203234947c58b551be62f9c7b992cb164e489c7f691b5258a44849648e0ca597342c6cf8dc71d7a3cec6028a3f1c0a35646cc90191a4a2d545f38df31d5e48dc7258bff198a2c747f691b522424b048ea8c9916be17ac26a92c31c1a1f4425d8ac3144e372c5ea4f739a16367c6e38ebd1e76301451f8e051ab2366480c8d2516aa37cc61f8c4b17ce0eec95c8ba517462e846d38ac9159e2b4c6ed91b522424af45938405244e2aac7b98c7118ea3a746908b611bbe17ac54b83f2a59310142e08b6309762c6c56181c51a7a289c37f8ebd1e7638146ac8d99164e489c61f8a5721c23d6c61a8ce50f7a461c4af8e9d16d6350c6528ca71952372c963863d1f6d4b1e5138d370dfe3eb4592cf09164a3c02962cc3f14ae190c7ad87bd1ecd4b0e26a91b504461cbc61f8a570aa23d6c92c8ce51436362c8d68d5b196633dc24690291c5e44346c084fb086e3bb2960c72f163a3af479d8c05147e2d546f98c3f14ae2f9c7028eaf21c23d6c61a8959192a4afc7068b630fa217048a652bf954e297a7f6ce3515be376a54bcda106d94af675e8f3b180a28fc80c8d2516aa2f9c70292371c962ffc6628b1d257a2c740a1872f1d7a3cec6028a3f16aa37cc61f8a5718962f9c7028eaf18ea3dcc8708f5b152e31ec61a8a5f207a3a744ac8c951c1a336c5b090630fa23fb41f952bda3aa32645af85eb09aa3e0c38384e51002377c814874d196640c295dcb671972397a95cc6eb1b9d4ade656906c97d3495c5f4524986322d8c6bb9248a46733146488b1d24654ad65878ef0a56708f415d911aa56311941f6911a9f231eec3a18f90a5172ed45d98baf17af2b4c56b8bd71c633cf455a8e311ba24a2a82ecd751aee3ea67d48e4120b94abe5a38b4b198e2ea47c1513b8f8a44ea8f9c54d198a325492b91f320ca48d43948fb717863bca6b2c7c51ac9323e5a48dfb24d2323a956ced5129e3c9a955cec51c362ed48ca8dd11b4e4aa655a91daa5272b6c9499010a54f2b6c612876f11aa3efc0298de50df63e9a6f6cc471bd94a964158ef6a5473724950ccbf16be17ac8148c551bf642cc41590b8a53f378c77f529d99ee3af41e6833d0ab2401c6ee89c719263bda75bcadb06ca2f146238f5d02823ada94dcb1d0f6a484294cc5eb205139262668ead1c9231f2908cc912422418294bce43235e42ca6b5c689079a36d48428dc7166a2cdc6f98b55252a36ec2dc4b5596aa28ec6b55085a10a368c70a8dbb0b714a56692929114ce298470a8dc71b462ccc6eb4fd98b822c6c45b8fd89cb337bc72c529389fe2b6456a8e0917564022930cb6324c14a469488dc714da38546d1908aa5232cb46d290fea51b2c6c18292850dfe3c82894d28f22522cc4597928ca51f2cac594928d96aa2f9a6efc5eb24d13cfe79e8f3f1bbe4a2e5be8d9c9bef13546fb8e0f216d481e61f8e95240e1bdc6f69289a4ae3772943ccb916c22cc4597817516aa3a545f3800b0bd637ec9344cf1906e37e47688fcb012d37b61b28d651e273f3c0354cf59e763af41e68db51b6233d41e68db51b623cec75e8cf71e26401c94181d90dee40cc1fb84e71bd933d67868a1f200e13a4789c1f30b063c4a845d08b1a493c4e59792851e260f544a687511de633d42a68cf0a43b139c8345081955a36d48598b2924ae42046ee8a4f0f8a4742940c40516c23a545108c1f00163f8c1b086f7212e366479d8ebd1d8a431c70d9285200e4a0c7868cd7143e35d4940921d1752139c22f8ca120e14a160f985831f694a0e67b8d371efa3cec75e83cd200e378c41f8ddd0a9a36ba940c40507560ce47da8e27092a3e2272dcb1d16c23a545108c1f0dee425c6cc8adb16d63b1479e90c71c361ed446b906d195a327c6e590052022396c67b84e91e1a401c66b8a1f243a35d293fc583241d481e58e8ebd1d8a259c3e28e1b1bba1ed47298c95240d483e9078e529cb72c7456c8ad50f6a396c8fa83f71bdd49f68c78dc71ace304293dca211d2949e65648acf1f2549de93b876c9a5f2c6c25d86a31a5e2b0a93bc95f171a299c5ee8223122e3a8c8cd8dcf21b549d6636835f1e4d323e5a48af31bf63f7c6479092a4d332e4934520d93ea48327a0cb1b097617043f08f211a6334c47764ddb9d4613fc1dd8dcf1bb63d045d68bb115ae37ba939ca031ade360480e4e4589fe3912938cac9159e318a937cb631fa149b63da921aa4d349a4849526ba05249a61749024a4373034736921b144d499e67b87c523e6) (ReplayFast.packedGroup 6 0x336452b8ce319762d848d791d5154e3fdc4e38b051b1e2f1467e8fa525352f16553921504ca2f7452b8a35146635646cc8e4b2596279c7e58bc5012e30d48ed92571f220cf422e86f71dae341c6dc4ff7954e434465d8ce304ca2c746488cd914ae3fdc67e87b520c230bc7d28ef89fef2a9c5b090d1231e3fdc5538cbb0a5209946488bdd14ae312c51a8a330d7e1c8c4f38fcb1f7e2f147c78097186a316c62b9257207e05bc37b90750cd23be46dc8e3923b633dc68389611f22346a7fbd2cb1c9635646cc4d099d3a4ba45488d092222392c6ac8d989c1f10dc7758e0f1f87009c7a84f9f92162f82731cdfb1cc635bc0138fea9f2f48547d34fdb9d2a002c5108dfb1cc635bc0138fdaa0532d7c814511198de2aa4518846525961afc3918f991f7e3f04888903903ca40da974d2e9155231ec2948265231e2f7452b8c4b146a28cc5188df90d7e1c8c4f380591f2e3e647cf8fa31f7e3f047e18f8f1fee315c83c903917e2410c7e2922f158e2b144b0819b14e638ac0f28e77255240dc82c847119e24444603833d1dbe412475c4fa5840a30d45e289e70b124b2c4e88df8a42b14a452b8ac52429357e52b8559093e47427fccc05147e3e845aa8df31c0a434458e8c911b36463c6e38cd914ae2f9c7b98ce902ae3fe46548c65197e32ec8ea8e9d154e482c61a800d188e4bac7ae8141207e33fc6af87b511ae1fcc8308c2f1a263e926afd18f146a28cc6af846514e53fe66028a3f1f422d545f3815719d237cc70290d119b2366c7b992e725c23a749748d5e9f4b48fc63e520b963a32444ac920b1aad357e5548c7b231e295c6258a331abe31ec5ee8a57189628d45198a310d7e1c8c4f380591f963e5c7cf8fa31f4a3f049758ff9012e41d471c8ac70aa6258415e819b1f1e315c81c904317e229cc56e8e77151a2a2c5668acb25523b4482c84711e3237144458c069b8b41346e24d5f9bf23c4450d8553209648bc81c8c571abe3d7a917ca8d2451412e09d82ff20ea2a7a970d0d102ae4b9c674918f1b8e4b848258a57188e30ec31492eb0d5e279c0a08f5d21a2055c6748c91231e2f7466c8a35146646bc91791d51b162a9c635903f25da073c48591db19120b7478b52ed950629ca825cb1d20954bae52b800d188e3e3a974c4651c9635646cc52e78fe64a6a972c4652071412e61a8c3924214b8665d8b1d0a5200348908c351872055c9084fa19c0a35ca739ca331c0a39cc96a8e0d1c0a3e846ac8d9899d7295c6258a33057a297c39190791f894b6e2948c3a9bef3acc5fa8ed5045e31b452d4fa19c0a4b5c6028a3f25aa2d545f3918f17ba3cf46cd8c3f14ae28d4725922723aa15442f58b5f1f42326458e8cc51b8e30fc52b89e700b23e3c7fa8ce50a52003492c9121186a362c26a8959192a32cc81487071efa34dc6e58f8919a24b727d0d14715362aa474e8cb91f422d7c64c8b1d198a371c51a8ce5143614a40068bd1224230d42468ddf12b2325471787071b02351c27d8f7d1a6e372c21b8f591bee334496d4fa19eba3ff461d8fa113aa00542f892591b160964675825919722d7c64c8b1d198a3cf475184ff1bbe1c1c6c08d471b9610dc5108f89206a174c6ec8e3125c231e47328e1f200933ae890826517a2334c2468a8919d63acc26e89670f8a412c56f8ad31c6a4b947f18e271c3e4012972c00b1ca54b8e3838d471b963d62970c5511ce23c9c67b8a891bee33bc6ad514796be17ac2a88c3f1c0a295c62592cb22da3c4452f91210aa6334c5468a891ebe30ec8a385f11d3a49647938ddf1b16314c1b682591f8a368496fca9504894b7678092db9e12175c6f152d7a4524b665538c75187e295c2a892d90aa22a9c63a8c3f14621afc39180591f323efc7fa92d720794b6678892bf151230ec2f88f26a5af496481b52d59c0a35ca969c2bd1f1d44362668b6300b6101465f8c330bd6353c5a9836d1b423ed45e485ce9fdb1cbc52c8f6710c237e2965ca5304ca2a0a8a5c10b091a2f827b9cf7317622f52968cc9116d2342c6ae4e45996a39126aeccbb1cbd342e58e800b0dee3a1483685c718193dce6ed8f731a16367c6e38ebd1e7628fc6028e051d5e35646cc90191a4a2d546f98be71aba2c9c91392d11c1a2c6c8a58d0b1b3e371c75e8f3b1c0a35645b1873f1636101478e81c51a7a3ab474e91331b322c9c9138c431556312c6ed92cb1d4a2a947f6910d1926438461a510d99ee289c39f8b1b18862aac52b8c4b1bb60a8484e8ca3194a32a4661910d14ae0af47ad510d9ede2a547c186a7008a2ea49639179186a320c3c2800d1c41452e6198d209abb342c6cf8dc71d7a3cec7028d59180a28fc6cc90191a4a2d546f98a571d5e376c4df872f1c9635745508b6316c22d7c7068e9d23aa119463792cc9abb342c6cf8dc71d7a3cec7028d591b32406491b8bff163a3dcc6488cc51c96301451f8d2516aa37cc52b8c4b17ce3abc6ed872f1aba2c746488d0b1b3e371c75e8f3b180a28fc5aa8be71be6376c8a58b1d1922295c6ed872f1a16367c6e38aa721c22a0c61a8cef04ca042c4ac9121187244340ab82ad1dda3c1c21b514b9c1a1cfc3e8914d12b2438461a4d5da3aa32642f591af1aba3a743838d4718f6372c7c48ba907d23d348a58a951c1a2aa47b7855315054b466218a571a16367c6e38ebd1e76))) (q (q (ReplayFast.packedGroup 6 0x4bc48da91211ce6383458c85c109762d8c3e88ac3144e495c8708c349aff31c461f8223154a442467b8c209ce730fc75e8f3b180a28fc91b92d516aa2f9c70290d114ae1cbc8b28c351eb64b5c50d925723aa1c1c5af8ddf1d3a17145548df8a5e34bc47398d7f25163af479d9236a5e335ac75e8f3b180a28fc7d092ef96aa37ca8c1ccdd18de460a6bfce7314ce2f7479e8d7f1b8e2ebc5da8e351c3e40126bfce731d7a3cec91b4f1798862aac52b8c4b146614a45ed8ffd12c241ac7b8508f96c608e42f58cb9211d39ce7398f3b1d7a4a2c78b8f3b1d7a3b1472c8f3d200a421c70f4ff18fa22c6c5b1873f1e3a07147f880111a2630bc69c8bb5175e12ec60e86811afe31f47a88b0f0bee3baa78bce731e763af46e38bb51d8a3cf49459005175e38d470f528b9d8a2b6c9458dc699131cfc3f980d71de647fc70852ed97ca41a2798cf971eb92cde6388c3f1e7a401456d8a35243a3b547938cf70112335c949920d1afe42da59ac689079a36d494790b31b8e2cd459b927996aa2f9a6aacdfd25393c665618fc3802234e46a38d7b030a3f0a96dcc3f14ae4b6a90ecc3f14ae105c2f8921d1875396656d8ad915aa3cf45c28bad1cb139ce7398c05147e3e845aa8be71e321cfc58d8e051b3643446488b630fa2453478e83e90dfe00446d08fab185e391495b90311f6e36265d28ba3010d4ade6d08cbb1ad22c347db8acd974a2e8c1f94f19a47a30fc7398b1b180a28fc7d08b5517ce38148c78d9b189628d45198a311ee62d8c78c8b1b0fa22d8c8688cc5231e371c5ee8acd256e03dc7258d591b314ade95b8b1b24c2475463a87d116c630fc6c48c35192a495c4ac914d0dee170490c91211b16355492c52b79c9635646cc4acd959a3adc18287b51e42289c95b8dca959b2b347518e1b1bb2374278cce9d18f631c478c8acb159e49e4938897d028220647b28f311b1640dc6e291d5047232cc7304f199ce6301451f8fa116aa2f9c70287d116c643446628b1b1b363c648ea82391dbe398478e8ca70dfe45341f48fb6a09b1f445b18b1b193208e42f5824509ca36847c186ff11e62b0a6e2cc71154a40f278ccaa52091362661f8d8925d61db2566cb1b060a1ed47908a27038a41b469e8ca717be139c7c45049a1a230fc8c78a571ab236647259253224214a47cb8f5c9dbf2e8c5d28c990bd6372c27283f299e33a8c70d8dd91ba141e652b8c4b146638ac7bc8f771eba41ec15e8a9e9f23443c70d511d99222a8c3da911c9fb732e47ed4ee38fa22b0a75bcb851b6538463e88f1e999f05ec659926aa4a7170463a8b19187e371c25d9241144e004492b8d13186a4bac0a0876d207e39c467f8cf7107e494a909cb690fa2484c90c4e739ce6299c6678f3b1d7a371c5d78e3514ce371c5da8bdd1e7a4a2c70f9004999f48dc7394af795ee1222908cffd00b12a8e0ab87f318f92fa65868b0b048949ee65c92691a8e49ea5eccc4314b230246fc89e71f1e1ef45ec4c09988629640e78a1b181139ce7398f3b1d7a35ac7398f3b1d7a49f434483cd1b6a28cc6dd85b9252a38345f48a7914da425c85990c71c2a33149478da31bae2a8c7c58c91163a48446da90b3163a16e470a909714da368c6eb8f8b1922331456d8ab3155a29e40ab8ff71b9232642f58b5f17da1c1c97183e920d948466d8921104ca2c746488b29198a3af476290c715b62b6456a8a571e7a2a9c90a8c5d1b3a37e45bf8c9b200a40446f783e9199e41b48318f0720c21bdc2448e111cce31bc26c8eb71c363b8c6ee52119b92326447685eb16be2fb438392e307d241b25f4ce731e763af47628dc7175e4a2c71a8f3b1d7a371c5da8ec51e7a387c8024ee3840a4302708ccbb16c248647718e109fef055c58e8c9114ae3af47628aa718ba3fdc5f48157163a3af47628cbb25ce386c4858abb24212fa67338be919de242c08585531c36385c3f987b5022e41b417a8eed1dd618bc67f8e371b392fa65538ff71d7a3b1452b8df9157613646ee8e1b241632a49734abb94ae311c7fe8f5f13aa2aec26e4c5d954e295c6258a330d7e1c8c4f3907518ba3e3c62d8abb1f8931761bd8fa696b737b46ee4abb958a3f1a90ec37b1f4d48466ee88c524213fde75e8ec5001a0dec6ee8d9d17c6482a551cf3b1d7a3b1434483cd1b6a36ec2dc8e15218e421c84b8adb15662ab45368ab114f2295c93e8c3f163a2a8c58e8c3f14663cec75e8689079a36d46dd85b9252a4a3c662927d1d8a3fdc90e8c3f14ae3af47628aa7178a23c470d8abb0b8a2d6c7334abb91ae2a9c63a8c3f189628cc7c78ffd1eba30ec0a0906b157618a481f8f7119fe31747978ddd055a0f0c5f4521d9b923e945af8c991e7a377c3838dcb1c3e4012551cdb104ca14a47c78ffd1876279c4ea862909ba359454d8aa3158a37745e28d9d192a25642e288f116fe2f8c78390651cce386c90e8fb69f4b399c2e28aa9178b295c5188f111bf2042c50d90511f3a3d725adcebd1d8a3394006837b1bba367464a83c301e22dfc5f18f010912044c7838bb716b6139c6e64ff7987e295c35f89e71f1e0dec7d34e3d9e7637746da8e3d1b6134262a88c7b15522a0c7888553151a412c7374e73980a28fc7d08b551be628cc7068e731f42301451f8b551be638148c78be71b363dcc7fc91211a120994868918f1b8e) (ReplayFast.packedGroup 6 0x463c5ee8157154648348018e1a9c6337c41328529242a304c7fe8fcf20a241ac7b8819b1c6208bc6c7928523b538c65718f7515ae41627c8d2a91f2134fe7218e9c96f74bc47028b27244e35646cc4b799ace40625bbcc3f1eb52dd652b92eb1f1e30d42948c9318723be2859c4cd024a20d40ab87f31546045c4158dad1baa12dc776831d1de52f5e79e900509ce38d45eb8e1e9dbf32e45b28e95241e002c5868dfb2125424680c92270c863e2a978d2f11f4335ac75e8f3b180a28fc6f98fa116a94bd652b92f4966b2b147b74fdb96ca3f6a739ccff1d4d4bc634483cd1b6a36ec2dc8a5714664bc406d86971ee639cc93e92951c0a2cd479d90911dbe383439f8b1b21662dd45bb8b7916f630446cc8e1516c61f446198f1d1b921bfc5138011038a34fc69b8c2f1a7a38c48488a331ce61a241e68db51b7616e494a8b351dbe383439f92f124fa38148598c111c2a1f4458d8b631e3a071469e8a271a6e1bfc69f8c331b92368c6cc8b7b16f22ddc5ba8b2d1d8a3dcc6748c891e7e38f47f88db91cce2a946378fb1256647227d8c9bf238e40e47d88ba29c6336c4294914f18c231246288c57188e39146ee8d751c622ed454d8aa51cce32ec74a8d6919c2335c77085e71d763ca25dac68901b616e494a8a331c1a2dd45bc8529079a295c8a78c471bba38c46248e151b4630445da8baf16f62ddc5968b350e7e49f47628143242a30947948ca91976330c77f8e6722f2081488292b325553ca676283cd1ad23ba48b389c7161e33dc8ed90071e52102c69d8e169c630f3467786cb07de385c6d58cf702ce2fd41179006a20b3cf44df8aa52306485480291db220a1bac70f8dd91c613ec67d88da119c207946ba869d067248346c88964a1672c6c5199295166a1cfc79d8a5705421a241e68db51b8e2ac455690b319222d8c3e88f1d229a00442e3831d12b230bc6898ddd001a311c693914f19ee48ec6d84edfa12239cc93e8e051e7628cc34483cd1b6a36ec2dc9295166a295c978872f1dbe23b465f92e3165a2ebc2f58b5f17da36046a38dfb133e28844158c1d25e21a241e68db51b7616e4739927d1c0a424476f8a33252a2cd497188ed16f22dd465f90e115ed30766d8914f21c231246218ddd1dd22e8c097820525962aa47338c1d17bd3cfe08b825f09f63ca2971c8ed19321a241e68db51b8e42cc6628c91163a17ac5af92e317d93b7e5199295166a295c0a1872f0d120f346da8edf1e763b1452b8a310f3e050c39783cd1b6a2abc5368ab315aa2b6456d90972166385468a8c91163a372455390e11bba256492b905f02de482c6d88265229e48546128c1318ae40fc79f8fc71f2a33fc50280c720a24164571822f200e271c0b38ef9202232a46619143215640246ce8da7175a374276fcdc7165a2dd45bc8c111c2a372455390e11dbe3cec6ee8ce902ae0ab44628e3d15ee22cc2448c651baa36b481f8c7d19fe4ad276fcdb1229e4b2c6218ba2a417495c0b78157241632a471f51c9976a386c95491c91ba142465198e730d120f346da8dbb0b724a5459a927d1c0a4bc47b99091163635145b382391dbe2cb45da8e151b4643ac3e885eb236a3c747e18db09dbf28cc94a8b351a8a08e45b38b1b0d120f346da8dc7216642c466291b51b621f442f584bb24823b7c90d86ff07d23eda6a2cb1b14664a5459a8a57146a088c34483cd1b6a351458d8f3b1b6a42cc85891b51b622d8c2e0924121c24a245134d459b8e2cb45ba8b7916f62ed46088e151b4637248758b630fa231d461f91b521c23d6c6d88ce50b8212ec92086ff144e351469b87ef1b5e2e9c67b90b71e1a335c9064f1989763c62848ca330b724a5459a927d1d8a295c111872f0d120f346da8e0d22ca371c5968c111b3238546d190eb187e46d49628db11eb62e8c52f8551257e49645548dc91aea399c26a9090a2cb3cec2dc872f1b6a29b484b90b32162385461f91b522ca36c46ee92570e0e0bd49708dc909aa2d7c2f590931f494b8661f8a571eb60dec15681430e5e2a9c63a8bc5207e23c467f91db11ae0f0c58452f39406246c7c34ba397fe36946eb4af799d23cec6ee8af71c7943b65568ab119ee23146938ddc9ce728cc97882a11d7a3cec6028a3f246e4b547028b5521a22f9c7398b1d21da48f46488ba31d7a3cec91b8e0521da48f496a8d591b32392c6028a3f16aa2f9c6cd8a5725e21cbc7b992f321a2463c65d91af23aa2a9c97092cb22414bce74e8c7b1552119467592f29747383439f8b630fa2453467c8959186a00346238deaa1db3af479d8e051ce635646cc8acf1592463c97891b5224243b45d28ba317424af2739cebd1e7648dc7028c05147e4b545aa8be721a2366c739923d19224a2c58c873f16c61f4478e914d0dfe004474283e91b423eac6178e4525ee324495b52f7a06236247aa4bc786f6476a945cebd1e7648dc70290d11ce648f46488cc5180a28fc96a8b5517ce366c51992f11ee6383458e928b21a2463c75e8f3b1b3628d4519872f197646bc8ea8aa725c244849659215156e3d8a945ce9d2516475464c8b5f0bd63a44971c707178e4b8a945ca57155226fc397928b08ca392c6ac8d98a5eb09946fc52f3937e1cbc7888f5b245e315c81c528b98de3c4491790389ce73af479d92371c0a463c6028a3f25aa2d545f390d11466)) (q (ReplayFast.packedGroup 6 0xf245fa8cf718a94b4e52b8c4b14664b4a816cc7b14ae312c5198c3f205a4b4e35f872313ce41d49698fc4a023101456c8d1515b62b545598a67155e3cec75e8ec514ae28c453b8b27079a36d466e8c5d18de40b480a84cd157631246238ddd19da4044266840515b62acc5568ebd1d8a42cc0ab8ad51f22386c6888cd10c7a355c801920d074540466d88265242a304c8ed82050a9a40440a189bf0f3e30947cb8f751f2a092c7e480c71a46414482c903b15c633841179007250a160c48083a307aa3be47798ca907de3c02808c54d15b62b6456a8f3d218e39646ce900520222df45d390c117c601bc6f788b3022637347f2902104923c92676c90b09b237e255dcadb18ba2acc5568f3b1d7a3b1453b8db5178a13645e390b31b62485478950b3899a055c55190b3105605bc70b8dd51efa34dc08591191bba003455d502d987e17145e24faf96622cbc5aa8be70d120f346da8dbb0b722ccc79d8ebd1b8e38546d1909715b62ab45338ab114ae28c453b8b271f5e2cc45978b5517ce1a241e68db51b7616e45998f3b1d7a371c70a909715b63b1479e8a571e6237248168a33250d40b66d89163210e396470f90049f5f40542668e4319763ab47268dc914420d8462e8c2f1f5e485c6d88265242a304c7898c49188e3be46ee8167040a40b467690511f923dd2789c52914ae3f3c7ba52179d5a28846178cbb099a295c0ab92171c9235a46ee8cf7189200347894f31987e2ccc79d8ebd1b8e2b6c7628a5714ee1a241e68db518ba48745e288f1178e3cc463a8c3f02ea10145998f3b1d7a371c7628689079a36d46dd85b914ee33a494090e11bba4b841e1854d05ea1fe47be8d37250a37d2798cdb10a523cc2940c8d719d22d840ba8405212e366456d8ad915aa2ccc9408cbd196233d46ba4bc794ae4b3c8628bc71eb5349e6238f139e26349a57aca5725e229dc5978b3116663dcc702918f24fa2f7475e92d516aa2f9c57a847b2122310c6ac8d9920322c6c5b18f1719e23c5c57a92f125aa38145b18b1b212235646cc901916622cbc5aa8be708f6463c93e8f730b8212ec56186ff002207146d08d4714b62cc45978b5517ce11ec5b185c1163612ec56181c51a7a00446898a271a6e1bfc7d68da118862f7452b8b3302ea29446a18d8918323e2c6328f412592498c7ad8bd6a5932ccc96792c91fe5296e74e8aa51a4217ac5668d7b030a009c5c74cf19be233c42948b631636310c23d8a5702ea453c7fe8c3b0be234fc52d4cf19d3a2a94690823918663e2c8928c71236a4b6c5ed8cad0be233e488492ad19ee363c678830524bd33c675b8cf09a7f35648478d2102ea2d8c58d847b231e2f745998c751a7e3e64182928d1e42363c0e2838d1a7a3c3490c8a1f1b153e667518dd9259d3c5e57a92f125aa38145b18b1b212235646cc901916622cbc5aa8be724fa3af48c78a771ee63c5c57a92f125aa38145b18b1b212235646cc901916622cbc5aa8be708f6463c93e8f730b8212ec56186ff002207146d08d471f322cc45978b5517ce11ec5b185c1163612ec56181c51a7a00446898a271a6e1bfc7d68c43231e2f7493e8a57166605d49098ead1a86362c7c58c651e8247449319119251a30ec61a8d8f0be220fc60451d196664b3c9648ea31bb13e6674e8f9908f62d8c2e08b1b09762b0c0088d13185e289c69b86ff19d2310c5558bdd14ae312c53b8c6f23a213348998c391546483434087851b6608f48b58c871eda12d49389043244211c47049012a3a33eb46218bdd14ae3e2c89291ab23a2498c88c8ffd186a1e147b651d198de4aa48e8921d249e48328e8d0031c353e6669085eb1af62b340c28027171d3c5e6f88f1716c62c6c23d8175211e34847cc8a5a9e2f3a746fb8d211866449478b4df7963611ec5ee8a57242a32b48ed8df7226633dc10291d09bef31bc52b852918863ff44028a771f1644947cc8ce12071296e5bd8f8a9f33295c2948c431ebe3efc61d85f11eba3e647fe921508f62f745188b3318ea34fc8c991db206e4a346c7838d18113fce7518dd8a35731bc6218a571462267469f91ab1fe63fd47168f27255a37144ab8a5a9813287c7864f419886295c69f80811fea3ff476a92ad19ca33dc7a08d8ea35746ac81c51d1986a1e148e84cad94ae08f44ce8bda9f233adc7c84ca5994a32b484e508f82ea423a69fc081133a3db2967ceb71ba2386a848d2f11c0a2c9c9138d591b312dee39f9246a4c714a4006926322412bd69788b31165e4b545aa8be71c0a49f48c791bf14ae2bd45bd909118864b146ac914f21c23d6c6cc91210f7a40647b38f8b07da30e40ab92cea1234bc47028b27244e35646cc4b7ba5e24b547028b31165e2d545f391bf15ea3dcc5bd8d5921222dd45538aa91a7e3482848d2f11c0a2dec6ac8d99203246fc57a8c4316622cbc96a8b5517ce101493e8ebd231e2f7452b8a3114ee2c9c5998f7321223e2c5ec8c0915422a9c5548d211d3a32e40ba8df714664a1a6fbcdf10a524b6c5ed8f8f0b6a17c44ce832f13ce212c6ad90511bee0e346c781f324fe3a8c70d8eb71bb237425bac4cd1c0a35646218aab080a49f475e918f17ba295c6258a33146229dc5998bd90e860fb474e8cbb1c863ab40ba8e4d1a4228841b08cfb185e2dd406389e710961ba47188ead144230bc1b084cd080a) (ReplayFast.packedGroup 6 0x289c836925719f21ed461a8c1b0f8a399497491089f9f30cc91e52e982b63e42930cb1924c139ce2798b630fa22c6464a895924ae453427286f7160e25945e09032a4a7148c92c8a851d814b5e6528ebd1e763e8496a8a33228e38347028b63180a28fc5aa8be70fa248dc8688b191762170425d8ac3144e00440e28d39185e344c96b8ca51d7a3cec7d092d51466451c7068e0516c6301451f8b5517ce48dc868918f176631d49298b630b821f4458c84bb1586071469e80111a261bfc6d08a2709e6397c92b9033194e30d45e0906d25d6259418e814119b62c447399056a4a73a745528d591b32494c72552d7a47a3244968906d24163a7418e8c35154a31bc9758141207e33fc7538b0f05b635a47a88ca917f5451e7d08ebd228e37c479d8c05147e329496a8b5517ce48dc70292d7247a4ba43978fcf1d3a2aa49658e4b1ab23662974cfa1194a3af479d92371c0a4b5c91e91471be2301451f92d516aa2f9c7b98fcf1d3a4ba47638a91245644447258d591b313f3e8688c91163a14a452b8bb3235e2d848ea8d5d154e485437b925720da30d467c8c471f9e01ac6f58f12a5af3e8475e91471be214a479d8c05147e329496a8b5517ce381452b8a35146648dc61f92db1f1e279c96b91d51ff217ac2f88265231e13cc5b08cb91ec6463c5d9855124b2356c6c58cd3091a2a247178eb310c60e344b28d8f104a028c45b8c1f1e1d3fe674e8aa90b8a47828a3cebd1e7648dc8a38ff92479451e75e8f3b1c0a451c6ac8d98a28f392c7d08c3f1d7a3cec6028a3f194a4b545aa8be71c0a463c52b92d923aa451c5af85eb0aa213cc6ef8cb925e20db46a38cd31616097c7208a211c5e40d45df810b1e1e356c6c580591fea49628a3ce9d18f62aa46759211228d4bc65af85eb09e6377c65c836d1a8e36845108965178240d2652cca525e23cec6b58ebca5e34bc45978b31194a37cc5aa8e051ae5329665292f10d120f346da8dbb0b722bd479d8ebd252a28cc7d78e0d16362ccc6e38e151b462cc45978b5517ce425c56d8a671d8a3cf493e8bef1caa283c52b8a77164e2a7465292f10d120f346da8dbb0b722bd479d8ebd252a28cc7d78e0d16362d8c5988b2f16aa2f9c2028b331b8e38546d1909714ce49f45f78e55141e29dc5938f730b8212ec56181c51a7a349c6e48aa51c4a30fc2028b630b822c6c25d8ac3038a34f40088d13144e34dc37f8fad1b422ab45578ebd1d8a295c5528e6702ea40cc6c48d07259e3af4762911915362f5a967d2cf16f625147ad8a1b1d1a02ac7674b7b9e7a401456d90871c3d4b3e9678d171bb13896733901502ea389254ecdb1153a2c6c5b184050b7238546d18a6714ee2c9c5528e6702ea2dec56d8ebd1d8a3cf452b9163210e396470f900496f72dec80a4a9d9b9230cc80a9163210e396470f90049a4f10145b185c1163612ec56180111a8e1bfc6d081c50bd635ec5668185004e2e3a652d2f10d120f346da8dbb0b722bd479d8ebd252a28cc7d78e0d16362d8c5988b2f16aa2f9c2028b331b8e38546d1909714ce3b1479e927d17de39545078a5714ee2c9c7b98ca525e21a241e68db51b7616e457a8f3b1d7a4a545198faf1c1a2c6c5b18b31165e2d545f384051666371c70a8da3155a299c5588bef1caa283c52b8a77164e349c9788689079a36d46dd85b915ea3cec75e929514663ebc7068b31165e2d545f3840516c6170458d84bb1586004468986ff144e2ccc6e38e15212e49f47628f73153a496c61f81c51a7a1bfc6d08b63080a425c56d8ebd1d8a3cf452b8b3302ea423c6a18d891b92329c6548c65197a40147af81c519ca00346ee92c70c7a2eda7afcf5b1eba3d7c9498fbf207e0b747d3525b9cce496c0ad8a571afe396459b525ba4b6372254ecc3f080a2d8c2e08b1b09762b0c0088d13144e34dc37f8fad0d120f346da8dbb16663cec75e8dc724fa3b1452b8c4b14662a7461f840516c6170458d84bb1586071469e80111a26289c69b86ff1f5a1a241e68db51b7616e45998f3b1d7a371c56d8ec51a86319490e8bc722322a6c9404a9d9cce31ec5e391191bba00347fe8f5f20d63f145628a9c9a4f40548998cf7118a37740068d26994b36c46528adb1e7a295c8b190871cb2387c8024ca5a02a133439f9133194a30cc78e8cf71b92289c00881c51bda48546178d3d1bba3ab4649812f040a399c6b48ca31b9640148ed840b21324a9c4a29292953743846ee4b3794ae35fc59b522d82ea389465d922c9f5f4bc434483cd1b6a36ec2dc8b3315ea3cec75e8dc71c2a368c5988b2f252a2d545f3909715662ab4533927d17de39545078a57146629dc5938faf15362a9c5548dc91cce4a5c80a8c3f250e339c6d84fafa5e22ccc57a8f3b1d7a371c84b8689079a36d46dd85b91c2a3dcc5f78e55141e2cc4597929516aa2f9c6d1927d1f5e399c8088dc914ce29dc593902d202a13347d992f116662bd479d8ebd1b8e3b1479e8f7317de39545078689079a36d46dd85b9252a425c70a8b31165e2d545f38da324fa3ebc73390111b922d7c2f5840514ee2c9c533902d202a3a441b68da1159a40146fd882b099a23b465f8adb14ae48347198db319da1cbc8438e1e9f6736c47d98c492225339e13285291f9e1c3c26e4fb38a52099420284cd0bd623b45af8e9106da3ecc6738a571f9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x425c02d8a7114ce4a446d19129080a49f47028a6d1d8a3dcc9498ca517462ecc74c8dc70d120f346da90851b7616e470a909700b629c453392911b4644a4202927d1c0a3cec56d8aad15622d847ed8dc9154e3cc485184cd240e393490b800b179236c47f1921512ca2c1c7898c4924594a4e7338aa9205a428c2669293099a2aa402d84051e76295c68b8adb176236d462e8abb19da31246238ddd218613342028adb15662ab40ab88c5216631f4480920d1b65430e6d8921523b612541028fb50746430a949cdc90bd62d7c748836d1b423ed45e489649e6332945d98e991b8e1a241e68db5210a36ec2dc8e15174629c453392911b4644a493e8e051ee62a9c7984fdb974632945d98e991b8e29c434483cd1b6a42145338dbb0b724a4470a8da3225249f47028f3b14ae2ec47628f3d200a20bc7ed8cb916ca36c472f826500161bdc5108dfb185e35bc67f92f32526428c26688ed1ad231f46498cf716b54a4e2948a57187e458c7c79293065e0fd46f24fa196ce1f442f58fc31e392e8e74c8689079a36d46528bb31b8e42146dd85b914da299c5d18a71252238546d1912924fa381479d8a57212e2b6c5568ab11f421f445b190b11f4232945d98e991b8e1a241e68db5210a36ec2dc8e15212e2d8c5388a672522368c89487d114da2e8c58c927d1c0a3cec5d892db19b22ecc6e385b917623b1479e900515b633746a290871c3d4b6e6e482390bd63c7478c8a271b62495c96d8ddd0c523592858d0b10e7e32449688fcf1abe399c6e48959154a31bc6ee800d188e4bac7ae8c3b028218a479750c798ea30fc52b800d25d63d7461d81410c523cbe81f8f2f157a3e9a950c96722113e8674c8689079a36d46528bb31b8e42146dd85b914da299c5d18a71252238546d1912924fa381479d8a57212e3b147b98e0d1f4242c495085b91c2a425c52b8adb15662ab46da8157241637740068c4721c230ec86386291fee43b495152a19b624a8458e8c9114ae345c56d8bb1154e317490a8f13188e37744ac925720c21bdc6ff92071cce33b48ed820521854a866e488ed16be17ac9508e9119ee1c1c6f69288a18743046ec90c2a40f2d846ae4d559aaa3a427d0ce99194a1a241e68db51766371c8428a671b7616e49488a711c1a29b493e8fa1194a2ecc74c8dc70d120f346da90851b7616e470a909714ce4a445388e0d14da2e8c6d1912924fa381479d8a571ee613cc5b092070b7238545b084f3163a30fc66c8da31e762b6c5368a671d8a0f346da8aa718ba31d490e8bc511e245945e383f70f6a40cc37b908120da36c46538e5aa40f372465c920709e62ec47ed52079b62458c86392069f43399c554902c9d33329474c8ebd1e76301451f8fa114ee3ce46528ebd1e764b547028a331a7e38345b18b1b1ffa3a7463d8fa100b6301451f8b5517ce10148c78a57189629dc74c8bb319f6329475e8f3b25aa38145198d3f1c1a2d8c58d8ffd1d3a3e8402d8c05147e2d545f38405231e2f7452b8a3514ee2b845d58bb117663dcc61f8c71195a31c461f8cd916c62c6c63d8405231e295c53b8b27154a35646cc9019244e44946fb91ab2242170425d8ac30dfe289c0088fad1a6e344c9549263251a3e3c6c7876d25594aa65ee8a57189628cc9549079158e18347b44cada5ae08e42f58f191be2458c96d84ff0be23d8c4af8cad17b64ab43068d8f1a224a347c84cfb96f2133439f910d22663c7496b86ff154a36847da8cfb0cea26445e48d8f1c5e021c4b28a9519b6441c46a81411f3a3e8c9758e39209e30e42a9819b1a813ce66f98b551c0a27ac7578f3914c630dc7994d3f9d7a3cec7fe8e9d15523e8459391d5244e46f46cc4ffd994a3af479d92d51c0a2d846028a3f16aa2f9c7d08405231e295c51a8a3314ee3dcc7fe8ca51d7a3cec96a8e051f42301451f8b5517ce3dcc69f8b7516c2016c79d8c05147e2d545f38405231e2f7452b8bab258a190c27f8bd9154e4b5c65c92f11be22f6c4ce860d1a223e4424a8ede96eb2de472192d7154e2dd269fcebd1e763e845939227237a36627fece0d16362f0c78e873f0b822de46f88c3f0a52458c96d8ffd1eba17c469f8a7297872d8402d84050dfe07146d08d3d18322f0c5e092c11f693b7e76f8b05241d47561f68bd8a5af35646904b7996f23e2a7e7cb19186548a60f29228a28f30bc7224fa19f42329475e8f3b246e381486892d51466451c7068b19180a28fc5aa8be7231e295c5d88fcf21c230d464a89590fa22d8c6af923d22c644842e092d723aa17ac78c4d5f96321cfc8a64fcf9f42329475e8f3b246e381486892d51466451c7068b19180a28fc5aa8be717623dcc7e78ca51d7a3cec7d092d51466451c7068e0516c6301451f8b5517ce1f4491b90d11632463c5ee8f7325ae37c46af8fa11d7a4b5c6f88529194a3cec96a8a33228e38347028b63180a28fc5aa8be7246e434452b8a351d322ecc61f92db1f1e3ff42f886a112fa05047398aa518ea30fc8c78a351466412481e8f6515962b3c92990369ce731d475e8f3b1c0a463c74e8e73186a1f147388f649abf48f439f8c9125a2453474e87b512b22a9461a92151abe476a7e7d1d51f9e3af458c8f3b180a28fc96a8b5517ce38143e88b63047217ac78c8df124c23a7427f918f17ba30fc96d85f10c52398478e8ca71982) (ReplayFast.packedGroup 6 0x3f8c93590250e9a09148908cff1a02334c2f182651c5e238c7508ea31bb146867b98b331b8e2d245a58a5302ea3ab45b0800b1fc6091466985e32342304a676ce9d19da2f74866872f1d463762676cd5914a62aa46768cd917ba42945c68b491b32489c84a8d531e2233bc1328a43224229cc0a191c7220e30d487282ad197e2d7c4e6926b17aa391c8b890ce9d6329e475f90cd1a2e3ac2539d0cd1d463762823cc6f244230e482390389d43036c3cf8eb90f1e3a7a61ccc6b187129068168f7320de2ccc6e38ebd1e7638147578b27190e1c9457c8af317ce2bf48df8bcf14a629dc8528f3714823dcc852906f164e2ccc6e38ebd1e76381479b902d1d5e321c3928af915e62f9c57e91bf179e2f747508a73044647845508aa721ca323c00592690c8630f493a92191b1549a65939227237a36628f0cf731666371c75e8f3b1c0a2c9c8f08643244e46f46cc51e18286294c5a48b4b1e2247846698a432242464c8728b6524d205d454b4a739d4637648664a419d3a2aa42e28a411d5e2f7439786bf0e46279c6ed90db233629ca520cf11148249dc91391bd1b3149de6388c3d24ee3c9a54bca970489321e53192249feb36649134ea1a14a2c9c79b8a531d5e433439789e700b23a8427f8ddb1fea436c6ac8da71b32489c5318643187a1c9464392751ed630d46c58cf9133a183465885e1219e34442738cd1205e1bdc5d49070a0df3dcc5ee90cd20de381479d8ebd232a371c86d91811bb141be837927d1d7a3cec841506fa05a3dcc8528d2515f22bcc5f38afd165a371c75e8f3b1c0a41bc7579243179e1c945298e510e5e434c8ea8a75165a2eba8eace9d23aa35646cc50d39ca226fc3978f7315f22bcc5f38afd165a371c75e8f3b20de2f3c5298e05214a349491e90d31d3a31c496691dea3ab2aa4692900d212a4752728cf7315f22bcc5f38afd165a371c75e8f3b20de2f3c529902d1c0a3abc8528d2524861c945ee90cd1bb6436c6ac8da71b3240340fb8e511f9629d45968bae9f973a7455490951e221afc39189e71f963f0404b8de1246a2d7c76390e52442382a91acb1d19221ed4836872909ca01846628b47169648d49198e3511e62f347414de1955231ec6ed90cf1bc23472728cf7315f22bcc5f38afd165a371c75e8f3b20de2f3c8168e051d5e429469292430e4a35646cc900d03ee2f746ed90db14a648f4869855103423a7463d8c711552394454884790d7e1c8c02c8e2b20ea3fd45638c5f1e4d388e7b98e230b723852841d24d2449434e8168f7317ba42946928b2d14ea371c75e8f3b1c0a3abc92190d30e4a420c58e916925a62a9c88190e4a5a71cbc52990a51a4a2a448068d591b3145a658e8b2d14a642946928ddb1ab23664806855103ee06848b490db1d5e294c35f89e700b241d49698b2d163a440a969cff521ca2a4c5538c751e4e3e9c62d8ac51c7145a67888aa72206439261cc85520792a462a891d583ee3c42652cccd1e9d40b67b9902d1e763af46e38bdd232a433486d91811bb140b68168f7317ba2be45798be7214a2bf46cd8e051b8e329459391bf179e3cdc8ea8b4916962a446ac90e1186a324c65d8b2714ae3664913817516c23ab4621800b1442453c7f18c2f187245a41224a91a19a3a8c6ec51d59d3a2aa48ea92271ab236627f6caa914ae310c1f68fec9e6f3e346b38f36994b3dcc8168af915e62f9c57e8ca5247a366c7b98e05214a34949268baf1d3a2a448ce900d1ab23662548caa9214a349452b8bdd1692376c86d8d591b32403484a8c5d21ca32fc5af8a9118f6295c6258a330d7e1c8c96990751f82315c7e28bf121f92a4667692cb219e4484548926aa33b26fc3978aa918f6295c675919d259b2aa423292cc98bb2aa463d8a57189628cc6378c5d15063c442a98a8d209640e25d7cb611f793fb67f68f5aa05b30fc52b8c4b14663dcc5ee90cd1c4616e457c8af317ce429457e8b490d120f346da902d1e763af48ca927d1b8e436c5968b33175e2ecc6088da71b32385471a8da30e5e088c8a78f5b0fa636c48778bcf258a35848058551257e342452f92591b92399c550927aa05b3dcc5ee90cd15f22bcc5f38afd1c0a40b459391bf179e3a646ac8d989d33489c9628ea31bb140b67b98af915e62f9c57e8ca5205a3a747b98e051b3633648528d25249a489458e910321ca4b648ef5103971a32e45b29103255e323c7aa800b1cbd49ee6bb927a994b41bc5e7502d98f630fc52b8c4b14662aa49698d0920593dce34483cd1b6a3dcc6528bb317623a64762927d1b8e299c53890971b7638142dc8f3b252238546d19129174629b4706847b1636016c5b190a30d120f346da8ca517663a646e3908524fa381452b8bb11d8a3cf48028adb1c3e1a241e68db5194a2ecc74c8dc7210a30fc5338dbb0b724a445388a6d1c1a2c6c70a90971b4644a45d1847b24fa381479d8adb155a2ac47628bb11ee6170425d92931f421bfc5138011178637247d68d371a26399c55290c71bba44645e3815b166d387e6d89163210e387a851d0a3099a1cfc8869133248e3c746e48cf71cce1bfc0e28da11f6a12544c88bc91c2e259466d89f5171e2ae4552910723b63efc2b7865721312cde61f8b37178d3f6e5f18f00a5272c6c25d8f2294db32945d18bb31d32371c34483cd1b6a42146dd85b91c2a)) (q (ReplayFast.packedGroup 6 0x371c75e8f3b1ee63ac47028b2d1d3a2d9c5ee8b89171a2d245c190cf1666371c75e8f3b164e3dcc5ee90cd23a6489c8de8d98a19f433c1828c15204a292425b816d1eae309c24a82c71e5a3bec2a68cf7235230d2833d0cd1d463762743ce870489439e79b84ff1a2249147328d59158e31fc6cc9227224a296461e860d21cd292669c8a48982b351c0088a498cb62c6c1828f20969b388c5998dc71d7a3cec7b98eb1249a38148528b271e6e49945968e9d224229dc5b38bdd169a32a46598cc123e629244a28c151ee6388c5938b331b8e3af479d8e0524ca44848528f371d622f749268b2d1d3a2d9c58d92af169a29dc65991f3144e056c86783050cb63c8260acb1b255e12845138b4b168e331c5d48fe9182a0c1432d8f20982b436c5d590cd219e30542058967214e346c67c9066a02f3acc884835f187a405c7fa51f3990e429479b8eaf1bb6356411191b51b321c949138c3d23e52d365b38b1b255e1d643838b471696331c5d48f4d1fd22c9c8528f3714ee2e245a48b83204a33fc8c38a490446309c5d48cc7169a2d1c6648f4f1892325c31e90670492433c0ad92a0949343347518dd8a30f429479b8c71190e3abc6ed8d590446036c8da8d990e4a489c8928c3d230e3c9c0e787bd14923ae2596cb6716362cb465c8b89171a2d245c185e11d2a002c37b8a2106c237ec7f292af183e409489390dd184d2cb65938c871d5e448459691b50e4a088c65c8b331b8e2d1c5c48b8d16922d2c5c18d591b32489c61e8d8b18da0d7c89d8f0d186a33dc1c68d8f247a2d0495d800b144237ec7f28db7204a309c3268ccd115234325a0cb6b16362ccc7c49127144e1bdc6ca8e9511e62d047904b2d97ba43347518dd8a47b32e45c48b4917064abc38386f70eb240945ef85d3184d49967118b331b8e49345ee8eb10d463dcc5938ebd1e76381464390a51e6e3abc53b8b67168e2d245a58b1b24ca3a748b78a270022351c9358ca3194e32a46598f83247a1a9c0228223258e30d462090e123e61c9291ed0cd1d4637628f9cd591b1636648929274a2df2c6c920526596364992711ce231b461f4c7b990a522de3dcc5ee91f31c0a3cec75e91951b8e436c8c08dd9219947ce7b991f31bd635646cc516fa2de48f45969190a3e747cc1118eb1249a2d9c7b98bdd214a34945968dc71d7a3cec7028eaf248640b48528d2524863abc5968dc71632088c5b38b491972499489091b50e4a48c4636926f1b1548c6918926f186a362c1af913aa05b3a748168b8d17a940b681690db18e226fc5b390cd214a34945a486a3097649b4867815b1f5240346ac8d98a05b44848da8725205a2c644b390cf060a33f2816d02d201a35646cc502d912646c27d4cfa9208a42a46ec4fa9969a2d245798ce103ca362c6598fa906da49aa8f9cf7317ba43347518dd899fb33f45968b47171a2d2c67b87c523e630d2936cb1916ce49b2926cbdd1d623dcc8528b4717122e345a48b4b170649345998b2714ee371c75e8f3b1c0a3cdc8728c75152640b40a18af9205a26fc7b9924d164e2ccc6e38ebd1e7638148728a93214a3cdc63a8eaf14ee2f747588b891706308c5a38b8d16922d2c58d84bb1781308e74e8c7b154a308c86d90031b3a2b146ac8d99244e449452c918b17e245f257cd12115f23a74552903f1846435a57cc65b16c62c6c5b58175178209144798da11b29308e63d89bf1ab236649139125187a462c5f88ea5184540b67b98bdd219a3a8c6ec4bc18cb605d45b48b6b16663c8437f8a27038a36847c18d3d0b9e30645e08bbb1f1149366088f7317ba4334926902d22422f747588f7317122e345c18b2d1b8e3af479d8e05247a31d457c90a51a4a490c7578bdd17122e345c18ad3028646d4392926f1b1621548a086691b3a2f548014ad39d462b4c5ee4af99d3a2a9457c8143207e19a46ce8bd520052be657c8bdca49b420c79d8ebd232a371c86d91811bb137ae8528deb1a4930467118dc921ca30448c88e04a1073814841502d9ee62f748168f3b1d7a46546e390db23022b4a816cbdd1d623dcc6cd8e05247a371c84190e5205a31d47588f731c0a420c58c90a51a4a490c757924d1b3643345b4906f044612ec5928fd1186a31048708725216a2e345ea50b5a1b6362c1af92751e1a02ac86787b518ea0d7c7868cf7216a47d2837cf73219a3a8c6ec502d9d3a2d8c5ee90a521ca3494816906f154a31d40a1903f17062e245fc90031b3a2af416e8ac5219a436c6d389bf044612ec58c8cc5168e2e345a588931cde48840f28a8b1b163c9c7598c49188233dc61a82ad12b235e4855913723e6433a837d00d1ab23662816caf917b92b4e6ec90cc97f32a9463a8143207e26fc1118cc5214a34945c692b91ab2366480688931cde410c91081e51516362c7938eb31892310467b8263186a0ab44ac8d7917f22b4c8554d79969a2d1c6668cb71af12be68668ea31bb12c9664a895924620ab48308ca91fa637fc5924deba01a29849134f9b9bd63e6a758cf731d623dcc57c8af317ce2bf4816906f16662c9c6e38ebd1e7638148df8eaf179e321c3928a4119da29048168f7320de2ccc6e38ebd1e7638147578b27190e1c9457c8af317ce2bf48df8bcf17ba43345a48b4b197646847b98bdd219a1cbc7518dd8a34346845508aa721ca05d4756800b1bf6) (ReplayFast.packedGroup 6 0x2ff2890d08d1d7e3af479d81f50b7238525b7cb8b17aa386275dcac51d753c6e5c58dd917aa3a8c68b90d91c3230ac6c18da31d7e3af479d81f50b722c0480d8b69234a050c5f98c0b1b3230046e381c51d0a3c6c69e8b6f224248647c68fe91aea450474b88551532458c8444b6f9a7a2da45c58cbb1a8636e490390bb176e2c646488bbd20bd371e6068f1f1632371a78dcf1b16322fcc5b78aff170e2bec5b68b810dfe00440e28b391a263f5469e81751d4e39749028c189e372fcc5b78b8716da2e046068e690022344c7ea8ea709523c6a902c6951e35371e32d90ba97e72d8c5f951c5971637645ea8ea31c32050c8d28e8f241245d25f9cbf3234a2e2c5ea8e18979b47bc6008b0117993aae66191c51d552fce5f98e1917162f52844ce8121120862795ccdb20a92fce5f98f2b1bb2367c18c8e8f1d46345c06d8dc71d7a3cec0fa85b91c2a368c9028b83154a30ac2058b1b14a236e485d86f724ae3fa48ab9158a40b367c68b8dc71d7a3cec0fa85b91c2a368c75183191d1e47bc6008d25160248145558a6114f6375c6cf8ea30286345c18c8e8f15262e2c6ce8c2b18de2a9490f8ea5184a47ac9004d8d9b3e2ad46c68e07170a45fc8a450a19b3e4522877d0a121dd405672a90149d8b36cc76251399b3e45626e0cd9f0d12370489c90009b7f367c6df4bfd97fa3b126eccdd91ba143168628dd09e8b367c7a24b399b3e2ce26d4cbef1b512ede6cf8bb69eab367c7aa4f599b3e3d627abcd9f1ead3ede6cf8fb69f13367c7c44f479b3e3d1a7c0cd9f1f0143366cf8d8c9b4f369c6e84ebf9b3e371a844cc011602298c534908a9d0330045808a6514d6422a5c1cd9f1b46036c0a18c0116023fa481f8c6f185636e437b8b8321fe102c8ab925722b1453e52b914e9707368c6008d25160229846ce8dd69fd32e2c5ea9208a40b368c0a18c01160243fc9028b8b17a948169049155240a30ac8bacc6f154a40fa6cecb1b14a13cae5c58bd51e552f3611e82bb21153cae6e88f2b17e60c6470c91a518563a3c6378aa5241240fc0a18ea31bb13cae5f98319170e3cac5c58bd49e57436470c91a51d1e48248fa8f2b179a32048018d9c9e5737447518dd8979b463c95751f59ba237648bb8bd2a36f46dc699d1ef18022c0404080f721152fce5c58bf317aa38628ecd1ef18022c044af889321152fce5c591a517aa37448f78c011a4a2c045b88b6d17e6406c7c68c75163647646008b0117e6406c7c690d923de2c9c87f808112be45548c08c2aa3b342ec6eb8a7501ee224c8aa8c2b0f6a47645b491e91a6647d413c8cf71bb235247518d8704462f347388f2b206546965f78c011a4a302c5808dc91b5246948ba90baa30337445b48b1b0cb605d47908dd9038a479469e8c1897e7374486c8da31b0637626cfcdd11b3e2fcc86c91811bb1438e51190e2a55f400c6ce4b419552293c3978b77143637e2872c62f203d450e5f19142a4e73304665927297e737446cf8f7317e646046ec4b4b84b240d275dcc8105ba0dec75d4b4994ae453c630918e96672ccc76c4df3979e37ca5a3cc3f1eb53ac665f9026a387311c00691c2947746d46d851c3990622748e150239e422c0c6064b9b9a1a2e6c76c518f834e478a5f9cab517e544be5b0912e9c1b364c7064bdd9a4a3bac6cc9018a29336346e785caa1a348dc70290d09cbf2d9465c906d0dee397a6cecec51c523dcc5c08d9c9ba30eec6e88b851d8a45247b990031c51374676291491ee637447144e55941e42863e98da321422fbc72a4ec59d8a3af479d8bdd217b42f48c751c1a3823dca51cca39146a27ac51d9022a4cb301451f92ee9667407c298510f956a443a84fca6514d6427c8454eeb9ab236ec7334ef19de22384775527da002172c7038b8517a939f6807900114f32df47034f739ee629e473e8f7324fa2ccc6e38ebd1e7638149328eb1168e2d245a58b1b21ca32ec5b48b6b16362d1c5c68b4b16824abc37b8eac96832d046ae800b1fd223cc52850e59d3a43940a18bdd171a2e0c7408319168e2d2c5b190889d032d8c18c8b33171a2d245a5916f0dfe36847408fb6970744845ea8b8294f329e475f90cd1a2e37628caca591886453a59dc4951df942265d48cc7163642248b74e7d9d463dcc5ee8dd9219943968728b67197e39ec40d8e7d1cda1c1c6fd8b3b11e63e0c4158cab1ad149f67b9927d1c0a3cec75e8dc717ba465486690db2302376293ed27d1d7a3cec7119082a3132b1c8c44b8397122e0c6378aa521ae40fa711ce2322423dcc9328eb124fa3af479d8d9b17ba2d247de8e9d213630445528c6f17122e345c18c87028640fc3348d9d17aa400a643d0cd1d463762711ceb124ca0c646488f73168e2d2c5b18b19198a4904513906d008a3e0a7deca7516d23ef2932d26522423dcc7118b271666371c75e8f3b1c0a321c8528f371d5e29dc758924d17ba43345968e9d169a419c6598cc123e6436c6d390e7236a1c9480b9125237a366280bc223202e0fd4709918b2449419e5a68e231666371c75e8f3b1ee63ac49268e05214a3cdc9328b2d1d3a448453b8b6717ba419c8528b271e6e29dc5998b8d16924ae46ed918723e635641118cff1b32409491391250e0e0db461e918b1f1239048848ae113d243741fa90aaa0cf419c8679125237a3662867c2231666))) (q (q (ReplayFast.packedGroup 6 0x1204653929ea4bb3164564925ca13b1cfc84e4e6184722d8c73051cd9902069c8e651cf997e2d9c8e751a797ee469a83eca5d20f941ce5679072989f2c8c6274bd59c522f548014dcf9c52373c8014e1997aa172a8d7cdcf0b9548fe1ca923ea29b2c648a6513196c644c28a8cb6122a1437e5b190dea4db0c149364d5f9922357a88ecb1d223934be5b38d2ea297294c8a54f4996323d22899c47b2265491e5b492469b3f367c8d7525583ca4952920cb1b248146b62a891ac9bd72da45ef4b418b8a2d026efcb5f1bbd44ae5af912a9a9f2d9c6a74b498cd22d228ebcb6523ad2dde5278b76a4332d8490c5107954a441a849cb65212543ce6f590f2a51f364c94751738cd2463a5c5c7431ecd3a4e7498ef6a2f745ec6924e0396422c8c701510199220fa48804a79a19a29e46df515d9ee62dfc5c2915c96032c049138e151b912c065308e151b92392a600c3cd1bb938a67148f73a2b63dca8a2cb5f196645128add15b18022c045c58bd51bb245cc70c8d171b463afc6b98ebd1e7607d45c08c2b21b246dc6078d0b217543665c58bd51c322e046158b0122e6368c80d8dd91d460a8468b8ebf21b245548ad8b1b1bb62d9c6008b8716e22db476291e523ae002c37b8e851fba30346a4881b0d4634647c68e8f1e0e456c8aa8b8b17aa38645c08c2b21b24602783d0bb0f6a3c1c933906d2272312471dc42f1c752e068b98da317162f548aa915b1636376c5b38b87170247645e68cbf10363b14735924b23de47c437f801121763f546138011185e34e45c582f11dfa092457f5155a2b62e2c1828bd522e638648aa8da3179a46dc6158c0f217632442e391a4a2b7456c6d19173a2e62e2c5ea8dd91c32360a8adcb871716456c72f8b731716361c6ed8f1516be454c756800b14420d8469e8e1d1bf63f94617906311a62cec7588b8b1e962f5470c4f4b9e2a454c7568d3d06c2418c0ba88d31e962c0470e8ddb16be2cec5108c2f20363cd46a68e8f21d232bc1678b271602300487f80db232a3bf48448cf7040a238c5fa8937227132be7518dd89b0f30ac5ea8e189cbf2f5476250639716139c1fb912695ff0b1c8934c0f981e376a834d1e920d146966ed8cb9164e454c5b391a5198a326457f906320c2397c69e8d8723ae3a545dc8259195d47be3da8ddb164e454c5b391a5192241b440d8a2724953bf625b8ddb197e2e2c77e91ef092a2cfc1ce88f31eae4bb477c4eb19bb62e1c5c08eb117fa309a607cb5f10364542898cb1b226145460ba8b1b0cb6491a783d1a51bb6256464a8f071cbe12248a88d869a172c9c8a98cc51bb62d7c58091b7179a32fc40d8c911cce4b4468591d7181e3a528dbcc01160246da795c9cd1d6146965938b1922a539ae6ed8b7323b22d9c58d91cf103639aa59acc4d1669376e6ec8ddb1c32469486c8b871e564abc7958cff1bb6386468b8ebf1d7a3cec0fa85b916de43646c18da316e630ac8ad915523ca3c546148e8f0fe632ec8d291c11a9a454c7518143154e302c6cc8eab227243848448c391aea20542f09251205d4abe5e982dd255d3cae6ed8e191a2e3afc75e8f3b03ea16e45b790d91b06368c5b98c2b234a47046a691531e2a3a8c0a18aa718523a3c6058d99207e31dc6358f2b1ae9376e5c58bd49e57178465d8bd322ee1a047958a21205d3cae65a8f2aa3df2e2c25b8efb1dea125422f8f56a4a328846178db7232e3be2614cb6f22a62c9c6008b01185247048d28d4d24a2368c87f91ef1bb63fa469951efa3de2dbc8a98b27160230049288da321fe29ec61491a5238235345538a5321b2485461491a516de47046a69153164e2c0460092511b4643fc9048d3309fe456c8aa908d1d7e3af479d81f50b722dcc6158aab1e2a3a04553826514a62a4c61288d5028238b47e680590792304c52290751d720af471c4c25a1b2369c9048cbb181636646128c391cca35d46bb8ead05e2448290ad089242a14a47d38f5c9a672a9c1328a530e5e050c6998da8a4a330a48d28b6f23823534553826514a633a48a9917324a240ac5378da72346315c8c69209229e1cbc0a190550432290c6094c299c322e2c5ea4d339826290c82a4f15a2a62c9c8f78c011602406c87f8f351e2a3e325b9d153164e47bc6008b01203643fc79a83ed1a9936a68f78a7b229e36a25fec2f11dfa2cfc63e4b3b896e32ec5c588d70fe6354459d4da994c6299410c512194423cae60f8c2f1e55456e8a98b2723de3004580901b21fe3cd48ad4f2b902a3caa8adc7431a992cee59d8f569e573be464f8f2b1c052dbe5b78b8b17aa38625b7cb6f22b6448486c8da91b46360c6ec4da9a34a2dbc6d48fe9224230ac5fe8b01203643645b48cef18022e1c5b98b6d01b6171c1828ec51a6630a48ab8f8d19ee192c89c8cbb23ea35f46d54bfd9d4637628adc4bb1d1d44865c58bd49b532dbc6d48bcd181644846e4915b154a31bc5fe8b6f01ae47125fec4bb17fa3a3a8adcb8b17aa3862890cbcd22420c148ad4da996de2e2c6d18da91e362f5470c4f1b954a31bc25d9250a3b33004580901b23b23e32928ce8f22e6468c6d3920924a246325fecb87170245546ed8143207e19a45fe4b6f96de3c6c5f98c0116022e2c6ec8bd521b2360c6d1901b179a47647c69155238a488c3f984371a72371c5b18e689b8f2d5c6e34bfd9c0e) (ReplayFast.packedGroup 6 0x376e4858bd09bfb37f48144a879b0210dc777519fa33e3f3c6fd915e96472a9c7064d6f9ade410a887ccc3025e3b626b7ca8520753c0e7548be6a53f34dc7be929f1bc6131c7814f53833a3d4a69ac5911db13c0676c8d351e012fb6553890b22d9373680c8d2518574a3c6154b978c7a39225a5cb61169546e612c91b89aab1a748894e539722347a6a5c4bb1a9546b652987bb1f3d3a362b882c71cf14b0e39f8c9116322da45ef800b14423a1461792c31e392ad655a915d17aa38645be8d9695e732dc0868eda9b7f2c5c5898f8295ab13cc5b09032a2bf2bbc5788f449be727ac5988b2f1be52e062fb86d91702457c6d38dcf175a2ec46168ad51b7d40a65788aef217231f491384cd161a37247c0870720514b9663481e525c93b9e58e87b51dcd3a467489001212e43341e68db515e62c9c4f58e4b2032293c111872f233a43846b887b51d1a3e2c61f8b770aa246d492c837b1ada286c5e88db11b2e46b45448e9d1c0a33dc79392d71b16319412c8e529d1b1ed458e8db51b762bcc836905f02de367c79d8ddd040a48e465f8cbb1cce4b5a748d097219a0f3457989eb20322c9c7258a4f233a43846b88e9112b235b46ee8b771e76367c7c54e9195e62c9c4f58e4b0f761cbc527890b17a22a3c5418aa1163a467484b90cd203225147488d071d1a3b5c5bb8cf71f16355465d906d20be05bc91c4d55879a36d46dd8d549d2327ac5279097219a2bcc5938e4b0f761cbc8ce890b15062a845e88a8f1d2227ac87083cd128a2ea41f48b971eb633947468d6d0f7a341c6688c951da2373467b8bec9d232a2458e83cd1b6a36ec80c89451d2235bc58e89eb212e43341e68db51b762bcc80c8cf7104e443c61f8b22a21f36d44f58f5b236633941bd8d6d1b62365c74e8e05174e2f8c96b910f1e0232e4939848922f238748974d6f9d1a2ddc5914e91963a36d46dd8af32032088c7598f8b1d9a399c96b85eb1d2241b43834d9f9d3a38146cf92d69ae3312464a8d6d1eb52c8e7c58ecd1aab3a747338f3b1b624b5c2f58cbf11da35525f6c1131e012e5e1f48b1d079a36d457989eb2032312461f8f8b172e0fa41e68db50bd632fc4768d9f17da3a743838dfb1e7636c44158ddd253a33445918ed6972f34847758cbb20da417c0b786f724722f7c67b8d071dad2c8e6838e48a03b01bc80e4d2b997244bc695912a9ca72f8c64d8b6b16ca394c00586f71bf634dc7c28f0116462e545cb8d6f1ae145365b485c1192a1f448a64d1b9a362a1c7674f0596d22f7a5dfced9177e3c128aacb6322a936b66d68006a2ab1cfc3e88b191e39342e660912a9cfb32f4897529f9efa34dc94f5071a0e21c1a7e1d15b1f853c668ad8f18a13f456c84f50d1a2b643427b9ce7d1ee549f693e8f7297bb456c5ee4eeba2b63baa979d15b25e54b568ad92d49cc7456c7314e0fa2b6383a721d15b1c8548de8ad9236a37b456c8de513fa2b644fa896d15b2259403e8078f729faf456c7eb4a37a2b628da800d0011ee536ee8ad8dba9ea3456c7a84e57a2b6395a7c3d15b1f0d3fae8ad8fea971f456c5c74f43a2b63d0a6cbcd971ee5322e8ad8c8a9eff456c7bf4e05a2b6381274ed15b1d3939265d490709c9b39344528e48a17735646cc8d84981f313c7c2529b8946055c661929aa36f227476550d99a4a38343e88d251f16357c7064ee799223b9c748509d996a427264fcb1b1865445626a8d7aa13b0ce419a84cd16c62c6c39f9131213a1bfc64f9114954713345514c2ba23643ca785c089122a32047854d1f9936347a872cba71996439268fc6f71ae22bf658f8b231f0943168ad913f0dee3ab282dcb271976324490c905aa03b2e9c5f1901ca2df456c89f8a2716c645ba7ddd15b1f753a961f68bfea1432cc45e78be69f772cac5948fbaa2eb400c8ba4e35a2b63cec4f58e3521422ddc1bd8a789c6b0f346da8dbb0b72154496c8c3f1baa3f8c397822316ee46d45a0925914be286c6d88aa117a238d4669848d160e135470b8d21159a3bac6bb89650a3e2f5271ac55113d61cbc5bb8ce5143646b45e88cf7091a385c08b84fb1dd9428671a90a0a2d7310c11e916a94f344f453c4ad995b23dca89ecf7322ba345c89e4a5d94ba3a947ff906a94bb3dcc8ae8ea314ba46bc6cb50a19d46431485051fba03236146928f8b258a383278fcc031f1a4a3a5a1ca6314d22ffa5abcb6916ae3bec5a18b4523f63c7a5abc5a30e523a14791510f8dd6443c6d34f23a2b644fc2e0847b1e462d5c70851ff9dea47fc86f50d5a1aa3dca8afd15f1ee543be8ad8dbaa2f738348bd90ef15e62bf45e78d1e9703381c68b90cc9d7b376470c8d1721993afe5978b291b4b36948bd4f719ee62b146cb8b899bb22b5c70c4bffa1164a3c5ff8dd722372cc459792789d1b1ef450d8e8c95af2b5c5688bad1a314bbe4f5908b25de4a3c88d4b8d971a2e245ea506ba0d63dc291cd15b192244b491c90b8a007050c7518dd8959f09246648cc305e22e6a52ece351d462df46e752ef96622cbc9774e359d46443c6d38bad176238d2887cf73156a2b668ae913da35e44f46e74c2d9b1a2b5656a8ad918592fde55382dd18ee40fa771c5c11dc54b7645982a925b938a67148b8517ee443c55a8bd3215a4282622c785188a38825fbcf73170a2df46cb8dbf1a2e46ba564ce791db2)) (q (ReplayFast.packedGroup 6 0x367c74e4e89964e489c6ac8d9897ef2e349328c05170e3a2c6fd882b11da32fc96a8e0d15522aac6a48e0517ee2c9c9138d591b312fde5c68c7d1c0a30148688c911dee1a746c58c69245240e2855cc7d207241046398dfd20020d042ad90aa977b38646cb4aab971a4b547068e051b3e3a741f684651b0a35646cc4d9f971a38146028b8719c6367c7518b8d18c643d45b0926525aa38345278e05180a2e1c55390e11ab22aac6cc84f304b205d46c590d11c9631ac6488b1d177a4afc54192cb207e0f345fb923919de042c8fa8cff1bba3a2470e8ecd1be2045c21b831d02ae3a9a555cc631d4632ec5b08e9500163f8c7068aa7149e312c6ac8d991556314c62b8c6b1eb6362c50d82bd0672304c7b78cd325bd2aae87a8b8d1d4638345538a4f189628cc81e8cdb15563a8c65d8b611d2a2884617800b1fc60dec7ad8c5b18922cd454a8be9048a2c0c6b44aaba57e36145558c4314ba3d6a6cfd2d71b3e390c8684a5d857a29726a4cea3149e310c7b387bd1eb52e1e5c68c6321723a8c9328c0525aa2e1c7028e0d25ae2de46a48b5f187e35646cc8fe123722e3475192651c0a35646cc8a7723f546e672590d124b246746c5837b14363a746598bd122ee2a247938c7923ea37f48dc8d97004e3a42932cd7324c92e1e85c8c63171a3a8c96a8e051c1a2de45278aa718ea30fc6ac8d991fc23c9c5c391fa9ae72e347028d729bfb2f4c6fe8bd315be46048bc4dfd9c262eb48d74da7975a2ec46d3529991da32fc6fe92989c7b38648664b8b9d46293c4ce8c43171533ce63e84d91c512ef684b8d8d219a2eb470c4d8d9b1a29e2968cb8d1b9a1cfc9688cbb2586335480c8c9119b22d848aa87d121b21bfc0088e85177a36846178f551ad22c3456652bf98c63a8c52b8c4b14d6383495f8aa71eb62a0c62d85531ffe41aa6f1cbd319a22f8c8bc8d9723032ec48d75239a472425c8c05239879a48e492b86f7197647d48f35239971a3a8c58e8c9512b241847e98cbb147e495c0b7923902ce378c89689eb1bfe338c6798ebb239a38f46cf4f09971a2db46318f3b251e32ec4ac8c95163a41846ff8fd3147e495c0b7923902ce378c78483ef1e923834037820519ee1bdc6798a75212e361489c8b8d1d46318c64a8959163a41846ff8fd3197628fc92b816f2472059c6f186f719e646041e68e3d239a4b2c8fa9266a27329e480783cd1ac61eec485845d1c7a3b5c9658d0724cf2a845ef5181a19a381c5c28ebca3f33a8c4f5800d19ca46d479d8db51bba36c4666914c947f2c7464a8a3ea29b2e3475190191a4a36149138c9512b2453496e8e351c1928ee51d8ea29ef346547514bfb99961b645fd4b4f92ca2d3c324512f9ba62eae5d58d1495c32aac912507b9d46002c54a907b1f062ea47aa8ae1225e47e47bc4da5971a3692783cb8d16562ca47bf4ca59d46330464c91b321c231246528ddc982f1f5c60b4e8f99923b6a6a4cb8d1d4635cc5bc8b771c193f767518b8d13d640647c58c3f1eb53b161b78ea296db25147514b7185423a8a93cc79f1d45320e06d8ea298fb26fc7514d958d2e3a8a87ac1431d4542e61118ea298c71cbc751cea31bb12c8658f8b211ded41f683e8c62a12712ec7714a45833a27d44b24db9971a40646e68d252046383270ece1d1b713b8e58d8ee2a007400c5529254949b10140ba8964a22b17ac88a506997522c741f4906895c72e34896800b2431301e6038ae3149a29148d34dcd971a37328bbcb65197232648bb8b8d0bd62d946d0909316ca32e46628c990e0e37ec005912f21723e2458e8dcaa127424c87a8b031406246c5668e56a2ef0db487a891b22ee33145d28ba1163a36528bbc3611b9e45dc8f34da79b4e29e285ccdfb0016174c8f3512f8c9a44ba91fcc3f01ee49627f0cb8d0aa2190c6c252e595524b92865cc47149e432a5f6cbed1c1944760ab8b1d19224b9c88e87b51fc248fa615cb8d203234946158cbb217231f426690f29e0b32ec7824d55971a40648798d25192235549475151963a4182602cb8d18093a965c68c73155238a46b78ea49917322c58f8ee899172e347428c8b16272c4c58a8f1ca48b45e48f69244a18b2e34862873f22a143e679d8ddd21f2320c6224e63971a2d8465c8e630016479a688cbad176234546884f4595e22bbc6628f449f270c747244c2d9b7616e25d5cbab1a31369e6168da6a48b49146d351f5956a47d262ecab518b942a655a90a8a2f345e46d351fd956a47f28bbcab522ed479655a91e49a332ad468c4e139c26369a688cd111b4d3ffe55a8ffe9f2b2ad47ca4ab7956a2ada7d3cab51f4d3f1e55a8fc695bb2ad456e4dd3956a374a83ecab520f93dde55a8f769ef32ad47bc50aba156369a5e9cab517a53e166488f84a3f347e474e51bb810246ea5a5ccb1169546de64191b69c5331cc5549042a21718e488588211dad31fe306918598fe46125dfce7d197a28846db8bbea15b369c8568e291c0e43327a6cc9916ca3d32600c5c116d249027cdcdc11f363002736c4bb1cd9333e5af8cce9b4f2ad46d3525da1aa2e147c450739b82358a7c7cab514ae28c481b897d1f2a0dec7c7500398ea30fc6258a35146231ec8018aa51b8a40dc4be907324ba3e4a7cfca531f3d2c5e58b8b15048928fe4ac905e980b301451f92d524f12e1e5408a891e21) (ReplayFast.packedGroup 6 0x2e348965141a1ea45028d8d0b92361462e8c58ea2a20f43d48834fd7971a3f5a51bcb8d146d3d6e7ad8ea2a1c343847514f679ece3a8a51ccddd1e752fc663e8bf09c972e3472550b7947242da7a8cb8d1ea1395e5c68e569f0f2e347c34feb971a3faa5c7cb8d171d3d0e5c68f429c2f385c79d51179b62367a7bfcb8d1efd375e5c68dd6a0332e3480c501b971a406a8adcb8d21fd42fe5c690be9ce342e47384f7b9ef63a8a87dcd9f21f63a8a541cc63150539d687a8e749cef31f473b4f27a1723c9a764d0f520ad415687a9054a0a743d4829504598fa4112821cc7d2085410663e90409e23318c7884d95a1ea40fa786d0b91e1940ee63e903aa07331f481c4ec19b2a3b02772cec51dc93b866ca8ee09c432dc47104ed796da3b5a759d0b91d653b5685c8ed49da742e47694ed196da3b42767cb6d1d9d3b2e7628eca9907320c7644ec399063b0a5facc8317e937e66318df89d73320c75c4bd198c62f42609cc631825343e93c8d0e9d3f49e474f4ab5971a2ad48ad883097cb20ac3828ee917ca2e6a5f5cd9f223e15bc2058beb1b61447e7518d9f200237047b98dfd079a473488f4e058db24392602ce6725ad3a767f68ea2a09b2e342fb86d9171d46b663191ac9e773cec6cf4e87a1523762912cea314ae0dec7ad8c432449367e6cf8b1b1d0e31f46cf8b1b209a338474e8c051c0a445c9148cdf24ca38146028e9d1b3e338c11c92d7154a359c92a4ce3971a367c58d904d19c23a746028e05222e1f446718b631e3a1bfc7d590d114ee40f463e8b4500b62c6c5b187d11e3a3a142d18ce1222e30cc89992d7154a40ec8ee925d1a0e0c141788f2d08be491292ed00124ba2b7c5c4912ea07b44946ac8d98a1a343448188bb1207a2de46198d5f25ae1ed455291dd1c324002914d039208a2a9496b8e61198237649148dd317a6016c8f6525da4ba289a826cea31b3e3a749328c051c0a445c8268d8b14ae2d4c96b8a9518f62a9459a8ba52176365c5be8bd496a72e345a98c33207a2de26c5cea3171a3a749328d9f180a381488b904d152a295c6c58ba516a61f445b190bd18962a9496b85eb04723c6478e8c331cc21bfc0088b79194e32a46608da11a8e30fc8da9229169e35ec6f88a7717324b1c5ca8e56a58f2e3475190bb219a0f346ac8d991b0a3d9c8e38cf9258e3772625cc7d1d46295c6258a35146631ec7b78bf1208640e4572896103ca2b748e58f60a4532e3463e8c051b3e08e42f58e9d1c0a445c868922924da41146e28ab5214e37426e2d0bb2001362e6cf8e9d180a381488b904d16a63a1e5c690f524ca367c74e8c051c0a3a1c6c587d116c63c740088d471b8a2e34602909d1b3d37165bc8c3f1a9e4b5c7c78dc49a9f32cc6a7509da28e4274868503d971a224c4af8d851ab2366288bcc69222e362a826d04d1b3e30143e88e052176400481e83051b7140f687a8e9d180a381466d85eb25ae2a9481e4db996c633541228b1b1b421bfc6b38db8a25f344489791aea4ab2e3439f8b79224a30fc92a50bb9c322ec485d4e87971a43d411c873f25ae2de46e28c3f1f1d451e39f91551922451c00850039f4e1b5c76e504d971a38146028e9d1b3e41346388c6f16f2327c96b504d9d46367c74e926522d63814602904d198a489c6ac8d98a09b3a8c5c6916b0fa22d8c82692d7154a47746ac8d991b0a489c80181e516f2362c8aa83391d0d445e5c68b6318e231bc5bc92d7222e467a8eecc7d23b9400e61f904d20064b5a74ed2d51d39491e39f9246a5ab2e347518d9f24ca30143e88e0516c642f452b92d5164e05d479084bb0d96171c1f79131171a3a8c0ba8a5716c61bfc0e28da11a7a36247568d4316f2329c6548b47258e35b471e83cca26344c439f8b07160a2de45a3837b0f7a3f9c7518a57168e0dec55590691ab246ec7fa4fe79832002c1b08fe31fce3ed46c48b4f179236445be8bbc9e432e347518175164e2c6c52b87d116c63c8452886ff038a2f0c5bc8da11a7a2d1c6c4903306f63edc83491bb24494b567518b8d1b3e499452b8e0521a24b545bc8b4706f645747518b8d217249947028d9f180a434493092d725aa2de461f8c75246e35646cc8d851ce233dc52b8b4716362d8c85e92191d0a424c81183050b8e35248f484891c323a8c1bd8ce514ae43346cb83cd1ada35c47ed52199d4642e452b8b4706f6002c90c8d8b247e2b548348f5507ee3dca85dcdd9171234546e94d49a3ea3864044900095573a8c6838dd923ea461468c506989ce3dca56ac00b23ce2b5465490691ea94b569688d591b31367e6cf8b8d24ca4b547068aab1a92381485d8c7d171a318c555926525aa38345548d491c0a30145c38c9916be3a2c2f587071bf63a248688f451dce2c746e58e1d171a318c9328c05170e3a2c6fd8e0525aa38345558d4915521c1c7448f4519322d7c8688b1d1b9617ac77392f5245e3e7c70c9000a5eb318c63e8b8d1d462dc46398c5718b249946028b871d1637ec6258e0525aa38345278aab1a922aa497a870717ee33dc7448f4519322d7c8688b1d1b9617ac7738cbf18f628cc66c90bd208242ac340812f1be235646cc8d8519d641ec6318b7116da154c4b08be11f362a3c768507b9ede2a5483d8f8320023e6c5d491af15ce346270ed039245e3e7c70c9000a1774b5c62e90ba9b3f)))) (q (q (q (ReplayFast.packedGroup 6 0x43841bd847b0b822c6c9498e9b0dfe289c7d68d37223228e453c83cca23b4b64593922717e237344f590191a4a3fb4706911d232a445a88ecb1b1b9a11ec593922714ee425c2e092931d361bfc51380111f5a34dc6179119154644948e38a39079a42ec8664fed9b9a27ac96c8b271fda489a5f8cdcd13d6235c7bc9116a1b3451c6cb52d9a5b2373472590191a4a436470690b72596445c0ab8bf121e636ec2dc911d14be406469290d91c1a42dc6e689eb1c9636ec6fe92d91b9a392c80c8d2521b2383485b92cb222e43cc94d914b17da49f28a5d2d91c96406469290d91c1a373485b92cb222e1a04661815717e243cc6488dbb0b723484775846525ca452c6ba869d067228f26fecdfd1a0638a473392d705ba4afa88ed11d1a423bac23292e5229635d465a869d06724b9c952511d9b9a27ac80c8d251c1a293c5f68a83200233bc88e4a5fa5b2373472590191a4a436470689eb216e4b2c88b815714be2fc48798c911b7616e471b8d211dd61194972914b1aea32d434e833925ce2e3c80c8d2521b2383485b8e4b1b7634147d590ab20012e3e9528dfd0d0228f677b882b02de0cc46ea8a3d21ca3bc470b82db079a369c5c752a5a5b2373472590191a4a436470690b72596445c0ab90f31922425c8669001079a42ac70b8681147a4a925f8d0191a4a436470690b71c962fc496c90191a4a392c86c8e0d216e33fc6e689eb14be38dc6908dbb0b723bac9728d75196a43cc0ab912f2032349486c8e0d25b243cc7258dcd0bee4a6c86a8bed0f7634847758aa91d0e3f648d6512fa5ce42ac8008fab1bf92fc696591169c6f37344f590191a4a383452792bf158a38da85bcaa9154e42da7d5cd03203234947068fab1c5311947148bf1004244ba855d0191a4a43647068e4b17da1eec6908eeb155242ac54691ac9fb32a3482050318d3a1a0477b4fab9cce365496b4b5d99362e9c5ae50779bb22f4c85d90012406470c03e8a389a73365c8ae914796fa2f5286cd2d921e6373439f8cd519223364578901916c61f448aa90d9228e1bfc51380111d0a34e41f490771b423eac61790311f123f646028cc31ad22c3c5868be916a23d141848ccb04423d4c7c34be9961a2fa45e583f2980b373496c8b6321e6336466a901921b21ed41f492029fb34b648798dcd22aa33645b18cd5203243641f48011185e1ed439f8c911dd2330c90150b79dd63482826ce8721764002588c00d1c41480e85d8dd920022f4c9018d18a5b3392c80c8dbb0b7237344f58f8b25b230fc5888d211dd631c44498b63236a1f4488b90930dfe36848268dbb25b240646928f8b1c962d8c6e689eb236a445c84981c50022344c37f8fab1b42289c3e88cf7216e373484981c50022344c37f8da1144e1f444f591b5212e0ce47ec8acd180a0ab46ee92832176433285bd0b71b9a17043e8920d1b9a2c3c66b89eb165e3e4c67b8a57236a2d1c88b8ce51a612cbe6e689eb187e36ec2dc8d211dd635d44499258a16f40c485b862f1a621f84602504d9da6148c4338d7506723f645668ebd1ac540c65d890311b11301667b84bb1b9a170484b8eef209a3012588cdbb25b237344f590191f1630fc7258c751ce237344f591b5222e373425d89eb14ae2d1c6728cf7212e2d8c3e88d311dc62c443f086ff002207146d08d13159a2c248268c05a17637648668bd303b2358a96cd0191f16392c6928dcd13d6383496c919d18092f4680c8d251c1a37344f58f8b1fc248a450d8bd09a632d8c2e084bb1a62424a7c9cc3f18ea3c32681cc7718e6301276dc8390a623b6476d87c71a05407e7c9901e9663369c75e4cdf99be2cc45978f0299bf45ec5958b291e0534b669690dea173333438c8b9a9b8732148c74d1f9996347a7c2c5b91c2a368a7a2caf115de3e047a28f84977f19345df507386f6478a8dbc4d5222e36d41e68da71d79448e4f5901b11da28d47ad8c57187e310c89192cd217d442e6638c99198233246074ae198f6399c570505789aa483251dca3b1b3d292e87a8a4b20ad4b9663e92e4a1f3432c7514bed98c62fb2752cc7d1d492dc66cf8b7121f12db65b6910a9a372db468d4e2998fa38a26b7cc7d1add3b1676291b69bbb3cec6ee8101107e41ca6eecddd079a370c4fd8dc0a07f43d481f5185a30a3a8a63fcc7f1d4546ee8dd8ea29bb7318c6ed4b01971a2c0275fcb8d1d7d47ee7518b8d23f53c8e5c68f2296af2e345ab4d639ac63cea8b9d1731d4531165b88c449f772e347dd4b43971a2d0a8b7cb8d22dd2ffe5c68bfe9b0b2e346c252ef971a4bba785cec51e1545ae8b58ea29c6b367c71a8ea2966b2cd47515189a3123a8a5a3cb471d45470e5b891c296932d2475151e3a3c63a8a75dcebb1d45438e8718ea2a39b47347515195a32a3a8a7e1cb8d1f8538ee5b88e3a987343d461c5161971a45828c7d18f1d454b3663e8c6325993fb67f68ea296832d04751519da33a3a8a8c1cc7d23054bce5c692f2a5672e349595193a1ea464a941d2831b3d453e8a78ea2a4eb42e493a52b1971a4ac28a5cc6322954b2e63192ca9c1f2e3470750eb971a43aa914cb771d454b169628ea2a1172e348454c2198423a8a92cd0b924b146ce8d98ea2a36b46d47514a5f98c6297a89dd0b9227544fe5c6913ea44331f4910516d98c645b2901d2031d45471e8e38ea2a25b) (ReplayFast.packedGroup 6 0xf3475ecda71d7930660ba8c18a36333445cb4edb999639f637b8cbd169639f476d51f796362da418291f7181946ee23283ed17fd29962a88bfe9d9f0794822509fa27e1bdc5ef4afd9e0e36fc57e8f8094c7257c5ff4e2198823882977cccb174e18bc2518b32a4e718bc0138ba7198243949398707204e1a8c66f4d599ab230aa51aca351b4e0f346da8dba946b16e470a4a6994d236ec2dc4a6994d238546d14a6994d228d453192ee9b27364c5c6909e9d8b127c44e8ec515da3b3a5a1d01b1e6a27ac5a18a65234e46ec97780f72361298680d8f1f1f1a3e2c530911b1bad29965328a6b25dd320e64184551d85305e3678af3196e1b046508c169e8f2bbc7a34c9b993634f437b8b911ca636fc7a3caf11e8d394e5c98e529b9b30b480d4c019b7616e470a8da32035436685d90d896632d8465c890d24d53bde77b8e150b7236ec6da8b3107993bde79a8da3203530b66168da2961f36947064b2196423d0c7a38b0f19223bda543c8f30d4e2a1a6f4c9cd1e5637a47784a87950e409a84bcdcb1fd530ae6cc92d9a5b22d84615909718024b6465d8dcd13d6295480c8d25218a38345c59227192236143dd8b051df233dc4858ddb151e3b5a615cdcd13d6431452a90191a4a4b646008cbb1c1a2e2c6c29227212e32446158d6919ee271c4858ed708ba358c6d38ebc985b30b470a4ed7a5b230046e689eb14aa406469290c51c1a2e2c9138b1d192236143dd8ed71da2341c67c8ecca12f4b646008cbb1b9a27ac52a90191a4a43147068b8b244e425c0b783311a7a2f7c6ae91f52202495c6c683cd238628e2862d2d9180243147f08dcd22aa3002862d0c521e53f8660092d916d232ec0e28d3d1d2a3f8496890f29fc305d496c4a5594aa3f8485d90009fc33734600873f25b22da465d8fe11bd64b0c00590f31d0a39347084a5594aa0f346d38ebc94ab36d460090191a4a383452a90f31922392c96c8dcd13d64b2c96c8c0119762d8487d83311baa34f47f08bdea1f74b646e68c0102ae27ac65d8e3f21f54b2e88b90f9259628e45508d9f24722f8c58e8959201e3f847664d9f9e12367a6ead0bb200129566e689eb25b2300465d8b27099a489c7bc90e114aa369c75e4a55879a36d452a8a39222e324c0ab8ef9105605bc6ea8f7d1a6e446485d9000980337344f58c0121e629dc8fd90bb1802489c80c8f8b2376425c86683cd1b6a40046ec92d916e247d460090f31b9a2f4c51d84a30b82035c5ab4b71a17640647c58c01244e2dc48dd900096e3425c86683cd1fc236d460090f325b2489c6e689eb1476170406b8b57078633dc5b84a3ba0323e2c6e68a3b13d53f868f292d8980340647c58c0114ea36146e689eb20323e2c61f8cd51fc248a45e88a8921c246d47938c7919ca4b648568d9f1d4637344f58b7706f629d48fc8a79079933961e68db5222e37344f5837b19ca4b646f191f91b3d378e51c8de3229a367a600cc01079a369c75e4c019b9a27ac8da8a572032349470692d91b6a445c6008a2724ae28e40068b46a3cb47946ec4bb789ce0fdc7c452d9a5b236d41e6909721764332746c7d116c63c728a8c7b522a13fbe7f78e8d159e2eda651cac5190a19f47bd4c9f9922330c3408ee8a417320483952d9a5b242ec80c920b193e3e2c651901925b242ec9058c9f1f16425c86683cd1a4a37344f58d2f19b2383453a92291b0a33941bd800d1c6a365c51c8c9512b22f8c96e4ca39946445a64fd001212e43341e68cdd203234946dd85b91c2a37344f58c9f1c1a2e2c9138e91222e37344f590191a4a327c7068b8b1d161c1c6c28a771aa93a466e68ce91d223a8a905d2d91b9a17ac5af9097217643341e690191a4a27ac90591171fba43cc889920b1946445a889cf8b193e1334706911321f2324c51c4fdd9b9a27ac80c8ee7236a3e2a905d2d91b9a17ac5af9097217643341e690191a4a27ac6978e0d149e482c53a8ee71b0a2f447c58fdd0aa238d4544837b001a22cc7598d97147233dc64a90c0a4174b6480c8dcd21e633647c587f318a933668798a771b9a4b6469789eb19b247ea651cdcd236a27aa697c7d10bd62c6c6978ca317e308e42f58b5f17e2424a6aad0f3192232fc5af8b1d198a392c5308cdd193237344f58d5524164a648368c0f147233dc67c8c67188e2c425f8cc99144e372c7e14a559ef2438488b88c514714b666e689eb25b22c9c53b922714aa310c5f88fed1a423fb467b8bf11b9a27ac96c8b27244e310c52a90191eb60dec6e08dcd13d64b64593922714aa310c7ad837b1fda37344f5914f21c2445c4628a3914f20f326e0cf8b18ea3b540408f729a4334847758f5b1b8237344f58b2722d6489a6e0cdc1079a43843de8a391ece449488fc8c5025e447a7f6cfed222e37344f592d9164e489c621914e9fdb4b647f68bf1097637342e0847b13d62c9c9138c4314aa40647ad8ce5252600446178d131d6a2c247768f8b173a46ec86a4fed97e24b6459392271b7640646928dcd13d638345c58fed1cce48947b94bf19b9a27ac96c8b27244e310c52a90191a4a2fc48a79117258a37344f592d9164e489c6218dbb223a399c96b914f222e2fc452a90191a4a055c3f98aa3105605bc7428dd51efa34dc79191191c1a42dc8708f5b184228e46728d03079a3bbc5c090aca58b3e2c9628b471c1a)) (q (ReplayFast.packedGroup 6 0x38546e4519999861a04450919896672e9c6658cc30d021b6459951b1a3622f4c6ec4b97972e384a6a5cb1b1a952cce3178b32a36347d45b08cbd23623d1c82a8cff213e3b6c55e8abf0cd2445c62b8a6123ce002c37b8a211b6e42ec6ec8ad71cf233dc2c884a31472400424f8e209db7427c7a391b116c2337476d8cbd16d637ac68f8f049bd72c042dc8e151b46445c5308b431ee637ac8fb800b1fbe32325a3ca57168d3b5667b85911daa310451c4d1f9a3e42ec6cb509f9e8e46c482a8cff160216e465e8b61213e36947068aa71bae46c477b8b010b723d1c65e8b61213e3694706905519fe45847c58ab9157a2afc8c98a61188a389c5538c39234e438451c8ccd1c02443c5df853114ca3e22713cb61197a35dc6ba8e27206a1b3c0058fa71fd53e2e8d88f4720aa33a476e4dd7a22e19a48ae8e151b46294c1328df915062ffc6eb91e70c861d0c7c5800b0dee28847b98db705e239e2532cad71bb1464e58085b9154e294c70a8da323262d1c8d38a4314ca318c73f4a6594ca3c427d3cad71bb13b7676e8fa70dad415677b8cbd20aa2ad469e8ab51572415477b8b010b722d8462b8a6118ea3b246ca8cdb21c62c6c54c8a390b222d1c8d38855197a2d8484f8b6b1aee389c81a85f706c2425c64e905c9a7b445c5a491a71a7a2d248d38c7522e6292c5608eb9163633bc0f391e71a5a385a69eca611e0a1bdc5108d3d185e36dc469917321c6069c62c8c671472292c0978c931d7234345cd8ef919de102c86a929f0daa3bea5a3c37b168d2ad676d91171dee415465e8b6116d62ad45b08cbd160216e463a91b52282469c5258855148e4574641913b1aee33dc1c68967147240d46b18f73199a1bdc69483051aa23e2255aca611e0a347c85d8d969db7457476d85f70db22ad276dcedb2176365a76dcb7d1db5315e65e8f0506321a040058a21185e322a82acef7160216e465e8b61213e36947068aa720aa365462c8c572366293c8d38a4314a6478c50d8c12a3673bdc58085b9197a2d8484f8da51c1a2a9c6ca8c5720aa46cc58085b9197a2d8484f8da51c1a2a9c6ca8c7514c231ac82a8cdb16d61a046bb8e27206a326c2fb8e071b2d46ce88b8a532366099458a4a4f949e0dec7ad4b15a34e290c6094e2796c232f46bb8d75206a002c37b8a211fc6307c6db8e031cf23dfc58a8e26968746d44b38b42a4e729a49394db59b6a3732600cdb5180130b66da8c2d22b541de6d3907699bf29a466f4b8d9b6a2e347518dbb0b7238546d18b27244e43fc6cc8e0d237a432c6d850ef9b6a43ba6b1cebd1ac5364e6c9906a97bb36d45c68bdc985736d47758c2aa307460c96c5249a49230aa82ed05d18554a7675e929d1e752d665ac92d8a0ff364c83f4a399b4e28e2754ca691d512c066da8dba9b93372496c4e179b4e385a88bcdb5222d469e6c98a69234d35d66ba8c2a9ec7364c5348f629aef35dc6154d0b9b6a4b646dd85b91c2a37228d8d2d91b6a36ec2dc91b11a1646c47a391f51b6a32f45b08dbb0b72427c5808e7d19fe2e147e391d69a1738546e491f519722eb45e98cff1b9e44ac6fd800b23ad2e1664c8cbd16c2427c5b58b851a1634ac3838f8919922ea457e4e439bb22b5c5ea4e7d99fe39f485d8d969cfb326465e8b61213e2dac6658ba715fa1c1c6858e7ca36347d496c8db51e8e36ec2dc91b11b6a2d846dd85b9197a427c5808e432236246c7e391d6a237369c7218ab916c232f484f8b6b21c628e4666911b23ad46c65e98e151b92326465c8bad236229ac6e78185222e475c5b0909f16d61bdc8c78dc318ce384c5d48afc97772eec5dc8afca35f43548008b85235d46c65d68cb917a629ac6e78d2b225645e43838da721c646c451c4bad975a2ec48bc4fc79572002c7f58ad71bb1446e64c800b0dee37ec57e8d0b2235390e721891b1406381c6cb4e439c8637ec685915d17a9390e00591d6a12f002c84b86f694c336d46dd85b91c86298268fcba71a3d3b6e7028eda9c8738546d14f479e8e390a56bcdd317622b5c68a4c459b4e33dc3408591188a300a7b0cd9314d246547e38f609717300c7c68b8b1c193d1e7a391f51b122f4c6ec4f479e8e34f48fa8b23197a479a591cbd31bb136266da8da702ea2d8467f89eb197a362481a9117144246d46db90e1232a373451c8c03183333348874e799db239e46648ccb1f1215c47f54c45988a28e2721ce4323ea3062721ce4323ea2c8a60ccdb51b7616e460c8e151b4530666da8b6113d630648af8f471d0a34f48498f05222e46d48754c199b6a2c6c3e88b6113d629dc0ba8c19248e002c7429093222e46d48ca9014964736d46dd85b9164638546d14b239b6a30ac4f58dbb0b722c8c88b917b207e29ac65e8d88a2f73d1c8bd8d3d154e2d2c6ca8c6b1ae940fe4f58a5706f641cc6308f5a9647453c8ca8c5722b62c8c81f4d89880a05d45b0903500163f8c6c48a211b6e0d8437b8e051fd627d42fb8a45149a449c5cf8e8e9d87456c7064a6b97a62b62721d1f51c85446e5d08fea9c8736d45b089eb1b7616e47218db525b236ec2dc8e151b91390e65c85eb1c86457c8b08dfb1d1649ac88d91169c8736d42f58cb916c227ac6dd85b902ea390c81a800b1bf638549358da3222e406c88dd1b5232a300a977c6d925dd29a66da8a689b27364c6dacdb51b4f) (ReplayFast.packedGroup 6 0x460c81c8ab719c2295c52c86450a3a22548d38bff1cea30e45218e7717ea35d46878cf71c2e1b2c6ec90a99ba642a468a8f73021a218c45d8e4ea3773bdc58085b91c2a368c87b91b11ab2399c5528c6f15262b846d28b0f2376488455b8b3520fe05dc87a91bb1d3a31745ff50f5a34e4b3487a8c7d154a411a541caa518de414a55bcfff156e2b1c6c94a639dee37cc58085b91c2a368c87b91b11ab2399c5528c6f14c2298c81c9175220e33845418b631dba336c67f8b010b723b5466d8b010b7246d48d38c39148e35d489d8eb3196e28e467b8ed89dab445c76a9193168e3c9a8c9cce920053b765e98dd8950743dc77b8b01236235647338a6122ea36945878a8323263b72793d1a71872291c6ba8f27196e310451c8ed9999a3b6438280070a623f8c7dc9134a32f330c8cb527d99fe330c6ec927d15ae2f545f28fef0662322a8cbcc8b1dd21c148cb5147a28e3dc26f9c9eb14ae43dc6f98aa515e22bbc58091b115c23de43e88b6321b22ae45a48b35222e2a542e084bb1dc61bfc59c8e571b4227d459e920c9caf395c56b8dd8a1b3457486c4b33954a31bc6ca4f79a1ee37cc4f58f7916662d2488b8db502ae30644f54db597a63762599c9eb1be63de487b8b331b6a46547b08d61257d2cce88b8b3314d53066661917521c233fc51c8c191b5a38fa599cb332176365a7bccdb514ae43dc7bc917520060dec5a38f5b1886300a55bcab7227a3dda533ca6714fe3ddc6428f7a9ec344f47b04df3a36230aa87bcef7236243dc6f98d0b208641045b38cc11602356473391cf0e0e36041b68e411b422c5c530881b162541065e98dd8a0872c048d88df31ab2399c68590f71a0e36945878aa9160216e470a8da323762a0c8219041222e31946348ce11aea2d7c133926b0e0e3c741b64b1799822c042dc8e151b46341c6388a63208a338458b8c71160216e470a8da314c64114133890d1aea471c0f2856914722ffc8c58d1125e640747c34b17962e3dfc58f8e03221635d40f28bff231634646ec51cfa39e246c7494f1d9c82368489ace03162e3dfa589cdfb1a8e379c4158011162537ce87b8df3236244d45e98dd8a26b44d478e90f0a26b30ac4f58db519822bc45778d07160216e42f591350e0e0db46fd8f811c8220ac6ec91fd21ca23b42668f0f1aea31a485d900122d630b47068aa909b2410a872ccc113d636d489a87071bb22b5c97991fd15de2bc47c084051b0210dc1b68f79222e135487290bb1f0e400416d905717163bc466b8c71187e056c67b8ed29d27376456b8bd49e1f0cd478788d91d2544d62f58b5f13d63a2c9358f79222d37ce58085b91c2a372287bd0f71a1637cc89a8dd915ae3a3c48d8bd49d1f3bdc58085b91bb22b5c6608b672362356473391cf1bf6351c6f38e8f105600446ba8c692176409c6fd87051b021c1c77b8b010b7238546d18ad719822d9c66a8e6d160216e470a8da31982332c5d39273203a3b6480f9117147233dc68c8c411c7539b67c3890d1cda46d45a191a720020d7c85c913b147139b688b86a316363304736502794c2206c589513597a637628e3cc69238e3b3c5ff51cf960216e470a8da319822d9c8e79135204e45145308cdb0d4635d46388a63222e46d48d3835f24ea314461e8ffb1dc13a3e6fd870506da39043838cc115e63a3a531c89314c52c4e58990af1e853fee0f28bfe9be737cc5e98dd89be743dc6d28b01236235647338d0b0b722c3c6ec8e151b462a0c88b88a116022b5c87b8d0b198246c46ac8e6715522b846748df3157231345628d931ff636f48718a39199a34d43828dfb22563faa6f9cb010b7238546d18df312164bbc85d8d9695072aa41328a8304ca2aa49584a8395062ffa579cb5f198232648a287071bf61c1457952ef99824bbc85d90009b4b3bdc58085b91c1a369475f90a0a5630fb46fc4df395522c042dc8df315524514383913f256237e26f9cd7525ca2ffc1f68df8961f3bdc58085b914ae294c6f98b0e9d1f3e1c3eb8c171d1d2bce89f8ccb174e2bcc57e8cc71f113c7611c8b6716362bc457787071a8e3e04008847b1e3943de87b901b1b9e3d1a87bcbd31bb12cf659e82449b9f2ae467f8af115de373c87b87071f02101487b8dfb0e0a0db46d087070bd633045af89eb159a3e1c5228335167a016c62790571f12445c6638da7194a3cea522cacd169e29145cf8e8f9d1e3e226e7cb010b7238546e44f479e8e373c6304f4797a62b62630cc61203633fc4f58af115de46c47a390f70e0e37ec7c0882b0e0a415447684cd1832466451c8c2b18aa2e32630cbd315b1406e80d8dcf17a6376280dc9eb160216e480d89eb15e22bbc8d88c61213e2d7c2f588ed1d161c1c1b68dfb1f0236844158705080a1334566919925e6445c60c8a3921c643e47068bdd18aa30b280dce151b92406c745870714d6438c8398a3918ce32145cb4dcf9636373c6608e609b9f2c042dc8e151b9134d666088a11a69406e5af8b010b7238546d1901b175a2f4c4f58f79222e29ac87190731b9e28e46338c85030a384c88a8ba90c7a41c27bcd1b51ef2300a62ac9eb22d631541788f72a13f2c042dc8e151b9131864f58a571e8e41541bd907318c23d6a82ac5eb13d630ac6da9055222e46d46018f8d1d3a383282accc116be49ac3838e052176365a7a3cb010b72))) (q (q (ReplayFast.packedGroup 6 0x445c6ec8c9f1552383483b908b0d0222847958dfb1056379c3838de9139a32fc64c8a77164236fc6558ee89b7f2a1c6df4c9f94ea31ec68b882b13d6295c64f8f6320fe2cd483b90bb164e365a891cc2b14ea37247458dfb105632fc4f5852914ae368c89190f9147237e48b3911f2051327e5708c2b02ae324458085b9193d37e6615883709b237e2826d04d1855327e64f8c7318d22f4c8188d74993f30ac5708d6f158e327c5e94f8d94ea30ac4f58b010b72458470a8da31b923e3453a8c2b15c227ac58085b91c2a368c8708a39168246d461f8e0d222e422c44992591aea333c92b87069f1b3e3485f919d1c1931ee63d8c2b96522cac5708c2b17ba2b8c65d8c911e0e289c896800b105617e47eb8b5d20b6481c65e91e71a0e2c7451f8a3520be28e418c83e90b8e1ed48c48f5922f2437c68c8d1118ee2fac76291ae946b2ca45958ae1185644b40058bdd15c632ec8f38d07197a481c6488fd716ba2c7451f905f14720fa43da91891eb245e468c8d11146a31dc8d78ec51802368c4858f3519bd2b8e5718c011e692b8e5708c2b225a2f7451f8a3915c63c048d38a61160216e453a8ae118822d7463a8cbd18562f745b0912d1c2a35d46d1927506be2ffc07b8f0d17560b145d68ad4997b2b84615912d00162f7465e91f523cd3c065708c2b225a438451f8a38985730ac5ae89eb1e02445c5a48d38a3eb34148fa4b2796562c9c3408cc31c0a2fec36c816f05ea2c847784f019e0234148fa8e429e0327ac7808ebb1a713c065e98dd89c872b8472185f7197a27ac8708a3912b232541568591199a3c025aecb5d1a162f745708cb91e0e1c1c5af8f431662445c5ef91f5239a34e27a1cb2916562b847eb8f431f762d945d28e951ea12f7e570912d00162f7a5eecae117ba4a3a5aecc2b16ba2b846ef911722ee372c8e68d389b972f4c6ec4ddf95c2331458e917719322d844f58ddf0e0e37ec6e58e6320ef2b846ec90bb20ee480c5e99001238628e464a82ad19a24b72731cddf0e0e2edc7314b5d960216e470a8dc896cb2b846628b1d16ca2d747a68ba11ea12c9e5938ae094eb29d45704b2996522b82662ccc515c12cae5958ae195c22d9c55291b118ee31fc8294b6796ce3bdc5808da51ab2399c5b48b7d1a0e46c457085b91a9646c45708ebb1a71352e8d38c7f1a72473488b8d4b14c2450466d88551aea35dc6588b4b00161bdc5108fe3183e44d26d2c9eb15c246c475d8d3896cf2d9c6d28c7f15c22a9c8d88c771b292d9e4f58ae123623aec69c4b7d96022df45b38d591cce46c47e18ef7163646c45708c77160216e463f8dd91a72390c64091e321c63b943c787bd143628e48c28dd31a322bac576899919a218f49248a6924f2301a924cd75249235dc70b86cf14c2027428f8f0b169e2eac72484e49f87445c8e68d38963746c45708ebb1a7131fe57091b105ba34e25b3c9eb15c246c475d8d3896fb46c45708c7716fa27ac8d88ae11d762d9a5becda5154e42ec7218b7d1b2e0b748294d39a17634e25b3ce4316fa42ec6cb4ae19bb22b5c6858ae116ce31fc8d891cd1636445c35184bb1c8624347e18c0c95c32b848d88c2d15c23a9463f8ae123622c042dc89eb1bb242ec7218e151b4647348b5911720020b6c5778af1236231fc8e691171a162d7c4f5920b19fe44543838f8114ee36048db8ad71a2e32046268ae118e6235c7078cf709d22c3c7658d630cf2374a616cac71bb13a967528da4958f00840c18dd298ff42ec6cb8b7d1c852c3e5878c7b236231fc5638c2d1ec6383483f8aa9153d45ae8d8916b19e63b0a752d1b1160216e47528e151b452b865708d0b185632e45b28b6b193246c48e691171a0a2dfc8f2913f2362473488b8ddf1bf6457a89fce4316621c1c89f8bba96ff32e48d891cd222e390c5988dfb0016479a5ddcbbb24052eae8f290bb2001374e5d58dd295c32b845bf8b7d17a92b8685d8d969d2b2dfc5be8bd4a2bf457c0058cb916ca05d474a51b1960216e48d88ae121ee298c6838df3230638546d18a6b14f631bc552903b1ade2a4c5ff8a7d158a2cd46c9907f14ce2af48294a7b94d62c048d88ae121ee37cc5318d0718de2a9481d89eb158a295c5498d93166a41fc6b785b9230645d455e8a671ec6345c6ec4a6794ce29ec2b4907c94d729ac58085b91be6298c68390f718de2a9470a8da31ade460c7b98a631a0e43dc6f98c6f154a35bc4f58ce91ec2445a7b9cbff047a47f47b94ce999d2400c6f98b3321ed47f68fe8ad89be746c46154a6394c62f4c6ec4a6394c637cc58085b91c2a368c8d88d591cce43dc8dd8b6320722a0c33491170d020c648b78e87256649f2743d1831d0e0c64340927ca0733bdc6f98a6323762c0487b91b11ab2399c570903919fe48845b18681063249046189196a443445c910910722ba2c6c58085b91c2a368c5528c6f15262b647ca8fff018e25f473a8aa518de2a4c5188a57229e3d8481b8ab718a235bc5408a8515d23b0273ad1a71cea30e45218d751a2a2b4468c91471b262964322851d112a2ffc5fa8e77057633dc6878f731c2e0c1422f91fe9a2b374c58085b91c2a368c55b8d1520b22964322851d112a1b0474f8bff17ea385c6b78cf70d9642a281ccb0121ee46c46ac8e67154a31bc6ca5221a20e2c042dc8e151b462a946378a932442) (ReplayFast.packedGroup 4 0x3e367c68d0b1f1a2c042dc8cc515c22c042dc8f8d1f9e38546e44cc5998a38546e44d0b9a162cac5948ae1185632fc5308c711e0e289c51b8fbb225a2d8c7c288931632376482690bb208a400423c8dd315be462465192031472365c501901c963330ac5708c7116320c143da8a3f181a419451c86a3189239c43e291169f0b29d47c24cbf95c23c1c383912d105617e465f8e7b1036099c8644cc5998a2b8453a8c2b13d62c042dc8e151b4608e42f58b1917e249b488b904d236a42fc85d90010576353c5708b191a8e00447464d4f9a9e2d647678d749f1b3e346858b2b14ea30ac58085b916be2f9c60090ef1c2a3c7c5548da318e22ffc8b6889525992d7e5958b2914ea30ac5708b010b7232fc5af8f070e0e2f9c6008e151e6a368c5e78bff15524b946ba826724d6445c132916c9f0b2c047c28bfea1df2ca48778ea90b72458479a4c9195c232448a84f8d95c230ac53a8f8d13d62c042dc8e151b4637245af85eb1d1632fc4768ee71bf6327c5708a7518563e3458085b91c2a37247458dfb105617ac5af8ee711da32fc6d18dd922462aa4706908b209a42ec800840b253a0aec5b68d1b0cfa374a891cae114ea30ac58085b91c2a3e346e48e8b1bf620ac2f58b5f1dce23b46d18c9122463834845904d1ade31a47228d74993f)) (q (ReplayFast.packedGroup 3 0x43bc5b18d07163a2b82683cd0719220c148968fd71dea128c53a8cdd191a3c1c4c950ef9f0a43bc5298c2b18de4b327c2ca751f0943be8778be699232ca46484ac7958e30aa6b7cc2b18de2a946b74fd79fae3032896c7b515c13bd677a912d0b453f5e7838a26965329d45948b2b1fad2f9e53a8b2b17cd3c1e53a8f0715c144b653a912d15c129d66378c2b14ea31ec55289eb1bb2345c56b8d6f1ec641fc52b8b351a712b5e6158dd9158e2f4c8268d0715ae27ac7c68c2b15c21ed458e917521c233fc51c8c95147e495c38c8ccd20c2450c7f585311fa637fc5644aa59f1a2a946154c6f9f1a31bc6154cdd99ba) (ReplayFast.packedGroup 0 0x3e146b7904d1bb23e146b78ac717a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080010000000000010440000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080010000000000010440000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,102,106,112,160,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b51,b53,b56,b80,b87,b93,b102,b120,b121]) rfl
