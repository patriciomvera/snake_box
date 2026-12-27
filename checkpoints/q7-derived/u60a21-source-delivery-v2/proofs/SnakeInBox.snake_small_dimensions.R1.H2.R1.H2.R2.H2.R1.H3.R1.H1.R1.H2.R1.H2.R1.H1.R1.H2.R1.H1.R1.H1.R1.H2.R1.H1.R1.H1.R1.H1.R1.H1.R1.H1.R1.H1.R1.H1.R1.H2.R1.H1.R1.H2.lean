import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 62125695688749)) (leaf 439079592649)) (.fork (leaf 1010214688548219814063071363096) (leaf 4440469))) (.fork (.fork (leaf 455724622579) (leaf 1242968575382764907674482425974)) (.fork (leaf 4473315) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 33538661785629)) (leaf 53332287332425)) (.fork (leaf 53332555767837) (leaf 48933703852041))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 58384695)) (.fork (leaf 96217938911367) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 130304812884013)) (leaf 140200686117039)) (.fork (leaf 1049843277800734667185862017064) (leaf 472235418401))) (.fork (.fork (leaf 4407727) (leaf 53002939)) (.fork (leaf 80823433846787) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 46440415236)) (.fork (leaf 11545476112387) (leaf 54712833))) (.fork (.fork (leaf 132503030849709) (leaf 4440565)) (.fork (leaf 98) (leaf 457335431929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 53762445)) (leaf 4522491)) (.fork (leaf 136905641205941) (leaf 56335047))) (.fork (.fork (leaf 141304358510783) (leaf 68725718491165)) (.fork (leaf 4440461) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 25839664226311)) (.fork (leaf 95117218521101) (leaf 455858856691))) (.fork (.fork (leaf 57056031) (leaf 70922862583841)) (.fork (leaf 68725718556749) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 56515293)) (leaf 56892171)) (.fork (leaf 35737416622125) (leaf 95115071168557))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 55777923)) (.fork (leaf 24740152582149) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 110510650499207)) (.fork (leaf 56908557) (leaf 4522393))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 470624609051)) (.fork (leaf 128106595147973) (leaf 137996964618331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 53331750412305)) (leaf 4440557)) (.fork (leaf 1242966761957119472988094644342) (leaf 53188935))) (.fork (.fork (leaf 470893077275) (leaf 55827081)) (.fork (leaf 4432411) (leaf 1148880900271092483464258715728)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 47832447000599)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4325697) (leaf 4571553))) (.fork (.fork (leaf 4571585) (leaf 1228113899115955196763739390064)) (.fork (leaf 4407703) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1228113899115955198962762645616)) (leaf 55958169)) (.fork (leaf 1079557465668652625655670014100) (leaf 47782756376))) (.fork (.fork (leaf 4587983) (leaf 62129722466349)) (.fork (leaf 4424161) (leaf 846815668756377456688769843222)))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4309293)) (.fork (leaf 119307280507029) (leaf 42280214599))) (.fork (.fork (leaf 7194383321030331514884) (leaf 1193447346517305449837751713954)) (.fork (leaf 52822711) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 464584073995)) (leaf 67627683438675)) (.fork (leaf 4440475) (leaf 4260121))) (.fork (.fork (leaf 55450203) (leaf 55024167)) (.fork (leaf 635) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 4473219) (leaf 40133315338247)) (.fork (leaf 76425118900227) (leaf 132504104607917))) (.fork (.fork (leaf 53017886822) (leaf 4407751)) (.fork (leaf 464718308107) (leaf 1242968575382764907675556167798))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 7129)) (leaf 95115071070253)) (.fork (leaf 96214716899371) (leaf 432904823479))) (.fork (.fork (leaf 139104664330421) (leaf 4473289)) (.fork (leaf 122606352326811) (leaf 4243741)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 812149115899509319876720771140)) (.fork (leaf 130) (leaf 16084238292916330507))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 463107498759)) (.fork (leaf 4440573) (leaf 5021876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 106115557138605)) (leaf 53332555767885)) (.fork (leaf 42686259806) (leaf 41743278143))) (.fork (.fork (leaf 123710025097375) (leaf 141304358985919)) (.fork (leaf 4276533) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1030033818471898054197563752480)) (leaf 56138415)) (.fork (leaf 4456905) (leaf 54155709))) (.fork (.fork (leaf 122) (leaf 100615582834823)) (.fork (leaf 58186665) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 633)) (leaf 58383297)) (.fork (leaf 140204578660475) (leaf 99513654517813))) (.fork (.fork (leaf 4456857) (leaf 8246941245443)) (.fork (leaf 56531679) (leaf 62127843434573)))) (.fork (.fork (.fork (leaf 4407763) (leaf 4301323)) (.fork (leaf 85214097530891) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 134702322065461)) (.fork (leaf 55253571) (leaf 139104664461493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4588033)) (leaf 454248047345)) (.fork (leaf 68725718556701) (leaf 62127843418185))) (.fork (.fork (leaf 4489723) (leaf 4489627)) (.fork (leaf 52883652708) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53582199)) (.fork (leaf 1228113899115946189564484649072) (leaf 66524816023605))) (.fork (.fork (leaf 44964896879) (leaf 62128917192721)) (.fork (leaf 52229017165851) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54499815)) (leaf 55056939)) (.fork (leaf 443643552467) (leaf 452637237995))) (.fork (.fork (leaf 43756789853) (leaf 40133315338245)) (.fork (leaf 434515632827) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 673) (leaf 57269049)) (.fork (leaf 55073325) (leaf 478275953455))) (.fork (.fork (leaf 42334217707533) (leaf 1129071441200555326253214793800)) (.fork (leaf 443509318355) (leaf 72018481422339))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 66528037642313)) (leaf 4260161)) (.fork (leaf 1124119076801860423673539772486) (leaf 141304224751857))) (.fork (.fork (leaf 99509627953203) (leaf 440690401997)) (.fork (leaf 101716973658265) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140204577906811)) (leaf 4440493)) (.fork (leaf 4588027) (leaf 122610110881991))) (.fork (.fork (leaf 134702591025205) (leaf 18143888236557)) (.fork (leaf 53778831) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51129505521691)) (leaf 134705544077493)) (.fork (leaf 57105189) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 100616656707719) (leaf 123709890961617)) (.fork (leaf 72019286728707) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 24740957888517)) (.fork (leaf 53959077) (leaf 67627683438643))) (.fork (.fork (leaf 123709085573265) (leaf 4456873)) (.fork (leaf 105015105675311) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54843921)) (leaf 4358529)) (.fork (leaf 127008828317795) (leaf 43354087511))) (.fork (.fork (leaf 435992208065) (leaf 130307497681093)) (.fork (leaf 4342093) (leaf 70926621089889)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 4227357)) (.fork (leaf 1188499817268455153417153937504) (leaf 4489709))) (.fork (.fork (leaf 53332690051161) (leaf 871577492225609515379708264480)) (.fork (leaf 132505178546321) (leaf 140204578889967))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 458677773053)) (leaf 599)) (.fork (leaf 128106594902153) (leaf 141304358969585))) (.fork (.fork (leaf 4538779) (leaf 47245819920)) (.fork (leaf 68726792233005) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 141302345441489)) (.fork (leaf 95111849844781) (leaf 43891023967))) (.fork (.fork (leaf 105014032031895) (leaf 58384657)) (.fork (leaf 4407783) (leaf 12644987756547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1010224360840251973481320742936)) (leaf 123705863954577)) (.fork (leaf 106115691372719) (leaf 24740957921293))) (.fork (.fork (leaf 42817151055) (leaf 476799378221)) (.fork (leaf 101716973494325) (leaf 4473305)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 53975463)) (leaf 85218258313243)) (.fork (leaf 4432411) (leaf 679))) (.fork (.fork (leaf 4424185) (leaf 1158778375661147563935220793428)) (.fork (leaf 4407759) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1158785629363652716749034913876)) (leaf 1188499817268446144018875940960)) (.fork (leaf 44) (leaf 51132995575837))) (.fork (.fork (leaf 62125695672337) (leaf 88521357615255)) (.fork (leaf 1129071441495703231432567619656) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 58384713) (leaf 54680061)) (.fork (leaf 122609976533143) (leaf 72019286777859))) (.fork (.fork (leaf 123709622493337) (leaf 134702322573365)) (.fork (leaf 124808194449539) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 22541666164741)) (leaf 51944013910)) (.fork (leaf 57662313) (leaf 54319569))) (.fork (.fork (leaf 54696447) (leaf 1168690358751333830316596461656)) (.fork (leaf 1059748007188411278803332268172) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 5218380)) (.fork (leaf 110511187435657) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 18143082831881) (leaf 54483429)) (.fork (leaf 99509627953173) (leaf 53332287299657))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1105924)) (leaf 1109271653573455062324326301760)) (.fork (leaf 56187573) (leaf 50467438656))) (.fork (.fork (leaf 128108608430249) (leaf 140202699579551)) (.fork (leaf 615) (leaf 4489713)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 822053845287149898848545570828)) (.fork (leaf 4424129) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 47834058006599) (leaf 97318524526737)) (.fork (leaf 45501833335) (leaf 1049843277800703140339202981928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4211031)) (leaf 4407743)) (.fork (leaf 58203051) (leaf 4334095))) (.fork (.fork (leaf 132503030833321) (leaf 1183547452611514839356069757022)) (.fork (leaf 85214231748619) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4407779)) (leaf 140204444672231)) (.fork (leaf 58384693) (leaf 4465183))) (.fork (.fork (leaf 4506083) (leaf 136903762043081)) (.fork (leaf 645) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 99517815234611)) (leaf 653)) (.fork (leaf 53008689) (leaf 54893079))) (.fork (.fork (leaf 62127843418129) (leaf 460288582399)) (.fork (leaf 114912858284177) (leaf 48932092846089)))) (.fork (.fork (.fork (leaf 52828443) (leaf 1119161876109595754168954421316)) (.fork (leaf 136901614297269) (leaf 92919001391241))) (.fork (.fork (leaf 4489697) (leaf 139105066262651)) (.fork (leaf 911196408632676376074215096368) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 47380054034)) (leaf 469282267927)) (.fork (leaf 99515801968661) (leaf 132506789404873))) (.fork (.fork (leaf 42145980485) (leaf 172)) (.fork (leaf 123710025162959) (leaf 131403384938543)))) (.fork (.fork (.fork (leaf 4538825) (leaf 67626341195803)) (.fork (leaf 4538777) (leaf 4407683))) (.fork (.fork (leaf 55614063) (leaf 55990941)) (.fork (leaf 114909770817677) (leaf 4366867))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 85218258296859)) (leaf 4571537)) (.fork (leaf 127007083520135) (leaf 467671458581))) (.fork (.fork (leaf 4571523) (leaf 56711925)) (.fork (leaf 66526426767385) (leaf 4211019)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 56351433)) (.fork (leaf 841863304062539150880236142612) (leaf 55974555))) (.fork (.fork (leaf 53205321) (leaf 4456929)) (.fork (leaf 69827243532351) (leaf 35736342732825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 46173003905)) (leaf 955748349207967563039883952259)) (.fork (leaf 4489679) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 4506097) (leaf 15976151900248694787)) (.fork (leaf 1223161534459014884902752075886) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 138003542139035)) (leaf 136901614280857)) (.fork (leaf 464449839883) (leaf 62127843434569))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 110512261177481)) (.fork (leaf 141304358985975) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 437468783299)) (leaf 70927023743073)) (.fork (leaf 50601672770) (leaf 17044242358287))) (.fork (.fork (leaf 106115691307167) (leaf 141304358969537)) (.fork (leaf 80814775779332) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 72018749874179)) (.fork (leaf 16079734143533146123) (leaf 100615985504407))) (.fork (.fork (leaf 56548065) (leaf 466194883345)) (.fork (leaf 53332690001951) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4465183)) (leaf 110512261111943)) (.fork (leaf 4530727) (leaf 125906229502117))) (.fork (.fork (leaf 51809779796) (leaf 48185458718)) (.fork (leaf 455456154355) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 38118957065) (leaf 106113677910169)) (.fork (leaf 141303956250817) (leaf 123708011454623))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 37933755179011)) (.fork (leaf 132507192058031) (leaf 4538831))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 931005867666333557036501762104)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58022805) (leaf 4972590))) (.fork (.fork (leaf 94018647187587) (leaf 4440451)) (.fork (leaf 822053845287203943693542785036) (leaf 119311307448473)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141304224751809)) (.fork (leaf 4424105) (leaf 140204578824415))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 817101480593356630685620125706)) (.fork (leaf 136905775440087) (leaf 125908377215173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 643)) (leaf 58384685)) (.fork (leaf 457201197817) (leaf 120406925860891))) (.fork (.fork (leaf 4292893) (leaf 123705863905425)) (.fork (leaf 665) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555257)) (leaf 807196751205625974773244248070)) (.fork (leaf 52212482138) (leaf 53689057392))) (.fork (.fork (leaf 138003407790235) (leaf 56498907)) (.fork (leaf 57645927) (leaf 469148033815))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4309321)) (leaf 103915996995637)) (.fork (leaf 66526426865689) (leaf 226))) (.fork (.fork (leaf 48934106603593) (leaf 475322802985)) (.fork (leaf 1119166712108040132263515553860) (leaf 1084509830141125496230477217846)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 41877512257)) (.fork (leaf 583) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 58384665) (leaf 64328208916533)) (.fork (leaf 4588031) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(monoC true 27 9 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 137997098901595)) (leaf 4473241)) (.fork (leaf 137997233119323) (leaf 29140078338053))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 452771472107)) (.fork (leaf 106114751783085) (leaf 56154801)))) (.fork (.fork (.fork (leaf 54860307) (leaf 14844816416771)) (.fork (leaf 4473335) (leaf 29139004497941))) (.fork (.fork (leaf 4424177) (leaf 35738221977645)) (.fork (leaf 1247920940039705215139034103928) (leaf 15971647750865510403))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 871577492225609516479219892256)) (leaf 911196409186092209084383756336)) (.fork (leaf 22541129293829) (leaf 85218258280459))) (.fork (.fork (leaf 48453926946) (leaf 114909770817679)) (.fork (leaf 139100905971885) (leaf 4538849)))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 54335955)) (.fork (leaf 47830836371463) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 141304224751841) (leaf 51272843340)) (.fork (leaf 35737953542169) (leaf 53332287234073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1208304440598833875863278780520)) (leaf 4530727)) (.fork (leaf 461496689413) (leaf 55417431))) (.fork (.fork (leaf 25840603766799) (leaf 96218610196615)) (.fork (leaf 4506001) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 980510172086854270676569718796)) (leaf 70926889394241)) (.fork (leaf 136904298930329) (leaf 460154348287))) (.fork (.fork (leaf 450892194535) (leaf 103915459813421)) (.fork (leaf 54303183) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 141304224768237)) (leaf 4358463)) (.fork (leaf 58384725) (leaf 4440499))) (.fork (.fork (leaf 141304224686273) (leaf 18143888220177)) (.fork (leaf 51129237069845) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 792339655980340863884071403552)) (.fork (leaf 53332287348809) (leaf 141303956283609))) (.fork (.fork (leaf 67626206978075) (leaf 57826173)) (.fork (leaf 4440531) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 57629541)) (leaf 1158785629363639204299945443412)) (.fork (leaf 106113677861009) (leaf 5014111))) (.fork (.fork (leaf 4563499) (leaf 38655893521)) (.fork (leaf 141302345244833) (leaf 4588003)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1084509830362490931463398277174)) (.fork (leaf 631) (leaf 43433863553039))) (.fork (.fork (leaf 136905372803241) (leaf 1188499817268455153417690808416)) (.fork (leaf 569) (leaf 16084304263614980227))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4260113)) (leaf 30238650343447)) (.fork (leaf 4407767) (leaf 124808731320451))) (.fork (.fork (leaf 57729259987013) (leaf 43085619283)) (.fork (leaf 4522421) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 435857973953)) (.fork (leaf 30238247673863) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 51407077454) (leaf 13745036271623)) (.fork (leaf 56171187) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4268551)) (leaf 120407194820635)) (.fork (leaf 100617059377319) (leaf 53328528777233))) (.fork (.fork (leaf 40133852209159) (leaf 43488321625)) (.fork (leaf 70926889525345) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4489665)) (leaf 53331750412365)) (.fork (leaf 137997098901619) (leaf 475188568873))) (.fork (.fork (leaf 49796268086) (leaf 141303956119745)) (.fork (leaf 457066963705) (leaf 92919001325703))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 141303419248833)) (leaf 101717107974313)) (.fork (leaf 53332689936415) (leaf 114909770817673))) (.fork (.fork (leaf 66527500640313) (leaf 1010224360840251973481186525208)) (.fork (leaf 54532587) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 601) (leaf 4268551)) (.fork (leaf 458543538941) (leaf 4440541))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4424081)) (.fork (leaf 35736342749201) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 29139004465157)) (leaf 141303419347153)) (.fork (leaf 464852542219) (leaf 54628696190))) (.fork (.fork (leaf 42334217805837) (leaf 58384727)) (.fork (leaf 35737953558581) (leaf 57072417)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 106114751766697)) (.fork (leaf 18143888236565) (leaf 123709622395033))) (.fork (.fork (leaf 135805190037703) (leaf 136904835899593)) (.fork (leaf 46732801122309) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1262776220732490710621275799678)) (leaf 4596271)) (.fork (leaf 693292364427837485998026178580) (leaf 53328528793617))) (.fork (.fork (leaf 123708011454609) (leaf 4588013)) (.fork (leaf 39033266823171) (leaf 123709622460617)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4506089)) (.fork (leaf 4555177) (leaf 132506789388489))) (.fork (.fork (leaf 92918464454791) (leaf 792339658304644129070137147424)) (.fork (leaf 4587989) (leaf 53025075))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4366867)) (leaf 136904298930377)) (.fork (leaf 113811198697607) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53598585) (leaf 1124119076506712518494186946630)) (.fork (leaf 138003407855771) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 585)) (leaf 26939175854089)) (.fork (leaf 120406926319643) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 4571561) (leaf 42414448713)) (.fork (leaf 4301323) (leaf 105015642841255))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 110512261243017)) (leaf 105015105904687)) (.fork (leaf 70926889607261) (leaf 4505987))) (.fork (.fork (leaf 56367819) (leaf 66526963769417)) (.fork (leaf 4309265) (leaf 57990033)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 58384669)) (.fork (leaf 70926621089897) (leaf 135805324288227))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 91818415939715)) (.fork (leaf 4342025) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 99509896421429)) (leaf 629)) (.fork (leaf 575) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1109271653573446052925511303232)) (.fork (leaf 100615985488007) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 4456945)) (.fork (leaf 4407711) (leaf 4555249))) (.fork (.fork (leaf 4489613) (leaf 478410187567)) (.fork (leaf 4587977) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 123709085573321)) (leaf 4456953)) (.fork (leaf 136905775308983) (leaf 134702322327605))) (.fork (.fork (leaf 4407775) (leaf 136903761928345)) (.fork (leaf 35736342732817) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1064700371882249584611865968782)) (.fork (leaf 4497955) (leaf 7147429601283))) (.fork (.fork (leaf 4571573) (leaf 62129856700463)) (.fork (leaf 1143928535060736335292688089166) (leaf 97318389293101))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 119311441272983)) (leaf 4588001)) (.fork (leaf 132506789404841) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 136903762026649) (leaf 136905641074869)) (.fork (leaf 871577492225609516479488393248) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 841863304062557166928214392852)) (leaf 139105067180253)) (.fork (leaf 1158785629363652716749034520660) (leaf 118210990497927))) (.fork (.fork (leaf 40132468775) (leaf 4571545)) (.fork (leaf 827006209981051255601953816590) (leaf 141303419347177))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1129071441495734758279226654792)) (leaf 653673446877058986333161201670)) (.fork (leaf 131403384741935) (leaf 58384719))) (.fork (.fork (leaf 476933612333) (leaf 96217938927759)) (.fork (leaf 4227373) (leaf 55630449)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 866625127531766708720460480542)) (.fork (leaf 99517816021045) (leaf 141303419314385))) (.fork (.fork (leaf 136905775554777) (leaf 70925010083873)) (.fork (leaf 66526426865737) (leaf 990414902064898750246649167888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 132506252353737)) (leaf 66527500640329)) (.fork (leaf 990414902064898750246514917392) (leaf 440556167885))) (.fork (.fork (leaf 67627952005219) (leaf 117110136316053)) (.fork (leaf 1228113899115955198964373258352) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4399639) (leaf 87421577486363)) (.fork (leaf 931005867408065628105368862776) (leaf 56695539))) (.fork (.fork (leaf 53565813) (leaf 44025258081)) (.fork (leaf 137997233119347) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 106115288703129)) (leaf 18144022437905)) (.fork (leaf 4588017) (leaf 70926084087873))) (.fork (.fork (leaf 17044108140551) (leaf 4358465)) (.fork (leaf 1010224360840251973481320841240) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 113811198828687)) (.fork (leaf 4587985) (leaf 441898509007))) (.fork (.fork (leaf 469013799703) (leaf 95119232573485)) (.fork (leaf 639) (leaf 1064700371882249584611597336622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 26940249612297)) (leaf 106114751766673)) (.fork (leaf 124802288099427) (leaf 69825364353055))) (.fork (.fork (leaf 35737953542185) (leaf 96218744414255)) (.fork (leaf 593) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 30239724199943)) (leaf 132506789159081)) (.fork (leaf 4374813) (leaf 96216999387271))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4440517)) (.fork (leaf 99517413531813) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 118207768879239)) (leaf 4407799)) (.fork (leaf 4276565) (leaf 38521659407))) (.fork (.fork (leaf 16079800114231795843) (leaf 467805692693)) (.fork (leaf 69826572574767) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 154) (leaf 132505178595473)) (.fork (leaf 70927023611969) (leaf 4555259))) (.fork (.fork (leaf 107211712913411) (leaf 39192829977)) (.fork (leaf 98416693764227) (leaf 827006209981051255601953849414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53332555702301)) (leaf 87421443301511)) (.fork (leaf 4473267) (leaf 4456911))) (.fork (.fork (leaf 136905775456473) (leaf 132507191861423)) (.fork (leaf 139105067245805) (leaf 55237185)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 31339772813337)) (.fork (leaf 437334549187) (leaf 42951385169))) (.fork (.fork (leaf 136901614280873) (leaf 931005867666333557036501631032)) (.fork (leaf 4497955) (leaf 4424089))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1188490447982663666200514658400)) (leaf 42336097181701)) (.fork (leaf 45636067449) (leaf 116008879808643))) (.fork (.fork (leaf 70925010280529) (leaf 53746059)) (.fork (leaf 767577834835439090877182820374) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 122606218076311)) (.fork (leaf 46734143692805) (leaf 127004935774343))) (.fork (.fork (leaf 453979579121) (leaf 136904298930389)) (.fork (leaf 87420906365063) (leaf 58384737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 135804250415303)) (leaf 46843117578)) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 67626072629275) (leaf 85221614641283)) (.fork (leaf 458812007165) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4456849)) (leaf 74225826193411)) (.fork (leaf 130303739076653) (leaf 96210421899279))) (.fork (.fork (leaf 4538769) (leaf 80823165411331)) (.fork (leaf 1183547452611514839355532492894) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 119311441666201)) (leaf 53942691)) (.fork (leaf 53330676293663) (leaf 132506252353681))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 681)) (.fork (leaf 141303956300021) (leaf 127007486189767)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 55433817)) (.fork (leaf 655) (leaf 53385567))) (.fork (.fork (leaf 54663675) (leaf 4522489)) (.fork (leaf 57088803) (leaf 1109271653573455062323789299776))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 125909316690019)) (leaf 141304224555201)) (.fork (leaf 48051224604) (leaf 55810695))) (.fork (.fork (leaf 110511187370119) (leaf 742796666782183246296282071052)) (.fork (leaf 437603017411) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 56728311) (leaf 136903762026697)) (.fork (leaf 105015642808479) (leaf 4342045))) (.fork (.fork (leaf 17043571204103) (leaf 106115288703145)) (.fork (leaf 54876693) (leaf 53332287348821))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 136904835899561)) (leaf 452368769771)) (.fork (leaf 641) (leaf 131404458745903))) (.fork (.fork (leaf 52228882915343) (leaf 46732801155093)) (.fork (leaf 141304358772929) (leaf 1218209169838954549289179250796)))) (.fork (.fork (.fork (leaf 4538837) (leaf 106115691372703)) (.fork (leaf 140204713140347) (leaf 101717107974297))) (.fork (.fork (leaf 53330676293661) (leaf 132506252353743)) (.fork (leaf 127008023060679) (leaf 88521357615247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 443777786579)) (leaf 4325661)) (.fork (leaf 44535388905489) (leaf 84122371432583))) (.fork (.fork (leaf 106113677910161) (leaf 136904835915977)) (.fork (leaf 105015105871919) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 56924943)) (leaf 671)) (.fork (leaf 29138736029701) (leaf 136905775440055))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53401953)) (.fork (leaf 54494462076) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66528305913909)) (leaf 85214231765019)) (.fork (leaf 134706081079523) (leaf 4407707))) (.fork (.fork (leaf 54352341) (leaf 26941189365777)) (.fork (leaf 792339658304644129070137081888) (leaf 4489645)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4407803)) (.fork (leaf 132506789388457) (leaf 4211039))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4456897)) (.fork (leaf 965653078595662189055595044870) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 120406926254107)) (leaf 436126442177)) (.fork (leaf 140203907735727) (leaf 476665144109))) (.fork (.fork (leaf 4588005) (leaf 990414902064898750246649135120)) (.fork (leaf 4391263) (leaf 52642485)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 470758843163)) (.fork (leaf 123709622509721) (leaf 13745036271621))) (.fork (.fork (leaf 4440533) (leaf 131403384971311)) (.fork (leaf 1015176725534081272640691126410) (leaf 53331750395921))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 127005338427527)) (leaf 250)) (.fork (leaf 4235779) (leaf 4407687))) (.fork (.fork (leaf 53926305) (leaf 18144022454295)) (.fork (leaf 132507192074449) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 35737416605713)) (.fork (leaf 58384761) (leaf 85214097530899))) (.fork (.fork (leaf 623) (leaf 139104127590573)) (.fork (leaf 58006419) (leaf 4440501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 66524279119897)) (leaf 130304007577645)) (.fork (leaf 647) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 69826438094895) (leaf 472369652513)) (.fork (leaf 35738356211759) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4473257)) (leaf 455590388467)) (.fork (leaf 118208171548823) (leaf 1005271996146404661023355322390))) (.fork (.fork (leaf 4407791) (leaf 133)) (.fork (leaf 40134925950981) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 132507057823917)) (leaf 4596271)) (.fork (leaf 141304358969569) (leaf 4243797))) (.fork (.fork (leaf 96214717030447) (leaf 4211015)) (.fork (leaf 55401045) (leaf 5218508)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 767577834835439091427274276886)) (.fork (leaf 101716972740661) (leaf 136904298930391))) (.fork (.fork (leaf 130303739125805) (leaf 1228113899115955198964373520496)) (.fork (leaf 70926620958785) (leaf 1148880900271092483464258256976))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 58384705)) (leaf 461765157637)) (.fork (leaf 1247920940039705221736103870584) (leaf 139104933028021))) (.fork (.fork (leaf 57285435) (leaf 5021748)) (.fork (leaf 123709622493385) (leaf 44531361898505)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 125909315919971)) (.fork (leaf 58399683) (leaf 127008962797667))) (.fork (.fork (leaf 88521357598865) (leaf 442032743119)) (.fork (leaf 58384717) (leaf 136904835915945))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 657)) (leaf 96218475782191)) (.fork (leaf 132503030833297) (leaf 119311039013063))) (.fork (.fork (leaf 55530505183301) (leaf 141303956185305)) (.fork (leaf 5014110) (leaf 141303956299993)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 62128917192781)) (.fork (leaf 4555201) (leaf 57809787))) (.fork (.fork (leaf 4473321) (leaf 4440549)) (.fork (leaf 140202833862815) (leaf 141304358904033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a1e16a89f0950b1bdc4f84a8388a627c2540c25113e129fe4f8866b13dd29f64f8819913dd29ee4f8830513dd29e64f885c513dd29de4f882db13dd29d64f8845d13dd29ce4f8862d0a6929c64f883870a6929be2cf806694db14ec4f84a6b8b3e220a534c59f081a0bc2533c5dd13dd299642789ee922b24544f74a6393de16f41224a61903e27ba52fc6a913dd29761fe89ee94b7041c4f74a598ec227ba52bc4a713dd295619989ee94a727c42e489ee94a327c416f89ee949f1c0c4f74a4d93de19244f84a4b93e20e944f74a4993de02bc4f84a4793de20ac4f84a4593de21544f84a4393de18f41224a4193de08d44f84a3f876627ba51ec0b913dd28ee41989ee947315dc4f74a37851e27ba51ac6bd13dd28ce2b0845109121884101873d025a1bd43b68a318726018a501ca03021528be350824c945b27c436a83190e1a154c515c01114530bac21e4a1993ca21c4015826d042a056c2d589e8942f0b644a6894b128e285c31d8835095222ac505858f1432105a513ca0f1412115c37d8821014a12a442689ea944b1d642ba8461136a26cc51289e510e208540ad85ab13d12896136802b044a044448e8a05865228140d84a218e6626d45104a238e6628863ce81b0943f282446e88db11aa287c46d88d5142e08da50fc83512c608dc29685bf014928764108a1b8952213250cc79506d1285e50482d9014a18ec2df84a90a5a21344b281f5142528563e685230475284e3f98a131142228c3bd841700e20f42509c9e30e5e035433880710ef6229c20b4a119412284422b80a51426233c11b4a138ace115c41084a9014a1bec4fa4a119412115c05288d3046d283e2b38a098376283636b81f50fe6282c50688a3114e2822506ca0d04aa184436b82a703ea20d40388949082d283606a83d10e5e278c450877b1286251420b88350a820a9c3084a0b914a22a4504c86513c61dec503c6710e5d281621a867494070e6416c80eb0c4a21a426280bd0fba034439049ff8732259c4ff4a018e6613a43ce867513ed27fe44280290a3227f629688cf046d27ee1b4841693f304fc1eb8547086a27de19489b1036127d629689eb12ca213420b81f500e127ce0fb805093e31fc44f649ef8a7e27b6311837e93d727ac467823693d714b44b1823711a220d24f4c92f1266279e1c789cb0c65279643882be93c7167c26049e18dda11ba4efc7b908dd2776284846e93b70e3423749d9893611ba4ebc32708dd2756017846e93a7210c23749d183c211ba4e7c46f049206224e6c46f0e3606224e5c46f05ee06224e4c5ef0a69271e0248534938b217c29a49c3836619724e0c0350cb926fe365865c937b14e432e49bb849e19724dcc0cd0cb926de2e8865c936b197411c83c09367197441b83c09363197435f83c0935f11bc0ce80c6935b11bc18580c6935711bc00a80c6935311bc44680c6934f197433182f0934b19741e282f09347197406582f09343197438f82f0933f202429a499d84fe14d24cdc6b10a6926662038534932f045429a49958ed214d24c9c4b30a6926460e08534931f179429a498d867a14d24c5c0410a6926261928534930f14d40168244930b14d44208244930714d42c18244930314d414b824492ff14d420f824492fb14d40ef824492f714d42fd824492f3139c063497783f2031a4bac371018d25ce03a80c692e31fdc063496f8a8a031a4b6c3af018d25ae063882f0e3125a6063828b0e31259e06384130e31259606387790e31258e06384bb0e312586063866705e1257e06383c705e1257606380cf05e1256e063872505e12566178816d018d255e17887c5018d25561788517018d254e39682f092a3005c178494f8b960bc24a6c2f10ede00024a5c2f1038e00024a4c2f1068200024a3c2f1008a00024a2c2f10b2e00024a1c2f1056200024a0c3f5031124fe0308188927b092c0c4493b83122264237493983121754237493783121f842374935831208f4237493383120eec2374931831220f4237492f83120a4c237492d83121b641e0492b831210c41e04929831204ec1e0492783121e5c1e0492586f20912491c07f048924862a88244923f0f0425f865c923b0f04103865c9237062408b87189233062425a8718922f06240e18718922b22041224913828a0912488c7a10489243e2778244921b2004122490b8a9e0912484c2610489241e122805d0a69241612287eb0a69240e29b824492030914330853491ff0914238853491fb091417c853491f70914004853491f3091405f853491ef05dc38c48f58fa21c62479c64d0e3123c61d4871891df02cc38c48ed8ade1c62475c3430e3123a642c871891cf166438c48e585661c62471c7190c3a031a470c71900fa031a46fc7190cfa031a46ec71901c6031a46dc719090a031a46cc719062a031a46bc719003e031a46ac71910ea031a469c7190592031a468c7190dde031a467c719089e031a466c719097a0002465c245054214d2464c1330489231e3c48244918b136412248c383d20912460c605048922fe1b08244917b0dcc00048bb80ee000245cc7f9000122de2a48000916b16b400048b385820002458c6eb000122be000874d05e122b6000849705e122ae00086c505e122a6000878105e1229e00084cd05e12296000835905e1228e000805b05e1228600087e905e1) (ReplayFast.packedGroup 6 0x16d40f1821d0a4e17dc03180ed16960e14194828501b606f43ce8b370c6a06c25e5c2eb0ae12ea649989cd139e0e3c3198ba90eb127de35d87d5123a27dc4998bc708c220c414e89cd139e0e3c31987590dd217845e4c62f10461d2c37f49f78342185c0fd80db13ed2f1e5e183ef0b860e7448e8a01178b12bc3ac4bc388920e2428286e913d12e360d78063105a21ac5c64bc1922a249429089030392134430a840e977f1d7c56189ed0d4619b24f3c3890a0a1ba44f34ac3922a235445988b51162228c0e484b9081e09bc10b8775007a1e6456185ec96971fb45a54bbd96da2eaa5ddcb97172a2e4c11981cd01321bd434184f506920ec4170801b0a8e00cc5dd83289773245445a88b11486240c5dc878515861ed419c84e49777052c04c86f50d06155421f85b5025a087403187ed10762d2a5dcc91511aa22d44588a431146240c1ad878504de1ed43ba83390bda13925dbc6410d392ed606c869c9767052c1328023043a1f042da810107c6135c21f8669025a11a40e283b70ca204945068055104213f45d8c2690b7d2ebe34b866d0ebe27b25a5ca73154a1bcc5a54bad8d2a17d25bdc5b516f52eae5978a0d13f619425d4cae5095e14141ce83ef0b852e9e2f08616974b0e742574ba392d225ac5af817c964f2c9c3ee4ba1952a1d4a4fdca7113f52d6e50c851f16b52e7e1888262973b09a4092805509f927be55b89ee97372b3407949f1906221824f7c3670c1627bc08c89f097332b340d64b97911e2e5612c8b93827e2d865b08a1904492e4648a8ab912da05343328b8f94aa130a5c6c28903952e2e27a810107c62e262da8636970f0e6416c826916e72dcc27e4b7f81321bd439e862110c220c417085cd076200cc1a484f50f520f8c09685b516fd2e162da8349170713d41f14b47968e15c25c0c6f508c21cf42ba86210692218427a87a90d760f8c09687070b6a00cc5bfc21d067e018a5beca230e0e00ca5bdc21d00c52de63e786aa96ef117c2cd4b75908a29fc2c24b7380aa1c84092866908d20eda5b8c3b7024a01525b7c31102812db62818b3292c325844d389ad031d2dae06d87d496d3233c4b3852d0e422b8c06883e916cf1f745b2c625017a13144344b638cea11825b0c1110eb12d7e467896716bb14b45a887209697019442d8b4b0bfd2d6e2578758967b2d5423b872096b3286428f891d0d761f545ac86bb0faa068450c851f123a07ec59e875896b31d640d88b3d1362185c06d8328967b12bc2f08a010c8211842e1883107de0a744e689cf16792d5e56d83d496ab14c4507c83903ae16941c18a0e96a721943bd4b5195c60fa43128869098a02f43ee80d10c0606d424f84d7079219a417484690caa0edc360812506a601540a784fd101e09a401485bf0732208408584a913d61e545058835109a07d458c824c969f1cf437a4b4d88be062a5a5c69505112c2e3af89ed0cda2aec4cf81ab0e9e224c5358b0a96930d3c3324b4785d61d925a2c40302192d0e33d8032968300fc4c38180967f29c40c34b3d871e18cc57285049677081459cc721032619a43874b33966622843bd83d114220fa43128869098a02f43ee80d10e412cde01f869c929f11b44a78240966b245451d882703912cce4f1872f01aa28441f4862510d2131405e87dd01a21c82598caf110692cbe410845707d22cb6312872110d2034426287dd01792cae4a18416965312a431d8236964f03443904afd95fa227a592cb150ec92c8e18882ec96430bfc091877c963f2b6c3cf852710a127ee5478714941722ac4fd8a0a93d70b642c783370952208431d85bf13d52c4655d898f021e2c4258ec5030e292c6e3af89ec9633251c4a58a12962f0fac22f8150962b0bac44f4b138cca2a2c588c14d0e152c3e54a836b0c261994295843700652c36188838496171c2c225898896131f3c17f4b0788be11d2582c66d13d92c0e34a81ae9603030c0d7869508d52bfe2b88afd85d6004257dc3030806002a57cc89f05d6224a50bc94d129620d445588d71416105c50b836913d61e542df8af50b1d2bde01b8603065a09344a3894b142605f40fa8a2707d2189443484c5017a1f740688720943b233c468852d106a16fc50e4af5904212a2579ca0908ae0fa40be4af1909a07d2507c17d0e8e05bc5074aef936626d419481b10f3a036a576cae50c652bae1268a05936626d45024ae987de14141c74ae7836a026437a873d0c422184418846109d228841eb82e107620d2427a83e30b6a18dc080824c95cb21c42d549e593ca056a571c6fb141d28260528a08941b1d8c50649ed841227b2570c08910192b7e2ab826695bb1a141f24adb81d21d0256cc48f03512b5e18e802695ab21fc2dd4ad385ae1be2568c45502d12b3e3e18512959b087c31c4acb872a0282564c81d0ac52b1e13b86a6958b0fec0824ac3866200e2560c8490b152afe15186d0957b10ac09a4abb8f1a137255cc1ef0c112ade1b2806c956b034c3944ab388f2066a558c30700252abe44585c6955b0b743804aab8f9a148a554c22b0c8d2a9e1d180ac954b11644f84aa382e227c2550c7c913e12a7e28d89f0953b08844f84a9b8c7e27c254cc59f09a92a5e2cf835c952b27c41be8534933f267c4f84a93891a27c2548c1a713e12a3e18c89f0951b00944f84a8b90f627c2544c5b713e1)) (q (ReplayFast.packedGroup 6 0x3442618a0f14aa064c25189c313a226dc4e48aa0980f05344b64b8f863e2e3a59bc6a503252c162528b04973303d4481492395761f2c38548b1916212944f6866d0f761a5c35181a509162aa4357827d0ad22a9c49188b1125e026446a8bf7069213d41f188790bf9248e49788d517460a744918c09093e09345028461106221843108c04924723545d1829d118a28ec48a8a431142240c1ad84d1083a09bc10b855f102a1b3c20781c9125224ac49989f7178621841f786210b861cf41ce86f5124605f459e8b7f06be194457b898b0ac20e4c22880630912039c04181e30b3a012c14687d515de093424f860316da2ccc5de80f905da1274142866f079e2ab4423842517321d440dc88d5119e2b4c26d4c0982fa23543018c0902fa262c3018bbd05da0a14327866f166625144a18b6d167a0d7c57b8b7f0ca223545fb834909ea2e8c4508b3712da109c1e7809304ea301a59bc17d1316180c5de82ed050a2e8c59989430c9e2cf40f38945107e2ffc51d88c5122a132c0e48ad1113e0e9c3b288930bb220b41f884cf112a0aac4a38b7f0ca22a3c48e89f91266241c46a829d119e2cdc4db8aa10c4221844188b590b9a25b44e8842718162f7c5a18abb133e05343854b438dba2d2433283ff1685302e4c5869d059e08bc19d8ae100f62d22604c9f710c2188459b4c0783c6018c3418bd89803262c5de82ed050a193c3378b3316da2cf41af8af70ac230042284b379666251c1268ba311422cda600c73d01ce1bd40f183931802018a602c73d18072cf41af8af70ac20b4c2fe4bfd933e2ff2550caa1136d2f7e256876716922d0c3324aa1922a2a54550896d0ea62ff45ef4c01928a250c5bf86511746228407c83cf084e25b25ffcb910e4225b406882b7141e064a5fecabb095a1c2a5fdc9a1134617a25afcb5f0d392fe621383ce96bf015c5af49e995960bd24f2c21513ca2b944f44bf7923a27e417085750762118414e8ba914012fd6565889a97e7117c0c84bf1885219925f7c4f50c6e0d240808a2504992d7e4c58a710a4e121c5af803e97172e2c1264bed95ba18aa5f5c4f50d06078a5d2cba50eb12fa642987cb08892c86590852a97cf1c84334846897cb02541c789e50ab92f162e1839d17892f8e029832310cd2c8e39088cf12ce14b44d789ab12d625a4334846913160edc5914be189ea0f8c04c88790bf92c8e092805509fa09a450e85bf03ea20845098a0d01f2140c328868b13f62c8c1c24bdf95c22d225eec275008d2d86359803297a72b2c5e94b5588ee2d52507c183141d2e565ca801a9433286428f49f996c227e25cbcb9704652e4e5c9854697b72d8421a4aeb88be09ea5afcb25048128c62b882eb03a92f5e5b0891d13f223545d1829d167a2dfc1af865115ee2f54430883113ee2f5c2658b3497af17345eb80330e7a1acc37a8a3096ff06d426b8b87114a28342008b2f0c06127c126894d16622c624f3c44913cd248e257875895df24745774a0596c224745024bb9849a2efe24f860297032a3c3e589930aa61c545e6c6e11783100c0014baf870a0c441a84b8b86922e2a458cb61034a1cfc24586af04fa15a455488b311622a9c52188a1175e2f045e68b810ebe27b45df866d104e19143518bb912462dfc2308b5f175227e40be8aeb093e180c46a829d165e2cdc5068bd70ca12d7e27483d705c22354357827d0ad22a9c4508a2102fa093459e8b5f093e0d7c14e860317aa0ec459b8b2f10c20d243d48a0d106204b432885cd038a00ca5ecc6f507252f5e17085cd076200cc1a481c50f5204b25bfc8d50d5e15a40be8b3d16be0d7c14e89f117ab06d426b8b87114a2f5424f832d0c0628cc5bf4bd5849a251c4a68b19166620d40fa8603109a00dc2008a330ca12dfe5978a0d0ca12d7e4b4896b16bd2e065b08bcd148622c4459848b034a2ebc5e088d50e7e15a43af89ed0cda1a8c5df8bb9104e19144918b8113f228045bf8ba905392e065c08098979b22c445981a5122a22d45e68acb0c8a072408e838b048e2f4e493892b00092f3e05a8ac382460bca5dfc1a50e7e2efa5e6cb6111aa069439f856915522a9c5e6891d0ebe27b433686a315862b444138bcf049a251c4a5894d1342268c4d389b3136a05f419481b116662d7c21a8603053a19d45c6803697a329b40964b8d8ac2114424480830b3a0a342308707106200cc430862104061cf4073812d0dea078c5ba839317192f3e5ca88d50d5e09f42b48aa71142127c3018ba3053a05f45998b6d165e2cdc4a18945141a19444c58a8f13f60bb40018285045a193c370896d084e02044028a6d0ece04b401987a900362d1e1d88348966f1cf437a8b3d16662db4597835f12862514506832d0ca2262c4fd856107260bb42288063050a039c337864f03c603e41e7842712d92eee5648960979b290c45888b3091606945d78bc1122a23542b48aa9154e026437a873d0c4221844fb84cb083a240c48389210ebe27b433686a3166a2d8449980990dea1cf4310886116b21a744c8891d13f20b845e68ba9053a20c41d88bbb08c217341a481e3006613d43d485270bee0f8c09685b5043a018c5a583290cea10d40d887570c6a2cdc5a38046979b1a744c880990dea1cf431088610d761f5450084610e0e15d4418803306920a7427a87a9135626bc1f18683025a) (ReplayFast.packedGroup 6 0x267c176889f050a0e9c3278893180e1c2a513ca27121619b43af89ec944f05f4450827d0d5e2dfc3288a8f13162a9c5388c131812289c327828505da1c54281877b07a228441f4862510d2131405e8529074e02c4534821305ca303c18788d517460a7459e835f15ee158422884890106167414687d5178e0fbc6048c13182a2dfc3288a8f16a220fc5e14b518e4206d426b8915119e2d443348c110a5930264a1894b1811304e4a2894d18132ee45994a2782fa228451385030ef60f4450883e90c4a21a426280bd16da180c24f824d042630244c58c0f061e23545d1829d167a0d7c57b856108a21224041859d051a1f545e383ef1162303c60a827d0d5e2dfc32881b509ae15a455388c5178628941a484f507c615845478a7111aa0a7455585f9107e1eac60980ef011e224c1d3889f048217f416988790e7a0e4c310806310c2121c418869d166e1182513ca2717fe09f40be86af16fe1944547898b154e29c438a82ed050a1ad45d18a69070225b25ffca2717fd2f1e3ac85c3073a12bc5774a279162303c0be8b1903ea289c1f4862510d2131405e827d0d5e2dfc3288a8f13162a9c538871505e61f3c05a8003045a1b8444f83a711260bb4142809d18122cf460a835f15ee06d426b8ba30ad223145e3896d144a0d2427a83e311aa0a742b084510912020c2ce828d151e262c55585f9107e1eac5c88ac701de023c4088c13156e1b342fe86a510f229dc1c9820100c61d9c5fd8033090e1c1c59b869c978f2f1c0be8b1903ea289c1f4862510d2131405e89a3134209f43578b7f0ca22a3c4c58aa714e21c5417987cf016a000c11686e1113e0e9c44982ed050a027460488d517460a7459e835f15ee158422884890106167414688b10ad22aac46284610e0e20c443086210e7a1bd41c9806316c22cf41af8af711aa2e8c14e846110622184310873d0dea0e4c031856108a21224041859d051a1c1c4b68c1516fe19440da84d7118a28ec48a88630696204c10b8771052207245c88c13156e1b343528bf914ee00cc040828117a92d863d58ac710222d840e54b3796b628825ffc8b1181e093424f860304fa05f43578b7f0ca22a3c4c58aa714e21c5417682850d6a29a4001822d0dc2227c1d388930bb220b42ff8447112a16c404e81410cde30245628b3d182a0d7c57b88d5174615a455588c511421c844b680d1084e283c1e78bff052220fc10b834b0f562044497829d0ac2114424480830b3a0a3459b873d0c4227dc4304b37884e000c11686e10dea0e4c0318bf900662f1c3834bff957e2a3c4c58a71122a2ffc5fe8b8f166e064c53b8a790946020456e89c3102e26dc0b0891f004215ac072806502ae25f44ef4bf98ece1acc40249df93be13aa604c92f181205f44c588a1181e2fe423f830f0e6a2db428182130c061dec24f83d1049a28444d089a3134a269c1f4862510d2131405e8bc718192fe660488d517462cf41af8af70ac211445fc896d09f6078c073862113ee21825fcc27d02fa1abc5bf8651151e262c5538a710e2a0bb414287590cde1ad46048b3d11aa2e8c14e835f15ee158422884890106167414687d50ad222845fc896c981b2cf460a835f15ee158422886af16fe194454788d517460a740da84d7116215a45538aab118a28ec48a84611062218431080e703c630340e487711026218c20c87ab18262b1c58b8190981b2cf41af8af711aa2e8c14e846110622184310873d15a230346014c0f8cda1d7c4f64c058bc207ea5fcc56108a227dc5e1886107de18842e1873d01ce0e7437a81e3095e0e4c577806314d203e45fc4c0d904e3032604c17d167a305413e86af16fe1944547898b06be2bdc5d188b10ad22a9c55588c51476245452185f90996107441f875f0f5607244f68ac70cda302449f893d120603d45a48c07180a11fc39a8b6d0c06127c12689a1134626945128349181e2ff44b64c059746301c0be8b7f0ca22a3c4c58a710e2a227c1d3889317462ff44b64c09899605f43578569154e3024301849f049a269c4d189a11476231448a81c915a22cf41af8af711aa2e8c14e8a0508c220c44308621180a2cd43228bd7171930260be8ba3166630241c0896c981328ec14a8a43122a24b44938a4f13ca2474553827d0d5e05f44c58bbd000608b4370889f074e224c2ec882d07e20bb414284cf013a2e8c41f8bff16662db446284cb03922b4420e8b7f0ca22a3c46a829d0ad2302407a8903120e30043108861106211845008bc50aba1c844b680d1084e2ff45078665063e297c59b8193012a29d453b8a79094603c404089d10efe1d4a604cba302fa2a9c13e86af13162ef4176828502822db441f8bff14760a545218915125a249c527889f074e224c2ec882d07e2133c44a809d0cde2ccc4a3824d093e231426581c915a210745bf8651151e15a44508c09120623e4275872112da03442138bfd1542283c33289df14aa128c0c94c178c42039a60ac1b50f0e079c599849f128e0932609c9150e4225b43348c1197fa1c3c5c78192981f13d42b0845105ca224c14283a7070a15c41f581e301ce1a0c3d486f505a60e4c03181cb0eda04b432285fc971f2e3c3324b9197221c844b68669056e1c3c0c94c0d8c8a2f545c64b43940211825efc73308c1302e0c98589166d2a864a38915084e2ff439083cf0cca))) (q (q (ReplayFast.packedGroup 6 0x2f56514889294f32d440be8a2701321bd439e862110c222c4357827d0ad22a9c4628a3b122a23545388a7912ce25a44b589a913562ea439084e914420f5c12682e1016e07340a58265004627dc2fc84cb17c207245ea88d501322ea427483d705c202dc0e688cf12ce14b43908b6100c608742da83e309ea0d242ba85cd00662ecc1148bf697ab2f54031821d0f8216d408083e309ae13d421f8669069211a42ba83b70b9a0494019805509fa09a450e81f514262f8c485866d13da140c2528b810c8a2f425f1c5f9132629c455587ab158e2f8c2818b7e94f3289c04c86f50e7a1884430856911aa0a744fb8a7916a228ec4628aa70ad209f435788b1144e235414e8c0b17222d6c5cb81cd0296264c53880990dea2aac48a85f90996072456889770dea1cf446a829d0d661db40198b9507620d2427a87a907c604b443c86450bf925de3af89ed0cda242c3d58ac712ee1554341887909ea17f41a4815507621a745ca8487006609045918be892ef1d7c4f6866d15a21bd439e862110c2235414e883112ee00cc5ca85cd07622e4c1a484f507c6304253cc063043a16d41f184f506920ec44fc82e097ab28844c98a7115562ffc12082ed05e60a143e786b5016a29a45ea8ac70f56242c336875f13d92f565ee8a2296c31bd439e8ba909d20f5c3b686b3006617342ba834909ea1ea41f1812d10f219142fe4be1944e231451d891511aa132c0e48b3501562f845fb8348982321e42fe815501de1a740f18b5f96be271448e832892ef2b1c4c98a71133e1f2c4bb89fb04820c3c2818213090e248c34e82e511260bfc0478285074e1f3c0f18391087a1df44028be312ba2ab44bc833501fd25de3e58ac7133e227c00183a7045a224c0ea86e112462fa440289770d3a304404781e293f324744fc4b9181321bd439e862110c2235414e883109d20f5c17085cd076200cc1a484f50f520f8c2da821d00c627dc3e587330f3a264c5388915099607245c8890b0cda27b42528645025a2c4c37081b1045a059400182409723245426581c915a217e435987cb1442264c55d899f15561eac5638aef166e0bb444f800305e6304414283a7045a1f3c0b5889303aa1b8405a870b17c620142208ad301460b140238bff82ca288a59bc9fb0f66288a608c7cb1576267c176889f00060a141d3822d0722193c44981d50dc21c2c5f18805040a0cd44ae8aad12da250c07f4c0b9326289c04c86f50e7a188443088d5182a27da577c99312c625940a68bfd05ca224c14283a70d6a227c534850313f530565cb81cd029609945138099116209f42b48aa71556231451d89150bf2132c0e48b35050212944f6866d12161eac56385a9102230545ad8ba30d3a13d421f8349025a0ec417083d717b62bbc031821d062e17f2577ca710eda121c12082f30f9e02d402385fd10f206c42aa875703c5305604c84e907ae0b841d8834909ea0f8c43c85fc96a3289c04c86f50e7a188443088d516a2305426589f6982b2b5460a4b51944e11842ba834909ea0f8c2da80990dea1cf431088610d762354418829d0c6e2ea43ea8b5102022bbc1264b5191aa289c04c86f50e7a1884430846110620a742b48575069213d41f185b5043a018c35d870700661acc13e817d17522d4446789670a5a2b8c1f4862510d2131405e872116d226ac4d4896b12d222c43578aa7118a135c3c3866908d21c3c1db8c0f024a015427e8269143a07d45098c0b13ed2dfe38a8b23962a07525eec16517b9302e332890f14e22aac48a85f9107e1eac5c78ac7032605642c4898b0e2a0bb444f8003050a0e9c116809d03aa1b84029808115c229dc5a48ab918152d465138b5101321bd439e862110c21aec3ea8b2308c215d41a484f507c616d431b810109ae235451380990dea1cf4310886108c220c414e896b12d2259c0be87210cd211a41db812500aa13f41348a1d03ea284c4c987cb16fe27da591caef04992d4651380990dea1cf431088610d761f545a884610aea0d2427a83e30b6a18dc08084d71646242c336875f13d92d46577824c96ff29c451386af04fa15a455384cb16fe140c38a49f7925e27da591c8d5144e026437a873d0c4221842308831053a25ac4b4896702fa1c843348469076e049402a84fd04d228740fa8a1304fa1aec38380330ad215d41a484f507c616d410e80630d0622c43578aa71556231460a87711026218c3d58ac71022078c1058b2296bb0c4404e4ba3944e0f8c04c88790996231459a85fc962729b43b68552975324bc5d44b7f88c215d41a484f507c616d410e8063013221e437a873d0f52000c11686e1118a28ec48a81c9182a1acc2a98a6d025a19142fe4c15918a026437a873d0c42218435d84610e0e15d40198349166a13d41f188790bf927764ee89d098272aac46287af166a1eac3b884d310c5289e13e8aa70d5e289c558836b1826127c126817d13162cf460a8665129625345bf8651162600dc04288e911aa2e8c14e88b515562314535866d0ebe27b2535c56108a21224041859d051a1f545e383ef17860efc4cf8a89131629c44a585cf112620b41d383210932227c38a8507140a29aa589c665133e233c5898b5c94d71584230883110c2188439e82d30bfa29ac1b68c09920e2622609cba30c0605f459e8b7f182630245b68c150ca219944c589fb1512) (ReplayFast.packedGroup 6 0x22d413e86af02fa2d444fb82430c2623a41b58ab114762cbc46a8a2701321bd439e862110c20a744188b8713f217325c3caa704fa1abc0be8b510e42135c3098033170e2d4430980330ebe27b44c68a2701321bd439e862110c2235414e883108c22a9c45a856904fa1abc0be8807010a2ffc4fb8717083a2f141f78b5b11d20dac5588aab177a1e1c59e8ae50a0a28141c78b0f13ba0b940108922970f2e1c3284b2f8cca1e1c5998b2f16da250c4a28a0d0ca229c44c58715168e0bb40018285045a193c3708af712d9248e0b28b99850a22544db4af7884e20125a3cbd3168d2cf6359899f14e2235414e8b3d06be2bdc4628915148619b45cc83a7016210f444f880504821c544ae8ad7090e0c3c28185070d3a248c2e78a6b105a29a424c89551312241c481827107a92e66336899f14e214a43a78893173214ac187844108962b844298b810c661a744ad8347180e2ed44aa8c0897ff026437a873d0c42218446a829d1062118427483d705c217341d8834909ea0f8c2da821d00c6184c0198bff13ba1e1c5978a0d0ca2262c5de49dd94e2184c019836b156219944cf899304820bb444f8285074e133c4498b0f173227742954b5196a2242c336875f13d92d4649786af16a21944506882102fa235446788a5181e259c4b4852d106a1c842df826909fa015409283b708d219a426b8ae70c6e16d41f184f517ee0d225cacaad0d3d2b9e3ad81010262093429e8b1905d207d432a884d0d8210041a989ff172f053c4074c0f9162303c0be86af16a21944506882108ae0fa43128869098a02f45978a2701321bd439e862110c209f42b48aa71556231451d891511aa233c521829d172e07340a5826515ce2e545ad89f70e4217e4265841d107e1eac0e48b8f0dea1cf4310886111aa0a744188a7908c12e3e26b87870cd22e3c234870f032629c44c588f911aa289c04c86f50e7a1884430829d106211845ca8ae702fa1abc5a88651141a2d2459748f9876e084c03181250e2a087402a82ed0b6a0c5c27e82850aaa17f4134814102aa03bc00c85bf0d3a078c481852d0a4e13ec47c82b709d52e5651380990dea1cf4310886111aa0a744188a0108c12b9e46a8a2701321bd439e862110c222c43578b510ca22aac4628ae713ee17e43d58b95118a22c446a8a2701321bd439e862110c22b9c4fb8aab0bf21eac60985a910222e8a5caca2701321bd439e862110c2235414e883108c21c845ad817d04fa15a45538b9500c630440198a7913e92e5646a829d172e07340a58265004608743e085b507c613d41a483b1144a2e541268033020227d626b8b8794e2263455d899f141a208446788a311422e1c334840108d20edc092805509fa09a416c85bf0c7614b44fa86ad029a0f44385877b1126140c58a871497472d6c34e88d5144e026437a873d0c42218414e89f7172e07340a5826504fa15a45538ba309ea0d241d882e1172617f443c83170aaa08740f18b5f00c52b9e13e86af16a21944506817d11aa0a7457384d7154e29c44c98a2701321bd439e862110c220c4230856909d20f5c17083b1069213d41f185b5043a018c5ff8241113e0e9c44982ed050a19bc35a87330f3a288455d899f1042233c45087210cd211a40d883b70f66049402a84fd04d216fc296896312ca0534534870b04ea0e044b783ce97332aec4cf870b064611925a8cb51144e15a45cc8063043a16d41f184f5069223545d4829d076227e41704b5194022d425ccc8d5144e026437a873d0c4221845a88b9917521d7c4f6866d12162f844588aab13ee17e446287ab158e28ec48a84cb039228844b5896904fa15a45538b61166e0bb417982850f9e1ad405a8a6917ba288a5f0c8d5144e026437a873d0c4221845f089f694f323545f148ff85d61c4a5ccc8b11556235451380990dea1cf4310886116a22e644fb85f9118a1d7c4f6866d12161eac51d8915099607245ad88ff053a2e5c0e6814b04ca29e40be86af04fa2a9c521898b182200cc5de8b490a4224f42fe8bef0f0d2d263af89ed11622aac46a8a2701321bd439e862110c227dc2fc88c50cda242c3d58a3b122a132c0e4883f083a09f45538a4316922f8c3c34b498ebe27b44c58a71158e19b44858b5b0dea24545a488d517ed2d261a484f507c61a0c43c85fd0032055407789030d3a078c07a84870a4e2d241208ae115d52fbe43c831717de0f8a575c18b15d61642608c6f50e7a18844308831172a17341d88b93069213d41f18683182128be14e8b97039a052c13280230a221d6c5178637144a2e125decb33177a250c4a282ed00060a14116864f0dc22fe44b64b9994022d425fcc42717f124fe18882aa94032474500493d907e107449e893f17322d2259bc98b166d23fe46a829d144e026437a873d0c4221844588aab118a23fc5ad89f70bf2132c59a84a513da19b448587ab0b521a744c88c1491ff289c04c88b1116a231451d891509d20f5c17083b1069213d41f1887911fe289c04c84e907ae0b841d8834909ea0f8c43c88270bf923fe0e4840f042e00f42fe8c130f5e23fc1b64b478eda1acc09680330f522e545a34be3940a093408086370b6a0f8c27a8bf706912c864c6814d17f92fa63e58abb133e214c5908be896b324cc5ac4b459576267c220807b045e11944288b4500152ece1f48ae30a59)) (q (ReplayFast.packedGroup 6 0xa7439089171236287c13484fd00aa04941db846913c619a41f784d7126206d41df809910f217f44908629027a05fc1948ae503612ebe56d8ad51346269423e8b5715c22b642f581e302120fac5d782b8960324343368b1a924704b43d4873c970f17ac486868d15b61c5c4da892116ae03640d880fb15c22e1c23089b301f60ca440c8ad712421a3456d865b077e259c5ad829d1232245c48d87c702c604f25adcb8515d605f44d389a1051a20c43ea8861178e036c57282030f3a11a45ad83b7024a279402a809509fa2a6c5488269124604b439585e716022dd25a3cbef12ce28941a484f502fa251c07386830c421bd44308099106206d4390829d09ae19a45a38a1e92472ef4457869d12ce251c50f829d141612a44918c1517860efc502846110622184310873d0dea0b4c1c985fd00c623243228b3497872e1414687d5178e2f0c1f74c15970a259c4a38a1f053a0a343ea8bc707de2f0c5de8967128e287c14e8c15141612a44918645048603045608a3d15962aac50b82d90732042c19b89dd131e10144d189a1154e14bc00882eb0ae2072c567840b012a2994495818c982b17f4169873d0c4221844188a0508c12cd649087d90c520db25b6cacb0fb20f6c44d4c1194da30425ceca0b0952248c134817c93d72adc35249ff933a2aac1b7825b0a5d278e5e387d50d762184310873d0dea02640da84d70cd21c825b3cb670c061c840da849f09ae278c4ff866903ea042c23489eb076e2e740be4b1d94e22ad40f98b1c93ff1c844ff866916da1a225acc74312122d62603c4250e7a17c43104b5394d20c4435a48a7958a03b2595c54104aa0f4459588a711462d4a595cb2b180d2e5e32a86c106a62e5a5aacb550e412fe617083b096cf1c845b38af2970b16740418aeb89122fbe2288bbd8ac222be457835f177928be0988a21944224dc5174a2197522882457c0370c060cb44574b339666180c24f894d04992cce0be8945166522be50e824c977f170c5e183ee93c72c641264af195e22efc4f14af1929609324f1c17d12862cca503ca0713c52ed649e8bb5095124f649e8af1115e228c511493d91562cdc41a4a2390ca284a59bcb371446031c3d182f09447288c38c86f1018d288e00087bd05e12cde59b8a23000214341784a238e320b340634b37818e051c1784b6195be08fa505cb1903ea25344a5858f109a1e5450588349423251c6038a1107d205f25f0cad710052d7e55d852a93eb2b142484c119596269c4d0811b153e1b225d1c6870a062bf655a8a7115562bf43864c13933a2aac00887650a5e096c01f4b498a7a0ba24b0cab70f1d27f6570861a9413282411b4b87936626d45c3832895c72abc1004bab928e093424f8603155e05f43c98baa97ff2ffc0be83e915c614b4467823695e705f44b383e915e62b8c4fe4a0f81a2283a564cac90e3a258247ccb79032d29e630f8a7b10092e3e42684e2981f2adc26f4c098ece1b341bd49358d7621824f3c6210e7927964f2855c969f02643108b4e95ef15d41a484f507c616d431b89cf115a0934080817d09ae2ccc301849f01321bd439e862110c220c414e8a1f15ee1c82498c931126a279a4f6cab513d92ed6469892301d6189443484c5017a1f740688720944313a41eb82e1016e07340a58265004614443ad86a10c6e09342da8a2107c6118427a85750691301e06a83d10e5e1dec45089e294d7127c0f34af78cd22d1e1348b6d88d22dc65b884fc97930e3c31986e91791248e16c863b046d27764b2855b070215e409c8a12961f267c55d870a95cb2f6c4b3867508c21c8433484d7036a026437a873d0c42218441889370539286e0da84d6943b251c599817c93d725ac4b4896705b227ac50e8795046e282c31d8a1b10692cf602c8a4d0dc92d9e0688b66977b2d543904bc588060c0a5ffca0908ae0fa40be4afd95fa1c524f6c6d513f527ce48a8abb1212297c1ef89f297d30ef453e87e296b32aec531873114ba130a4fbca710e2a2bf450a49f9955e22e41394bf79596269c4d08b7510ce2eb65d681ae95cf19b458d4b51925e2d425b4c7870cc92cbe10a855c9403059437387e497c7267c29581210e152d465a880850c2623a41b58ab102fa289c04c86af04fa15a445a8aa71556231446a88a517c625a441a8a0100662cbc39088a512d220d446789670a5a23545b486b30ca2283441085bf04d213f402a8125076e11a433484d715ce18dc2da83e309ea2fdc1a44b6980c608742da83e309ea2fdc1a44b2f965e262c46a8b6907c613d45fb834896d327343908b69135626a44b5896912ce1bd439e862110c223542da88790c6e1d6c4fc8ae7020219441268b1903ea27dc50e83bf16b209a427e8055024a0edc2348669085219942fe836d12421a7441d8be8965f018c10e85b507c613d45fb834897c7235451380990dea1cf43108861053a20c42308be3165d27e653888cf0a5a135c3c386690cca11a44cf83b7024a015427e8269143a16fc0fa88211426283432885030e2a176444f800305e620b41d3822d0f9e104444981d516161b8405a852b10ce241c21988050eee254c01089bd068928065d480990dea1cf431088610d7628043834b8783622f6c33a4b2f91aa289c2b48b2f00c608742da83e309ea2fdc1a44b2f91aa289c04c86f50e7a1884430829d154e) (q (ReplayFast.packedGroup 6 0x33ee46a8a0919f6236c6568b2914162e245d884d716e533e65b88b8919f125264ad895d15c52cbe5978be513962bb25c7cb8f129215e42c78138929325144a48a1299f728bc5cb4cf989ae2f9a67bca89198133d640d8ce699e72a244c58213040a33c66608af9161d2e7646a8b9c974332d45944b45968a237446d88d5196a2ec44b2896314462ca45984b4591aa28225c0cab514e22e02516c995155e28b24fbc995156a27da577cab515122bba5a5c91f138a2d2a5b6c04f082e1dec41a833716d9281e02784170ef615e401d8a0698132abc5428c089577298c55d831f09852b6e56d899116892f762168ac117b92c7e4e38991163d24e649c869507e22e82529c6950b82294a483c6950822241a677c6950c8602a2676c93901222e82675c6b9120d33a62b98906940329c455a842d14012e564ae8b9499cf257455680fe95bb2b742804ce595ba0842671cadd02ad338655f89a30431337e56989ab0145337655c808a99b7298c55d85f299b3298c55d805099af298c55d834e99ab298c55d81d299a7298c55d84c299a32b743d84ccf93462afc2854ccd9576267c2324ccb9576267c3eb4cc99572073a663cad90619331656989ab0a29330e56989ab072d33065388ab50e292cfe55a8b3e997f29c455a87e4929f2ad4538894e997b2ad4538824099772ad4538846c997326a4568860c996f013c20b877b0b1e2db2537ca410d2a18045374a99957a268454c4a97957a268454b4a73923e1a542ff8a729693247c0978a72941f1c845078192945f1c845178b48976305f45d8852c97672ecc0be4b97972e05f265ac17d04d20b62659c17d07d2115a658c2370ca214642004a0d846e194431d8a0c995f08dc28c810a97270ca401986750e0d2fe6194829d17262fe25aac32900662e4c2e64b6396c60ca25b5cb6b0651305e14e83d717f127c64f8829c970b2e14146829c95d72bac101812c97df078c60b8bee94d709343328a6b16a92e261268b89020132b6014852c99570e3c04a85050d252cbe5978094995317c42124ca78bfa21e404c4bbd977a0b4c2fe4bd980c62f644574c058eb230140d84a198eb21a7450c84ae974f2e9c3ac4ca58f3a06c25edcbdb0361328e01983d70b99288601987330e0d2fc65108bf09943185442e4a4f89920c2452749d182461b1c4e84c9f824622724dbc403032a26da534c4030c9629a264ec40309e5326e1758301136d2a0617580691501326617582bc992f0bac0ff4c9585d61c125e1c0bb050e2f0a649c80b08713246405857a991f11cc0f58a80991b11cc0ba8a68991711cc3484c898622133c4e84c8786220fe407e4c2b86220aac615496d8622193c4b648ad862219bc4564c858622111a641c311033d3206188816a98ff0c440644c7d862216c263dc311082931e6188839098ef134c3b88bc298eb134c32f4c738ca20e642004c718ca220845064b2b906a15e419b8138971f20d42bc8b8f165531be34a878313a131b634a800f136d31ae34a87ef1501262634a8499131131a634a823112d9319e34a856d14d1319634a86d298c71a541e14c618d2a161a62fc295149d240e20e890298bb04745e14c5b8d6e2f0a62cc4cb178524ee1ee893a98af04a44e84c5585322742629c42113a1314604b80fc989f1c8c4db4c4d86c62a02625c17912d931263e9896c988f01bc4564c458dfe208a621c1a10fa9310637a8098987f1c9c2344c3d8732042a503c42f140d2db63ca8a0786d2281a609cadb18252fde56a8bf69683131c4ce8aab15b6149c0468b4094cb29945b64b13955e2c4a566cacd0ea12b2e565800498772b6c4284c3995b6177a61bcadb0b2130d656a82b8958b2b141f54c33958a1a2a618caab0fb530be555852e920f241c3bb4c2d958e1f7a615c8e10db930a6566801c956f2adc3ae4c27956e128a612cacb08452b7e56f865898472b2c3644c21959604aa60fcacb0535307656a85a298372b543714c19955e0dea550caaf010129d656a844498032b544334b8d959a037a5ebcac10689300e56081ca962f2b040234c0d955e154a456c8ad079d277e56f886c96472adc0f8497795be030a5c8cab11111302e567852496ff2b5443e4bd1955e09ca4eecad50635285e565818c982b2b7c15d4ae595be169a529ca530df924c6562839a93c72b6c06c4a1f95b611f248dcae10ed5232e56a85b893cb2b042784b5b95561eaa5e3cac70e2129ce5398064975f2a9c22d4b019556060249dc93b10e524fe4d48ad10f212c86470842715160e040a684ad16421b7449f82e496bf267c5af4bc3922a07225feca8b17f92fee5608bfa97c72aec5f149fb956a27ea5bacacb16e92fa656f8be894f32abc53c4a6f92b629ba59ecadf16792c464cf8b1093db26544f64b4795162c8259bcb3706992e1e4cf8a8b16bd28165028b8708c22d1c0f14b1b95b60aa248bc17d12ce28941a484f507c626d44a389b3122e2ef458d866d17862814580846103b22d1c41881e310c22e1c31085fd0e7a0b4a580caeb177a2c0458d855b0cda101455589a3134a0efc5028461168e20c4430862104061cf416985fd124218a45d789b301f60ca45c2828d0faa2c0456d8bc7136a2b5c40c81b116b6279456d8ae103fa11f440c8094975f2d5c5d78ad90bd62b4439581e3025a0fac59a838511960c442e987da922f) (ReplayFast.packedGroup 6 0xd245c189e713e2329c5b34d4b98822d9c4f88d4a9a6326046148d291a7e22145058d31114e259c68d8b71196226043b38d39036a135c5f34cb199622f9c26b81b51882279c46f89f0914f26042ba83491706282c68d8cfb1aa22dc44c0857506922e0c45389f113ce31040da84d717cd229e6538b669aa3354445388d51302259c4f889e7188206d426b8be716e232d46618d2912e225d446988d11416268c4d28d31158e1ebc077820f17de349c619820d1796251c464876718fa2e945df8d471aa622ba4a3c94718e5354e51e864518b1354645388cf14162bd45d88a1b16e1353e54f80f7193e25da6a6c40917e9229e4538c41036a135c5f38a0b16e2346a453c98113ce35046844bf1943a2fc45b481b51882229c4f34a259a8228945f34c299a7e22146574b19999a2be46704cdf890e2f3e5e78bfa928f25344a38cde9a9330dc5928ce09a8b28746a288d51a922c644c08b4f173a286c5b84b4f92ce043c5a74b199a92351446a89c7143a26d44d9891d1a12260450d8bdb16e22e7458c8c291725350e4b389f117ce28964f38a2509ad34e62ba8349170631044f38d4118fa1ebc6534b1992ce1ab45a7c9f1169e2da2512cc41036930a6614809f0f4a28941a48b83174a2efc6a48d4511a22b3c50e8a0b129a2c6465a8b9d187a2cac46085a918b2286451a899118e612b45b48aa7036a2dec5478d389a93351448a8c29138e26d44d98927123a24b46848a1b17b62e945b88bbf173a20fc6a48d2f080a28d452e8b9318be059c47d8cd89a93286c5b88cb5187a35145ce8d09130235045d488d111aa30a44a68b1916561a046938ac7159e35246a180ef17dd352e4f38bbc9a9327c44f38bbc9a87268c4d289a112ea25c46a14cc3987a2f9c6614d47934626845538c02920f20fc48788c1120e336250dcd09130235044f38a1a9a8b282c68489811a82279c62081b509ae2f9c5b88d1a9a8730cc1068bcb154e300a46fc8df11ba1abc2f181d09a8324dc5d489f09a7f28bc5cb4d3d93e2279a69dc4b10ad2074269cc4871a69337e3578cde9a6f11341898739165d34d64d189a1179e2f5a699c5eb13c530a66148d31938e287450589b5136624dc48e8d0913022f6c5d48ba513e22efc4f385f9188206d426b8be716e232d468d8b9d187a34a45cf890f12162da458284ad18e628d43568cd117252e7e46088d311a225344a38b5b11622e7a614c9c7136a26cc684893717522e945df891d13022f6c4f889e7188206d426b8be716e22e742028c29172534be5058cb5173a06fc6394d2d946a232462c4907949631625ceca0b19ce2bd2614ca1d114e279c6208cfd16ce06fc5f38cc31851229e4538967173a27c2453ca0b15ea2f9c5b88ce79762233c68d4b61919e32b2614c9f113ce282c6398b29146a2ef4668c8c9104e316266bc9090e86335a5c6caed15d1275e4e389b5136624745ed8b92930326d44d989ca930b17ac5ab4bcf979e32f267ac4d713e22d3e5a781b499872dc465a4b9f916e2db2694c94d1632251c503cb2b114a22a44558a069a5724745ed8b92939724745ed8b629a0b26d46824a1b9882286c5f34ac5944a0d2450e8aeb1246340668089f099bf178c5b64a2d9216040c5ad4d09938e26d44d98d0898fb271c4da8ca51441271e50e8935170a279c68049d993f233a605381d0992b310c4da8c0499c3084c65d49f792ca258c6334c9793622d8a4dcca91197525263d98cba942b261c4bf8a8f0daa28540088a29129225fc54786d5130e28540088b15197a26e4583841b192e225c6328ba313ee084c5e285d315ce1cd418787b308fe33844d2894b192a33a44dc89d913a6271c53a82830d662f82674cce90f36121c63e8aab197229b40188a2c98fb30d44d58c7d07fe25b263ecc81161a31f46058cde992b252c4bf8a8f162a32f44dc8c951452321456289cf139625b4674879b0346121c6958a79053e34a2562c9a5161a268c56289a7129626844bf8a8f162a32f44dc88ff192e32545e58a29190a32045cf8c7d18f2330c67a89b9192e32044c2898112ce32244eb89c7171a2a041688c2b198a010c42b8be099eb33d45718ccf19d2068c66889a7134a068c2438c2899872c3456289b9190a32045cf8c7d18f22a3c53c8c0d180629fc6618967053e32245f689d3138e2d845f04cc39372330c67388a719a2068c667890699c325fc5478b15197a26e45cc4c0b92ce3222695cc851a5629b41688ce1181534ae571881b1a5325e4672893a99c315946154b8d948a0bac11380a8999f273462448a7914e333c5c64c2994da0b446058c290d322b146614c29914e333c6144cdf94ea30d41578cdf19c22b12693cbd913ce15d44f8834916ce2e0c5bd4d2597622822519ccb3141122be51988ae937f26fc093881719c5348e2c481590f262a3c4c58d21056e27ec53b82ed16ba27aa690c98b0a062a3c3c98cc1179a2b8a68fccb5141934765d58427115a0bb261fcc3f16e2346e65a8b289a332e0c6208ca7001a248a68accb51a29345e5d98cb3119e282268aca0d1a1a31c2689c98f15222c72688c8a51152343e4328cb69a1b233c5d84b85926a2e144f38d0b98822d9a684c91d194a2daa683cae912662bb2682cbdb1945340e5938b649a03310467e4cff91aa32cc5044cfd836a2ee426b8b9d96e62e7246dca0b18d9))))) (q (q (q (ReplayFast.packedGroup 6 0x27ea56dcb2d17652f864328b6c993b29b40e28c0c9343295455d4aef8f262bba5a7c7931316109c2818b4f14f1269e51084e9194a26c45c94bad84ea22b2529ca5318d5317e493892d18bd35166598a0895fb2a3c57e4d2d8bb633525d1c60f131e2a3c5d14d119a222cc2523cbb9176a26cc57a8b2716ca32ca4d9cd11171d33fe5968cfe96cf15d41a48b83177a329c4f38b6713e233fc5b28bb9164d34ae5dc8b26938f271c4da89b31a552f0e2a18d289833286c5b88b9c979f121c4258bce924b24941d0836c986326046188a1c973f0a0462c4c319a122ea44c08ba5177e282c50d8b711862346c6a98ac5173e32d44da8bdb123a30645e189c71366291c6398a351a5a33445688b931a8a26d45ed891d138e26cc5058a1b16e230c468d8d09174a2efc65a8ba91302354c5628a4718e628d46688b931a5a2b445d68a1915ce24344908b9f0e2e170c499892f1832269c4d08ac7018207646978d0b0bd62d5c544881916222cbc2e785e7193935166a28c3118322e7c4cc8d09175a28645d28bbf0e2e170c499892f1786245c5448ae916222bb45f9837707fe2f826a2cafb1a5d2f8620d8c34993b2c0c5ba4a47975a30c460c8b9f13322f0c4da89b315162d1c523800b0b9e2f0464e8b030daa32f46088be09863286c5b88b9c973f34245d68a19174a2efc2fc8a1b16e232d44c08b9f14392eb65d6898114392eb65d68c311a122ea44c08ba5177e282c50d8b711a36354c5628d451832266c1778cb50b8626d45ed8933125e24a448e8927138e26cc32b83b9172634bc4138cd11a5a292c6398a8b168e002c2e78bc116063044597854b182a2b5c5b04c319a122ea44c08ba5177e282c50d8b711a36354c5628d450ab630640a6899b196a2f0c5448b0f0016173c1728bc5186230bc4c386d515b631cc6058d2d02862a8c6574bad94362dc45ce4caf95a224e26a2cd45195e2b9a6a2c981143932be4c08c291a5234245d28bbf0bf2286c5b889b517b624745e189c7141626cc6578d1b1a8a2eb456387af01de34bc5c989a31a1532be50d8b7117392bee2ad8999151216345888afb185d291e1528a46920729dc4f54a4795162d1c5ea8b1296c31b5465e4d4392463102674c11319d134fe04d8607023e24c2614cc3d185234fc65a88d51a862dc2685c5750692342a69fcd3f187a2d846144a499492291c4814c199302306450e4afd8daa2bf250ec57506922e0c6538b67143930664c08bf1138e282c4da89b3123a24bc4998d0914362f6c5d48ba51a822dc42e18bbf13ce32d468d8b9d107e31046a981b5158a135c60c8d09174a2efc2fc8a1b16e22e745058d1b13022ea46578bf1121e26046848d4113ce31040da84d717522e945df8a0b14362dc468d8d53158a234c468883f03ba24cc4978b9d196a24b44938bf114222d944d389a115ce24244648ad111d62ddc46988d11302282c567833f038a34bc4ec8c7296ef2dd41f98b771a622e945df8ae1192a2b845d28bbf0b8626045e189a71342195c0ec80c1143234bc0708a0517ca2ba42f38aed16ea0ffc58185f5183932562ad898f03ba2dc465a8a631786282c4d389a1192a31cc52e8c5f148607444fc8acf14e934c66988cd918e629545368c091671232648488c9107e2f0c5088b651416269c4d08d2d18b231cc5208a4b038a2aec6698b391572302436681490f4e2c0c5ba872b1816156c61d490f921e34a4563820f01de34bc5fb8bee98332e4c6688a41149628d46398ae7178628445b2890913e62aec5978b391526304408d86cd07e62ddc60c4c3b87fe30aa4c8cacf16e9237646e8d42942b1b544ce8a15132230ec66049a38212259c4d189a509f630cc31387ad161a31945bc8351163e31bc3ff8c1b186a0cfc65c4bf792ce26046a98ac517860cfc0848bf715a2241c5708c1b1462351a4ecca5d13b133d63228a3d18ed330e3ff879f1719300e4d189a1180532564b389a7134229b40e28c94995f34fc4428caf1986235467a4d45941632d468d8c3d1a89243e694890f1aa134d65478d3498771cd423f8c3b11f230ba4c8c991169a2c5413d8011182627fc61d4a1d8aea0d245c18a1d194e2ef467e8d3c98071acc6014b4f979a27ea697c57506922e0c50e8b7b19fa349a69ac84b1a692e7e5058c3d173e2ca2611c6a316b52e7e694891302aa2e7a5d6cd29041e351253aca75175a2dd264acc9507e6106c6118c1b15460ffc62a4c95960e2a9c6174d539192354a6a2cd29121635465cf8d28914f2a245af4d35890e1acc69a4bc39786286c5b84bc393022f0c45388d51aa235144e38c95143a2e746978967080a2d3c4f889e713ae2ef451a8cd118b62efc33d8bb69787286c5e188a711aa26045b88b9d12ce27c44f38cb1143a35445a78a5d146a267446988d11a8a269c4d081dd13f22a9c0e888c5014e31646938ad10772121c5e78bfb14f629f41448b03177a30943228ac497872efc5d28d0898b7297451a88cf104e232462d8bc318ee324466d880b0885336e043832f0c6234c466d88cb13ba2f444a0849315a6224466e4ad395a624640f64cb19aa234bc50d8b709a172fbc5f58d0a914f282c68d8a1b16e1337e1dc89991512163466f4d4b84a6124c5bf4d01996a31ca5f7c575069228745f78beb1a0134c64848a5d19b135466a88d3111aa26046a588d50aea) (ReplayFast.packedGroup 6 0x23ac5dc8c41126a231c4d285f9150a04dc6198a71151e262c28189fb0bb20bb45a68b151782319458683ab05f6106c44986e116262d446348ccf197228244d589af17ce2dc45d889e107a619cc5b48c9b16be2c2c1ec8677187633ac5778d3093c3308c5168beb158e2782616c56916f533ae2198ceb185a00844de81370ee62dac6044c3389ae27644b48137121625144a18c41118e17e42ba83491562308c5f580f90416262c28189fb0bb20bb45868c69135626bc6198be7158e2dc45168b5b176222c45044c4d979215d41a48b83189a15d41a48b83179223ac5dc89a51712135c5f38b711a2a029c5bd89cd135a26a446d89d912d220fc67b8b7514de25aa5baccf70aea0d245c18b8909ae2f9c57989a516ce2f244758bb913b225a446d8b6516e234540538b7b131e138451b883f16ea33dc5e4857506922e0c5c484d713b225a45f389a511d62ee446d89a9135a2dc468a80a716f6263c2708a37139a31045428bf5151233cc2ec82ed169a2c545818c79000e20a4008889317ee2d7c45a80c10772246c39d8b9517b92dd65b48a5d12122d6455d8bb1167228245338cd1162a00445ba8c94989b33ec4f84a6f94e2263c2708945133e2fd45448cf30bb20bb45a68b15178233bc5818c790756001c414801111262fdc5af80c10772246c39d8b9518c229bc62686c3153a2a5c5cc827517ad2dd60608bf6972b2c0425b8a9f172a2dd456f87ed07da2e62699c921121a34ca67bc57506922e0c5c484d717ce26945e488eb16e2345451b8a4319ee2ac42ba834917062e2426b8be7134a2d9c5e488db16e2345451b8935150a05cc6288575134a2d9c1a48b831712135c5e488eb17722f9c5b88d1511b622d40b98a37188224d41218a85137615d45e4834917062e2426b89d912d2269446d868717ce2bcc5b388eb177226a44d68b6516e234540538b7b0a0613844c78bf505da2de45588a890bb22c0c58a889300222d34414800704f605cc51b89cd18821f9c0ee8bd114ae1d5459c8b3b199a2d0439d84b7153e2b7c5ba868f0fda31b25a0cae1139a15d41a4891b192a121c5a08d4a9377248c5e984091a6131465d88a0919a234c267bcb6914c6297462f4bdd97ce2dc468a893504860d244918927125634c406e89e896032c0c2818687131e13844568bad18da2a9401087ed14e62dd44c3867f16012f464c78bf5162a224c5a6882907560bb463c85d916062a240b9899f1562140c538868709c22f445678b750fda2e645d68bdd02ca09d41da8cf7077226242d7844b18a2333448d868f07da2e524b5cb690fea2d6469248db8aea0d245c18b8909ae276445189b317ce2dc43578d149793279c6208bb915b6340a464c137131623241768cae9847242c0778c22934b26945e489e718822b6a4facd11144533c64c781f30a062a2467849a5934a31044f38bc9926a24dc5e489f0978f31844e689af13562f1c48d89f512a6024c6908a7911b629fc536857f153229ca4b4c57506922e0c67d89f112d225ac4becd111425313e0088b07162a2cfc0b28c4e9a97352c5f54b79955a1c245bc4cf78772263c329850319ee17645818bc1162a2a2453883b5133e2514558897d19d626ec5f789bd040a2cec6778463189a2f444c88a6e96f332a434d88ac934b2ee46814c9b9512326a5f7c99514e215f41dc8355163a140c2ec82ed162a26245b78c8319d613ac4d88cc697ef1a1c6174a6782b22a0c5334c3b81f227d2604c1370d6629e24f0c0f9041630ca577c6b30f963002627c021189d26de3d78b5a94032f04500894f004226da64dcb0f0016224c5e08a01129e008464d4cc193163302564cbb9121d2dde5dc890e950b24dc5d489f113ce31045428bb9164e2d946598937175227c44f38c4115e22ccc57a8d111426288c5dc8b2716ca35145da8b77159226cc5778a6b037e2e4c5938b651a8a28ec52189151a46283c52a8c5e96ef2e4c49b8ba913e2279c6208bb9164e2d946a28af116662bd46888a231476290c48a8bb518e2029c69386af13662ddc5c98915021e29ac52e8c5e96ef2ddc5358a5d18bd30ae0df8427131e01341c08a8f1746140c58e897b05da2dbc61589e109d53316693885706aa3312564c9e71882289a542c937175227c44f38c4115b62ee46814c25950a3092610ca8b17c5341e4978d06984b16245714c7f912e2c0c2e98c7f184a2b246104a75932a043c5448be297cb170c5d24985930a2faa502c1bf19f52dae4a98bd6974f07dc12b8d24980b0f4c1b58d249793273c4e6892f12662f24621cc43123a30145d38b6a992b24d46a08d31923a269a696c31f1a5a2aea60fcbbb183d235656789e706920b0c2408ca91246211c5368aa097ab109c5a38bd514f12d162ba834917062d144f8896912d6288c68889d91712135a688cd1111562cc25a2cb4516e22f9c5c484d693b32bd44ec88d5119e2f9c4f88b7112ce2ec24eccbe716e22e825fac50317e92dae4d88b6a96ef2a244c6896512c605346888b0f1426002c2818bc117e923ae67f89f1165a2bca5faca8917e92eb64378bac97272efc5d24a4f924e24b45274bf597ea33da533ccc117eb09e465d4c7598ea2fd45d28a6709d22e4a56dc8cf17722b6a522cbd515c533be5228cee919303e410588ac9a07340c6a2490f95ea340c65949a38f26140c4fd4caf8f26)) (q (ReplayFast.packedGroup 6 0x24744e38b5515912e5e5178b96926b24d44f38c41170a33f467f48a99152229443288ab196d273e5788b3313e933e64698cf91741328e5938b8916d12d565aa8ca317b726c45ed4d4995063522589cbc10dc22c4a564cac9139e2bdc49b89f0984326346104af795922bdc4f38c4115e22ccc4518a231a222ee44328bb5187e23445018b6c91472b244f38c4117722bc45998b771a22284c4518a65144e26cc61589e7188229945bb8bb915e22ccc6888a131146289c4d98cf114d62a9c1f38cff170a2d9c54280a714ba349c4ca8503189e34ac62e8d309a57279c6208d451a562d92615cc2b165934c66988405018230ba513c9e71882289c6a28d2b16c92cb65968c7094cb279c6208adb1772340a575ca6515d52b265648bc918822d144f34bc99792258c4b28ac9144634445dc890e95932f245648c4113ce259c49b89f0948b05345fe8a8b14892b265738bc9159225944b18b771a22284c5dd890919e229aa5ddcac916ce2f245dc8bbb164e2d946598a3b12ca258c5bb8d11142623ac4f388c7150a2bf41218cf114d62ad45ec8467014e31c421381bf1a4229b4575864517a52ad60f98503156a20fc4c783e719fe2e1462c8c71037e348c5a78d1d141e1acc13a8a551a5a2df262cc1f30a0620fc4c783e714ba1fd462c8d5315762b445758a0f0656299c2ec82ed162a22b4008895295fb2b244c78b6717922ee45dd8b2716ca32cc51d896512c62ddc6888a1307ce23ac4f38cff170a259c5428bbf15fa263c1f38bb919fe2e145b38a5b131e33fc087882518e2183c5a38b2117aa002c1728bc519022fdc3a2839f1989296e5358a5b104a31c421381bf0c1e31741cf8d27149e2fdc2e98011175a28a46048ca514412bf628181f319e229ac57e8a3b13ce231c52e87f518ba2eac0f98503131e0f9c67f8b85149e2c1c2028d30960f2fdc2e98011160e2c5420d8b1d167e299c53d8a7d02ca283c5be8abb083233d463b8aeb15a231fc19f83e1180225e44564bab814e2f6257ecc71084e06fc57e8d211a462d3c68e8bab130e29fc5368a0f159e2afc2ec82ed169a2c545758a55063e3184008800d0c8a31745fb8ac7149e2f6454c8c6509f215646768c0a98cb319449f8c5712722b8466a82910832328463a8b0113c933c60a6810f19e1293e0608d3098bb28ec48a88c7148607dc4138a4f18b92eee5dc8d45164e2d92564cac9144e291a564cbb91a8a2c9c5b24b2d965a32ca5e4cbc9168a279c6208af11666288c5648d1096032b5c539495398c6254c34d8bbb1601268648489a097932b9c2ba834917062e2426b8bc913b225a44a288eb177231044d280c5107e3134616860f14e226545478a0519f626a44d589cd15e62d943438503163a2e8c2ec82ed169a2c545e08ac312f6261c4c18c6116de2d7463d8c83190a106c00886e117ee2c3464e80c103b2195c4918d1915322dec5f58c47167233bc664860f151e1a1c2818995163a17645618ba3130e0bb45ae8c8517821b846238b1500222fdc5638893155e33c45c3867709f2164c5c08a7914fe211c4a98ca915ba05740f289e515ae29cc5cc4cc996d23324484831f14aa13ac66a8cc715c226c44e08c1d115a0a0c5294b0d985a26545e4857506922e0c5c484d713b225a46268a8f11d6281458e8bc10dc20bb46428b5d0bb231845d189871586140c3438cfb17ce2dc45798b650c1e269441f8b0d16d224244718ab7174e268459c8c25188e29b454c4ab7979224d45428d3094a70b445294c478b12309453c8c4714fe29dc55b89bf138629cc63648e38aea0d245c18b8909ae2f9c5b888e3126a2a144d68ba71a612c364ca860f151e2c7458a801117ee2f043708893169a20a417d82ed190a2c345d18983130e17642818687139a29c44a288eb177231042ba834917062e2426b89d916ce2a146798cf1170e33bc33b8bc7132a2a3c58e8b1511262e1c3078cf300222fdc5e086e1169a20a400383ab05da32142ec8c6116260ee448d873b0ad629e4606884712a629fc5eb8adf152e26c45f64bc796f62f1c36d82ad190e2a942338243147e10245e94aa5924629b45718c6b108e254c5528add1731321e69889349733321c5cc4cfb8aea0d245c18cfb13e128166268a8f185a2f242ba834917062e2426b89d912d2183c4758bb9188224d45b389a5107e2ac4111851d140a2da44f88909134227345798b65167216240ac89ed17821b8464a8b670aea0d245c18bc911d62ee44d28c4d185a2ac428e8a051712088c5b484d713b225a454789f1107e24244d08af316ca2ce40ac89ed17821b844d68b7b08ce183c6208243147e354c619874319a6293466b88d51a99335e49a8a851a6132564918a6d1542046c64a88b319a230cc66b83df09060b1c5768cab188a310a4d6c57506922e0c5c484d713b225a4307883f121226844f88af316ca2ce40ac89ed05da162434388ad157e2c5400885d916ce231c4d689a9156a2aac55788eb1772310449a88a1150a2b044648b01175a1a6c5f589231a322e646548a3f1aa62ebc48f8c3307961d0c66b806b1926334c52f89250926269a492c09b0486196c1df8925126234fc2f589fd08122f4a619ca0916e62ec2616c57506922e0c5c484d71792276445189b311d62ee46168b670aea0d245c18b8909ae2f244ec88a3136631344b489451286) (ReplayFast.packedGroup 6 0x2d945ed89ce99c724745d28a51151a317c5318a6a97bf24745ef8ce313622d8a5dfcbbf107e2d625a9c96512c62d4a534c96512c629a24acc95912aa26224a1c943128a3122450c8a119662bd45b04a2390ca25944b18a2293432efc41f89a099f32f040058ccc977f2efc64b4b03970631045bd892310762d2a60fc07915c925fe5dc8b26987325dc4ed8ade986f30dc4bf8c3892932a444a44c6398c62c0c60f4bff895a2ffa4f8c9f119f12b6e4f88ada970b27c45c24ac996aa2b22598c9f11661328e4f88ca296ef27c45bb4a0193e22802523c9f1148d27de4f889f696a727c45a94b8993e22e225b1cb63159129a64f88a68977327c45dc4a6b93e229aa4afc95f18d52e2e5b28d0f966e345a5a3c9f113ee173c5a34a07940e284a646c9f112ca258c6464c17947607dc6684937926e305a5d2cac9177e2e946878b6297cf27c449b891d17ce305c5c54bdb99662bd463886af1365343665a8c7318e228344fa8d0c91af234446b8cee97172e2c26b4a198b86325a4e5c9cb1591329667389b296e7258c5b98ce699df2e845048bb1166f25944b1897c9a4b2e844fa8d2496c327d468b4ba5977e26c45d249f592ca258c4fa4c97959224746878c97174923060398cd0914b23044524995951e26545b04be1966e2f824afc95f19dd2f7e5ef8a1919492e965ef8ba51949338e50c84e89a1f2e942744d49931635225a5cac11695229651e88a499ff266467f4b9f947a2e7a611c8c3184525264c589489a0f341c2e148a79326229a49ec93d1a1d32166428c891536338a481c9031541339e6738af4982f305c5ed8bf892af255c547898b13f611fc57349fb93f617641768bc10dc2256c4f8895712ba2544633495b95c6256c4b64c3192ae29e44ae896c97bf2f7c564cac913e327c46188a191a1130c6618898b143626045b88c2916522b145e18d29138e34d469d4c3193162b9c6188ab1133a2a3c36a8a151a122e4c121899d179e26046978a1b16e235045f28933125e1b5450e898b1862282c5da8b9d1a362fc447288e9161e302c0058bc1167e068c5978c9915d528564e38657142a252c3ff879f13a13266573898b18622ac4453800b178227ec39a88931932173c4a68cf319de2fcc0a6899f151e29c44da8a6d148a2a044bc829f1546339449d8c6e933b267450d8b70933b267461f8a0b196a2db457b8c731a0a2df466f8ce91a5d302e60582e5161d26764ce8a1b13022bfa670c98b150633824cec657154e267250ec98114392df65be8d0515fd2df64da8b7d1a0a28924f8c9f1130228724f8c981126e27c44f38c41036a135c6848b930e2e16046148a1b16e224a46188ab114222d945058921195a34a45e18b97122605545478bf11a36264c5738c1900162f045538b5119e632f44fd893516722b5c55988b9189627ba656c92114362dc44c08cad121a342c6188a1b16e2282c46e8d1b11d2239c4c08c031a5e26546848b930e2e0efc5f28933125e2ac448b8b3515d22ea45768a7517e22d0c54786d5193a28ac608490d938e2bdc5da8bf1173a1b545478995130224dc4f889e7188206d426b8d0917261c5c2c08a1b16e224b44948c31156228445b28a0b1a362b9c4738cf3161e243459c800b178232f44fd8ad715662d5c0af82711492258253ac3ff18622ac453a837716121df460d80311869342e6188a1b16e2282c46e8d1b11d2239c4c08c031a5e32b44908d0917261c5c1df8be5126624bc0ec8ae7166a342c4868ba90bd634cc5ab8ae105962b5c5978a91153e179c4bb8d4f000e2d0c5f98b1117e1237650d8b711739300e50d8b71173a286c5b88981180532b650d8b71130213fc3148a2f1a5e300c5ce4aff96e22bfa587c98b18622ac4544814d161d300e2c68c029653282c46888d716da2ca465688dd16e1300e6018afb15ff2d0c5f84c03931603046018aff182126164868ac703b2261257dcc311562030457d4af795ee282a60ccc19172e2f0c5a38bf09897057c5ab4ccb90962cfa69dcc3f1a7634ba61fcc3f14362dc25e7ca8f132a0ee45e74bc39862282c65a8d1b187a2f0c6394b979862282c65a8d1b187a0dac6944ac59862282c65a8d1b187a184c6944b43941632d45a18c72933b26744a58b09133a30c45588ac5185e2b9c1ec8b971995252e6188ab1129a252c0cb8c2f0ab6312a5cbc14300f62742562c99d18622ac44a6894b0ba62f146058ccb029a3122605c94d1296050c03d8c0b12d930466188ab1185e156c5ce4bb598622ed45054d4f9526353c6084935987e2db40e84b7d96fa24d25d4cba915892fe65d48bf898932ea4624496d975225b2656cb97195927465d489d098a72ea46294c5597523152644cba9191131be5d48c6e98972ea46254c179752305a4f8cba913e12db650588d1174130fe50588d317412ed60fb8ba09a0307dc5d04d07828601ec6834af795ee3402451c92f12662cba57bcc31141601cc5d04b439862282c4b3c7f517412ea65d4896718312ea65d48b43159122ae1028ccc996f1a3c2878be89447281c51148a58c262e7a67fc17316bd2cfe5478cbc931f263c0f98503167d2d0e48e8b429a671d2469949b3927a26ca598caf519462d946594b8f976632cc4b2896315ea22a45c78b3119e2284a67ec8cf1a892b6e56d8bb91a052e165788b33142634445dc890e945f))) (q (q (ReplayFast.packedGroup 6 0x240c47f8a22982f2f9c5b888d7196a30f447d8cef11b22f844508b65123a24dc1a48b831712135c5ed8d0d19fe2ce44608a2f1a22305c52e8ca3190a264c4818a87123a24dc1a48b83154e044c65e8b7b08162fa260bcbe716e2235c65a8c3d11f633bc46c8be111422d9448e893706922e0c5c484d717b6343467f8b39150e23045178d11174a07744fc8acf02262dec4818c1699ff05ec48e8ba50b0224b44948a57117523ee5ed8be716e2343446b8cb5187a247449b834917062e2426b8ba5107e16040ee892d125224544698be111422d9447d8be716e223045178bdb1a1a32145468be716e2235c65a8c3d11a62f844508b65123a24dc1a48b831712135c5d28581125a24a42f189931446240c67f800b178232ec5598b191672295c6a948fb994629743fa8c5f13f223ec5678cd915c230e44818a9117d2338261ccb3905c622ee45d8b229633081458c4a2397ce2dc465a8c3d14463292460cbdb17ce2dc46868d11123a24dc1a48b83174a230448e8937069234446208bdb17ce2dc46868c3901ba248c5c187fd16f62b3456a88d7196a30f446c8be111422a445b288e1153e247449b834917062e9441f8b5915be2f6c64289770bae001c5e08bf319162e425accca316b22b9a460cd251182329a6a9c2e316452e464c988a7197a16345c84c39959a2f6c5f38b711a1a235c6888cb5187a247449b834917062e2426b8ba503ba30e45ed8be716e23434688891d126e0d245c18ba51182329a61cccef11b2035c5f089f9022622845288a5d14ae2dec5b28adf154e328c59c8993190a265e65e8be997822d345f44acd97b62f9c5b88d0d11ae344465a8c3d123a24dc1a48b831712135c5d281dd159e22f469288d300e62f844fc88a114a2297452b8b651206262c6518b39190a2cec58c48bd959e31045f38b71196a30f448e893706922e0c5d28533125224ac46c8be1022605ec5bd8595117a2b346034bdb9a2231045f38b71196a30f448e893706922e0c5d28533048624a4495892717b62b3c02182830ad6046c6038ac916f6248c50b89e905020b9c4328d2511ae2d4e46c83cd17c20bf45cd4be98bae2fa256fc5b30a1e272a54dcb37084e2a9c53c48f5923a2e942c0892d125223d44798c0e97d325dc5f48a9b01e231525edcd11123a24dc1a48b8317b6329a55ec7b7157a27a2549cbc10bae17644818a7115262a7c5368ade97b7240c5388a931a22310448e893706922f6c5a989f516c224f44cb8bdb16a624f44818a931a222f9c5b8891d126e0d245c18c3917b62d4c5b08b6513ea240c5498d1117ce2dc448e893706922e0c5d282431aa619145588bd30fb22dec425890517821b842eb8c0d14fe23144bb8ac9190a2e9c6514905923a24dc1a48b83132a332c4d9899306d6328a61ccd251872240c5498d111882247449b834917062e9412185f91256249c2048a1717a612043db8abd16f6301c4258905169a270c1d58a9d17ae0fdc4e54905932a332c4d98905036e2d2261cca2f1872240c499892f14322a6c54e8ae913962bb424a825f17d2175c5e08948987323144ca89b31872240c4c58cca987312c45bd499792462a7c53689970bb22f042eb8adf92ee2b7c61c8c6f152a27544af826b18c5265e5b2890317ce2dc448e893706922e0c5d285f9132a26cc4618ae70942242c2588b7b1996264c4cb8ca317be30140aa8b5a9693230c33989b6938717645e08b4d0bae0eac4bb8adf18722f5c4e18c6f1396274c5a44b5397b621944818a931a2231045f38b71196a30f448e893706922e9457a8ce71a3632cc5a98c8d16ca0bb40c28995144629a454f8a9b153a248c62a89cb114a125465b8a2e94d3247449b834917062e944bb8c39190a315465181fd06d633425edcd1118822f9c5b8891d126e0d245d28aa717b6339c68d8acb124629a4558876719a129a65368a93181a1b845a78a6897b72a9c4818a9317b62d9464f8d11154e240c5388a931882247449b834919c6248c54f8a6d131632f42ec8bc10dc2175c5508c0d12ee30e44ae896f18de312454a89d312b1327e5178c9f1a22290c4818a93123a24dc1a48b831712135c5d287cb0a3a328c4d98a6318be15a452a8b7b182e2ce264fcc9f118a262c59f4cd199a22b22565c91d174a090c4958927001a19145654c9f95262864499892f14fe2a6c54e8c0d15d2272c15a8aed193e125465bc25f17d1305e60b85d9178223142eb8a9b153a31bc4e5825f196d305e4818ce0918b17645e085d712ee30e40fe8c6e92071efc43b89ca99c724745d282431256249c006840915952f6e48e8ba51a8a345c59b8bdb159233445588b4e97b72cdc3b38b4e9a232bc45998bb9121e34445098bdb14d6273c521891d174a298c62f8a5d165a295450781590f26338c5938b65126e0d244c589a305da2f045ae86e112060a0c08d8ac9118a24745d28c171a8923166a288c503ee2e7c4918bbc92072bc45998bb9121e3444509858912060adc56d4bdb97b632145dc890f139e290c6718af1166634445098b2716ca28cc5238b2716ca2ffc4cc8b5f00162f046894a4796a2291a5edcbb917b62c9c5b288cf1a8926c648a8c5e990b2864499892f0a9a13b45c648ff8b2633fc44982e511fe2fa44bb80f10d1e09ac6424bdb97722c9c5b28af11666243c6888a13176633c45dc890f164e) (ReplayFast.packedGroup 6 0x272a547cb7b08762b945478ae1139e2c6c32b85f717d62b9c6538cd30b4233842ec89f710ca290c4598c5e93bf30544ef8ae1159e3404517890f1772310457a8cb316ca286452588a314be247449b834917062a3c4e78b1b0cae17dc41d8beb16f62b9c65383db19a6248c2d08a6d19c217645e089f70f26303251acc73146a317c521886511ae27dc5f084ab12ce27e41ba8cd916f62b8441d8b1a92232f7c070891113be336456b881912ce2e845bd8c7311ca2f6a4b3cbe716e2259a51acbe716e228d45d04ce1923a24dc1a48b831712135c5d28581125a24a465d8ce11566258459c4cd395ea32cc5b2891d126e0d245c18b8909ae2dcc50c8a4b1146297c5f38b71196a30f45d2883f0bf2334c611874313422e845d88b3912ca1d9c4688d231425273e13d84ab169a253c4fb4bdb9a1a286452588a314be298c4c5891d174a317c5218ccb10ca27dc2ec4d019432292c4518a5f17ce2dc448e8ba5107e0f7c680890915cd34066808cd89a1b34344848ae69a1b34345ed89cf13ea286452588a314be262c48e893706922e0c5f38b71174a0bbc41f8929124e2c545ed89f5126624bc50c8be716e222a45d38a2f19862f6c4b78d0d13ea2f9c5b88c051446195c4c58b1b04f62d344ca48a99432292c4518a5f123a2e9441f8cd91a1a2f6c4c589cf11522f84573896f1432292c45183df145e2b8448e893706922e0c5d285f918622d3413d8b1b158e195c4d98ca7118612845ad4c31923a24dc1a48b83199626545bd84b113652c565ef80e113be33645728ad710322ac45d38c05159e2dec5178a230daa265406082ed17822c543708011186230ba58dcb1b186e27144664d0d97b62f9c5b88d0d19ce286452588a314be2f9c5b8891d174a20fc070891119b223bc6a14ce797be2f9c5b88d0d16c2273c4548be119ce2d944b78a1917ce2dc46868c411496228c52f891d126e0d245c18b8909ae2e9441f81dd15ce2efc4848d25146a1fd44f989f919b226845178acf06ea09745708b390cae2dec4918d490b1a2d2c4664ce78bc626ca6a1c7f51a4923361d689ca97b7298c50c8a4b1146297c48e8ba5148622cc62f496f84360b3c4e54c0d8dc23034550896f128528ee48a8a3b18bd23be4778cd89497292c4598bda94972f6c52588cd17c2350c48e893706922e0c5c484d711422d9445c8b3893ef2f9c5b889f719cd22e648e8ba50b0224b449488b911752f865f38b71196a30f448e893706922e0c5f089f1127923be4778cd49a87350c52088bd150e2f6c5258be716e224745d2883f12062cac2ec8bc115262fa459188d315c232145648cef1a06095c66c891118de2f7a595c90319c131be30c867918dd284e5958a129a872f6c459886494832a1c5ed8a4117ce2dc46a18a9f1256343451a8d2515ce2efc4bb8d030bae001c53889031326267c6428bc117e6323c666878b137125de4958bdb17ce2dc46868a351a4a350c54f88bd150e2efc6818903190a25da495c8b317b5350e48e89370692350a45ecbdb123a24dc1a488bd11a6350c48e82831592010c45e8acf17b623345f38b71196a30f449b8349174a14cc494892b146e301c4918a3f16a6349251bcbdb18822ee448788b3139d350e6a18a37147221944918c411709350e5f38b71123a24dc1a48d0d165a28fc6a148d3919a2f9c5b88cb5187a247449b834911a628ec51e8be112462284620897f16c9350e6a18bb8917b2f6c45e88b310c922f608d8bdb119a2f9c5b888b5146e28d467788bd17092f6e5ed8d0f10ca290c68b8a8d18e20adc48e89c9197e2f045918ac905da2d742ec8d0f1a2e2f6c4328a43151a31c4195815912062a446888c41126e0d245d282431256249c61389eb0efe0d5c4ed826b0d1e29dc6378c07139627544e98c6314e62af449149c9997e0bb45ae85d91a1e345c5ed886514862a34638832b02b2240c5488d111882247449b8349174a090c49589271392345c5ed8d0f10ca290c54682b718e127265f48acf184e076c34780f1139631bc4e4893915a229ca65fcd0f17b621945218a8d18e205644818a91154e32fa638c91d126e0d245c18b8909ae2f9c5b88ba518e2247449b834917062e245d28a5d19462da45b28a0f1466295c4d84c71965a31c468f8b69196624545b28c5f14aa2ce2546ca911a2e343c6428993151a2f040058ccd12e62d7a568cad100be285a591c25f03fa314a50bca171245345e687886514862f6c48e893706922e0c5f38b711a2a345c4a18a5d16ca2f046518a8d951a240c4c9894e9a1f343c5ed88b516462304521891d126e0d245c189e914ba2e2c4818aa7132d2e2e6518b3117152c8e4608a4314ba247449b834917062e2426b8be716e22e942c0892d12522d946518b39151a321452b8c5f122a33bc2318c0f16462a9c55c8ab31982264c67c4d0f99662bd468748b597ce2dc465a8c73166e3452455c98d1155297648e8ba514c6297462f4d03923a24dc1a48b8317122da46814997950e32144c9899693d323046888c41123a24dc1a48b83174a090c4958927159e27a405388c093d32dec25b8923116a27a2460cbe716e2235c5ed8d11188232d461e891d126e0d245c18b8909ae2e942998929125634344608a2f11f633bc46c8be102f622845b28cff1672305c39888f108f6328c47f8acf0dbe2e6c60348ff950e)) (q (ReplayFast.packedGroup 6 0x2f0458c899519762ce46398ab314b2354a666cb1900162ce46668a59110e2ae44b04af196e6247449b834917062bc445a8b73192e297c69b8bdf1a0e266c45c8b8700162f044b78994916b22d40538b7b145e34dc5ef8b7315e2247449b83491706286452588a314c2029c5bd83b9192e297c683899b174a0bbc494892700f230545538ad7151232f45928b1a945f28bc6528a5f1a6e2f7c4cd8a8912de16346448cbc9a6f34dc5178b8f194b2ff452f8be716e205cc3568ca4971f28645fe8a5f171e2d945938bb913262a2469b8a2f1496228c48e893706922e0c64489330016343469b8a2f1266002c5e28c8917fa297c5c78b65164e2ee46208993123a24dc1a48b83174a1c5c4d18b4716e61b544ca895715ae2b9c6538c2f12422612686cc7314c234345bd89cb140232f42c68b729267297c4c98a89143224cc49788a717c610dc5c64c8985da2f040058a5f13262a244538be3086e32225b9cb7317fa2f9c5b8896519492dce48e893706922e0c5c484d717fa26cc5b98be716e232d461e8a069a6f28645258d37183e33f4639cbfd17ce2dc465a8c73136622d452f8cf11a2933f652f8bfd19fa2bd436a8a5f1496286469b8c1f1592228c48e893706922e0c5c484d7174a0bbc4948927164e2ee45458ae514b233cc59c4cfd96ca2e3e67e8b8e95eb292c50c8d37183e2b245fe8a5f1146247449b834917062e2426b8ba505de24a449389b315ea243c6598bb916ca2a2c5728b3d14b2206459c8b7b109633ca545ca5f132631045458a191496228c48e893706922e0c2a5873716f6332c4914ac997fa297c5f38b71196a22e463989b3021e345260fca191496228c48e8ba505de24a44938a61183d22e65fe8a5f17ce2dc4256822319492ff648e8bfd14be22e43e58ac9126e0d245c18be716e2283446b890117c222845b28b2717722e942fc8ab1116e242c65388c3136d242e4858ae6917328645f38b71141a235c4808be111422d9448e893706922e0c5c484d71496228c45c8a5916262ce245cca5f141a2f9c48e893706922e0c5c484d716e2235c4808be111422d9455388b919e62ce2589ca5f17ce2dc450688d712022f844508b65164e2ee45fe891d126e0d245c18cf3109612c45bd4ccb9396212c5898cca9203297c5fe8a8b1432292c451891d126e0d245c18b8909ae240452c8aa716a235145b28b3919e6297c5fe8a8b141a28645f3891d126e0d245c18b8909ae292c451890115e215a45bd89cb1326332c5e0800b14b22d446a28b65167222ac5ef891316e233bc45f8ba50e2e1f9c2fc8ab10f962b2439c85a916b628b447b8b0516fe24840a98a1e95e32bc45998b7712f922ae52f8c971a0e22aa480c901158e325c52f8aad17be341c4cd8a0d170a247449b8349170615a45bd89cb11e62ab45ef896f14be266c5fe8a8b169a2a9c65e48f384f62c6a480ca0d17ce2dc451d8cef120223cc47688bf148624745d285f916b623f44598c5e955b28345f38b71147633bc48088f311da2ab45c288bf17fa297c48e893706922e0c5d285f90ad2244c5bd8b5b154e16a4517899313961f2c3598b3f179a29e2480ca0d17ce2dc451d8cef170a351445f8a4317fa297c48e893706922e0c5d28aa70ad222cc5bd8c5f1326272c48088fd167e17641768bc1169a27dc5b7800b04f624445ef8c0f0b5226345174c0f8016297c4c98bfd151624745d28717181e2b844f18ad915522ac43398be3145e10dc6294aa994be264c5b2891d126e0d245c18b8909ae2e942fc8b5b145a2aa447a8b391676084c3fd4c0f96ca297c5fe8a8b123a24dc1a48b831712135c5d28581125a24a46668ab9181e2cea488ca5f192e341c4888b1a9477290c48e8a3b17492ff650688b517ce2dc450688d70bc61abc5f04a0d97ce2dc465a891d174a219452188b30d5e2834432856914be286452588a3123a24dc1a48b831712135c5f38b71174a0bbc494892715162d4468d8d4516ca2c9c4c98bb916f62804370800b12862ff425684f715362d7c59c8acf15c229645724a0d941a24545a88a5118bd263652f87cb151626346108b5f086e315252fc91d126e0d245c18a5f19462cc45b28b611166247449b83491706286452f8b3119462d945b08a6b18822e245b4898b1496228c5d28a0914a2298452c8b2d141e340c4678bb3166e109c3c98159195e2f043708d011596248c5368aa115c607145588cd09a03247449b83491706297c6538a6a9a07297c68149cb82ca00844e54a09923a24dc1a48b8314be328c5b28cb316622d845218ba518be24545044911923a2e942fc8ac7077220ec4d98ac915ce19cc5164d0d9432292c451891d174a0bbc494892706ea206460a4a5f9432292c4518be716e232d448e893706922e0c5d282ef107e24a44938a5f1a1a243c5dc89111a0224245734d0192de262c6868d01145e243c5dc8a191496228c52f8a6317ce2dc465a891d126e0d245c18ba5107e077451a8d0d123a286452588a314be262c5d282ef1252249c4ef898b1a1a3404517890f1772310457a8cb316ca286452588a314be298c48e893706922e0c5d282ef1252249c547898b1a1a3404517890f1772286452588a314be247449b8349174a20fc56086b310762f6c66c8be716e223945d04cd999b22b8458d84ab0eca27dc5e58865026e2c5c51f82751606) (q (ReplayFast.packedGroup 2 0x26cc68d8a3b14a22984564894f15f2229a46bcbe716e2235c5b98af117c228644508b65192e297c69b8bdf1a0e266c52588a3123a24dc1a48b831712135c5d28581125a24a4544896f15ce333469b8bdf12de297c54488a116ca325c683899b1432292c451891d126e0d245c18b8909ae2e942c0892d1252) (ReplayFast.packedGroup 1 0x34dc5ef896f11ae219464b8a5f1a6e2f7c683899b17fa286452588a317ce2dc44d988d71286235c6788a5e9287250c5e0898e9367))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000040082041000000000080440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000040082041000000000080440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b57 : plus l z d 57 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,115,156,162,169,175,186,204,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b57,b78,b81,b84,b87,b93,b102,b117,b121]) rfl
