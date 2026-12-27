import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 452637237995)) (leaf 4424161)) (.fork (.fork (leaf 4489613) (leaf 138005287166179)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 88520954912905)) (leaf 4522491)) (.fork (leaf 25840603750407) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 648721082183211673325238550535)) (leaf 132505178546321)) (.fork (.fork (leaf 58203051) (leaf 585)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 4538831)) (leaf 4571537)) (.fork (leaf 30238247673863) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 43433863553039)) (leaf 99517413531813)) (.fork (.fork (leaf 54663675) (leaf 66528305913909)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4243741)) (leaf 136905372803301)) (.fork (leaf 110511187435657) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 55531042054213)) (leaf 58006419)) (.fork (leaf 95115071037453) (leaf 4555265))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 48934106112023)) (leaf 31339772813337)) (.fork (leaf 101716973658265) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 460154348287)) (leaf 434515632827)) (.fork (.fork (leaf 4424177) (leaf 54843921)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 69827243663455)) (leaf 4358509)) (.fork (leaf 29138736029701) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 132506789388489)) (leaf 52822711)) (.fork (leaf 575) (leaf 460288582399))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 827006209981051255601953849414)) (leaf 56138415)) (.fork (leaf 4325725) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54712833)) (leaf 66528440279095)) (.fork (.fork (leaf 4358513) (leaf 123709085573321)) (leaf 4538755))) (.fork (.fork (.fork (leaf 58384681) (leaf 454113813233)) (leaf 42336097181701)) (.fork (leaf 58399683) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 65427989127267)) (leaf 123705863954577)) (.fork (leaf 68727060930605) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 49796268086) (leaf 812149115899509319876720754696)) (leaf 69826438291503)) (.fork (leaf 68727329169461) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 131404458745903)) (leaf 4210967)) (.fork (.fork (leaf 55614063) (leaf 140203907735783)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 140204444672215)) (leaf 629)) (.fork (leaf 53332555767837) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 931005867666333557035696324664)) (leaf 57731273482279)) (.fork (.fork (leaf 53795217) (leaf 95115071037483)) (leaf 4227441))) (.fork (.fork (.fork (leaf 56367819) (leaf 48933166964805)) (leaf 4456943)) (.fork (leaf 4424105) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 51407077454) (leaf 1129071441495734758279226654792)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4243787) (leaf 4325753)) (leaf 103915996995637)) (.fork (leaf 18143888236565) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 26)) (leaf 53332690018385)) (.fork (leaf 53008689) (leaf 4358465))) (.fork (.fork (.fork (leaf 58384741) (leaf 35736342732825)) (leaf 470758843163)) (.fork (leaf 1059748007188411278803332268172) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4571565)) (leaf 35737416605737)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70927023824991)) (leaf 56351433))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 438945358537)) (leaf 931005867666333555936184696888)) (.fork (leaf 1158785629363652716749034520660) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 762606125262424593148619816980)) (leaf 57730333810761)) (.fork (leaf 48051224604) (leaf 55777923))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 46734412161093)) (leaf 34637770743823)) (.fork (leaf 105015105871919) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4391293)) (leaf 4587977)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 657)) (leaf 55024167))) (.fork (.fork (.fork (leaf 55450203) (leaf 62126769446957)) (leaf 841863303177095435342177665044)) (.fork (leaf 112711552868493) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 911196409186092210183895384112)) (leaf 4260161)) (.fork (leaf 136905775308983) (leaf 4243789))) (.fork (.fork (.fork (leaf 4456959) (leaf 4555261)) (leaf 4522465)) (.fork (leaf 69826572574767) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 432904823479)) (leaf 72019286728707)) (.fork (.fork (leaf 4440533) (leaf 99509896421429)) (leaf 4522389))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4538765)) (leaf 51944013910)) (.fork (leaf 439213826761) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 138004750229731)) (leaf 98)) (.fork (.fork (leaf 457201197817) (leaf 4489665)) (leaf 5021748))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 140204578889967)) (leaf 4358453)) (.fork (leaf 123709085196433) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 1138976170883411369896697168012)) (leaf 4325759)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 141303419248833)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 46574649350)) (leaf 111610833232003)) (.fork (leaf 1228113899115946189564484649072) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 51133264076869)) (leaf 69827243532351)) (.fork (leaf 61029808365639) (leaf 4473289))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 117110136348821)) (leaf 1138976170883411369896696709196)) (.fork (leaf 56628003266567) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1143923699357457876775989264462)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 67626206978075) (leaf 58384705)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 4424189) (leaf 1084509830141125496230477217846)) (leaf 140200686117039)) (.fork (leaf 123709085556881) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 441898509007)) (leaf 4309253)) (.fork (leaf 140203907735727) (leaf 4522493))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4563499)) (leaf 4505997)) (.fork (leaf 4342047) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4456871)) (leaf 57645927)) (.fork (.fork (leaf 123709622509781) (leaf 85218258296859)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4276583) (leaf 53221707)) (leaf 4456953)) (.fork (leaf 132506789388457) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 40266702889)) (leaf 136904835801289)) (.fork (leaf 123710025113761) (leaf 4325687))) (.fork (.fork (.fork (leaf 4342109) (leaf 69823216607263)) (leaf 14844816416771)) (.fork (leaf 4243763) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 136905775325399)) (leaf 69825364418591)) (.fork (.fork (leaf 140202833862871) (leaf 47380054034)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4489645)) (leaf 4456879)) (.fork (leaf 4432411) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 48934106603545)) (leaf 55253571)) (.fork (.fork (leaf 136905641205941) (leaf 4473257)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4587983) (leaf 4571575)) (leaf 1163737994057491022557568221270)) (.fork (leaf 140204713140347) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 56695539)) (leaf 4505993)) (.fork (.fork (leaf 4571573) (leaf 56515293)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 54696447) (leaf 121510330671253)) (leaf 4571547)) (.fork (leaf 105015642808479) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 119311441764563)) (leaf 114912455172233)) (.fork (leaf 66526426865689) (leaf 58384695))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 141304358904033)) (leaf 4358451)) (.fork (leaf 635) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 693292364427837482149534138376)) (leaf 124801482793059)) (.fork (.fork (leaf 4374801) (leaf 633)) (leaf 54335955))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 97318390276241)) (leaf 140204578889919)) (.fork (leaf 52212482138) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 140203773255855)) (leaf 45501833335)) (.fork (leaf 1049843277800734667185862017064) (leaf 53746059))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 72018481422339)) (leaf 118209782210711)) (.fork (leaf 4506055) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 42280214599)) (leaf 46732801122309)) (.fork (.fork (leaf 444985893593) (leaf 30239724199943)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 673482905652448238364382052364)) (leaf 47832446984199)) (.fork (leaf 101716972740661) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522495)) (leaf 4391289)) (.fork (leaf 96214716899371) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 66524279119897)) (leaf 831958574674898568059919368264)) (.fork (leaf 56531679) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 30239992635415)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 44535523156041) (leaf 57629541)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 601) (leaf 45099130993)) (leaf 4358525)) (.fork (leaf 31339638497305) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 136904298930391)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276505) (leaf 56924943)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 127005338443943)) (leaf 103915996749877)) (.fork (leaf 48856629288) (leaf 69825364353055))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 42951385169)) (leaf 4301323)) (.fork (.fork (leaf 4276601) (leaf 4309255)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 14844950634499)) (leaf 101717107974313)) (.fork (leaf 121509793800269) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 451026428647)) (leaf 4440573)) (.fork (leaf 70926889607261) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 65427854876743)) (leaf 970605442699177659059233914888)) (.fork (leaf 35738356211759) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 34638307647519)) (leaf 114912724033613)) (.fork (.fork (leaf 57465681) (leaf 137997098901595)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4522401) (leaf 53286355050)) (leaf 461765157637)) (.fork (leaf 129207986053219) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 101717107974297)) (leaf 911196408632676376074215096368)) (.fork (leaf 34636696870935) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 123708011454617)) (leaf 671)) (.fork (leaf 4276533) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 132506252353741)) (leaf 138005018599603)) (.fork (.fork (leaf 141304224751841) (leaf 7129)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 625)) (leaf 95111044505643)) (.fork (leaf 85214097530891) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 85222151577731)) (leaf 955748349207967563039883952259)) (.fork (leaf 45636067449) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4538769) (leaf 4366867)) (leaf 87421577486363)) (.fork (leaf 57449295) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 141304358969585)) (leaf 24740152582149)) (.fork (.fork (leaf 42682916941) (leaf 464584073995)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 460020114175) (leaf 57990033)) (leaf 436126442177)) (.fork (leaf 99509359501333) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4456951)) (leaf 134705812644067)) (.fork (.fork (leaf 4587981) (leaf 841863304062557166928214392852)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 457335431929)) (leaf 4489727)) (.fork (leaf 130) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4342045)) (leaf 4456887)) (.fork (.fork (leaf 453979579121) (leaf 132507057823917)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4227393) (leaf 4440571)) (leaf 99513654485013)) (.fork (leaf 4260169) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 139105067032699)) (leaf 35737953542169)) (.fork (leaf 57105189) (leaf 4374825))) (.fork (.fork (.fork (leaf 4571561) (leaf 88521357615247)) (leaf 67626341195803)) (.fork (leaf 66527500755017) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 96210421899279)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 120407060602907) (leaf 62129454243913)) (leaf 5218911))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4489713)) (leaf 105015105904687)) (.fork (leaf 4424133) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4506059)) (leaf 119307280490633)) (.fork (leaf 4243795) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 55040553)) (leaf 118211393167559)) (.fork (leaf 4432411) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 56629748359175)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 70927023349823) (leaf 980510172086854270676569718796)) (leaf 172))) (.fork (.fork (.fork (leaf 866625126424957557949212508190) (leaf 16084304263614980227)) (leaf 95115071070253)) (.fork (leaf 861672762837928402911926845516) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4243717)) (leaf 4276521)) (.fork (leaf 4235779) (leaf 4276487))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 43433863536647)) (leaf 732911280207620468745741565960)) (.fork (leaf 132507057627309) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 467671458581)) (leaf 138004481663099)) (.fork (.fork (leaf 4587973) (leaf 18144022454287)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1143928535577249675704961974350)) (leaf 454248047345)) (.fork (leaf 4588017) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 673482904471784551806394269704)) (leaf 70926889607285)) (.fork (.fork (leaf 647) (leaf 4407779)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4309357) (leaf 4342041)) (leaf 18144022437905)) (.fork (leaf 935920755438411884356153589818) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 123708011454623)) (leaf 62129453998121)) (.fork (.fork (leaf 4276503) (leaf 119311441666201)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4292893) (leaf 4227369)) (leaf 56628003282983)) (.fork (leaf 141303956250817) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1049828770395719859609753681960)) (leaf 43432789811215)) (.fork (leaf 1079557465668652625655670014100) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4424185) (leaf 5021876)) (leaf 4456945)) (.fork (leaf 141302345244833) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 62127843434569)) (leaf 66526426767385)) (.fork (.fork (leaf 107211712913411) (leaf 34637770743847)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4538837) (leaf 140202833862863)) (leaf 445254361817)) (.fork (leaf 58384693) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 57809787)) (leaf 66526426865737)) (.fork (leaf 464852542219) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4522395)) (leaf 473980461859)) (.fork (leaf 1223161534459014884902752075886) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4555259)) (leaf 99509627953173)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 458677773053)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 21442020302851)) (leaf 58384743)) (.fork (leaf 136901614297269) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 52642485)) (leaf 45631544647683)) (.fork (leaf 1143928535577249675705230868558) (leaf 53401953))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 58039191)) (leaf 46440415236)) (.fork (leaf 80823433846787) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 62129722662957)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 125909316690019)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 54139323) (leaf 61027123585067)) (leaf 141304224555201)) (.fork (leaf 120406926319643) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 85214097530899)) (leaf 40669405231)) (.fork (leaf 57662313) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 476933612333) (leaf 85221748859011)) (leaf 85218258313243)) (.fork (leaf 4555201) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4292929)) (leaf 29140078370853)) (.fork (.fork (leaf 53205321) (leaf 54499815)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 43435608825863)) (leaf 30238650343447)) (.fork (leaf 931005867408065628105368862776) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 688339999733990172990103502854)) (leaf 1138976170883411369896697167948)) (.fork (leaf 35737416622125) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 86322064891931)) (leaf 4227357)) (.fork (leaf 123710025162959) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53689057392)) (leaf 54303183)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 110512261243017)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 119311307448473)) (leaf 85214231765019)) (.fork (leaf 95117218521101) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 47830836387863)) (leaf 443509318355)) (.fork (leaf 44) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4538779) (leaf 97318389293101)) (leaf 25839664226311)) (.fork (leaf 136905372803273) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 92919001391241)) (leaf 114909770817677)) (.fork (.fork (leaf 44535388905489) (leaf 103916265447477)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 123709622460577)) (leaf 61029942616163)) (.fork (leaf 88521223397517) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 57730333745221)) (leaf 58384685)) (.fork (leaf 53823291506) (leaf 4276553))) (.fork (.fork (.fork (leaf 44964896879) (leaf 53762445)) (leaf 72018749874179)) (.fork (leaf 80814775779332) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 134702322327605)) (leaf 54532587)) (.fork (.fork (leaf 56628540137479) (leaf 123705863938201)) (leaf 4211047))) (.fork (.fork (.fork (leaf 452503003883) (leaf 56154801)) (leaf 1158785629363639204299945443412)) (.fork (leaf 641) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 141303956250849)) (leaf 48934106603603)) (.fork (.fork (leaf 4391295) (leaf 138003542139035)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4407727) (leaf 1242968575382764907675556167798)) (leaf 452368769771)) (.fork (leaf 4424129) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 1084492905179650891422031331382)) (leaf 58186665)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1228113899115955198962762645616)) (leaf 4325657))) (.fork (.fork (.fork (leaf 470893077275) (leaf 87421577420827)) (leaf 55958169)) (.fork (leaf 437334549187) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 133605898084451)) (leaf 4555181)) (.fork (leaf 4522451) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 48453926946) (leaf 125908377215173)) (leaf 123710025162911)) (.fork (leaf 665) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 679)) (leaf 35736342732817)) (.fork (.fork (leaf 88521357598865) (leaf 132506252353737)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 66528037642341)) (leaf 138004616012003)) (.fork (leaf 4325697) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 55974555)) (leaf 35736342749201)) (.fork (leaf 4530727) (leaf 681))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 139104664461493)) (leaf 136901614280857)) (.fork (leaf 593) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4309289)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 931005867666333557036501762104)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4489723) (leaf 42334217674757)) (leaf 55056939)) (.fork (leaf 70927023611969) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 50064736314)) (leaf 136904298930377)) (.fork (leaf 56187573) (leaf 4440517))) (.fork (.fork (.fork (leaf 4506083) (leaf 106115557138605)) (leaf 139104127393965)) (.fork (leaf 1228113899115955198964373258352) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 48933972287513)) (leaf 4309317)) (.fork (.fork (leaf 17043571204103) (leaf 120406926254107)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4489633)) (leaf 4210999)) (.fork (leaf 4522497) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 53331750363153)) (leaf 44535388905541)) (.fork (.fork (leaf 55528894341157) (leaf 140204577906811)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 136904835915945)) (leaf 96218475782191)) (.fork (leaf 58384761) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 4473317) (leaf 62129856897071)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 72019286745091)) (leaf 861672762837928402911926845468)) (.fork (leaf 69826572574823) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 841863304062557166928214507588)) (leaf 639)) (.fork (leaf 911196409186092210184164016208) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 122) (leaf 4260209)) (leaf 106114751766697)) (.fork (leaf 4424149) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4465183)) (leaf 68726792233005)) (.fork (.fork (leaf 130307497500845) (leaf 4473285)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1138976170440675999679115264076)) (leaf 58383297)) (.fork (leaf 70927023825015) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 708149458509379421723259224078)) (leaf 1208304440598833875861399470184)) (.fork (leaf 137997233119323) (leaf 43085619283))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 133606435217507)) (leaf 4473301)) (.fork (leaf 48934106505241) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4358503)) (leaf 132507192058031)) (.fork (.fork (leaf 106115691372719) (leaf 33538661785629)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4292973)) (leaf 139105067163771)) (.fork (leaf 53959077) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 57072417)) (leaf 4588001)) (.fork (leaf 58022805) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 693292363247137775041065943048)) (leaf 54680061)) (.fork (leaf 4391241) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 911196409186092210184164016176)) (leaf 52232775721031)) (.fork (.fork (leaf 69827243728991) (leaf 4465183)) (leaf 55433817))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 443375084243)) (leaf 47833655336967)) (.fork (leaf 69827109511271) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4522393)) (leaf 140204578857083)) (.fork (.fork (leaf 4522423) (leaf 55531042086981)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4325659) (leaf 96211495673871)) (leaf 123709890928845)) (.fork (leaf 55073325) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4555249)) (leaf 4227353)) (.fork (.fork (leaf 4243837) (leaf 99517815234611)) (leaf 4522391))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4538849)) (leaf 53942691)) (.fork (leaf 4210951) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4473337)) (leaf 693292364427837485998026178568)) (.fork (leaf 50601672770) (leaf 56711925))) (.fork (.fork (.fork (leaf 4342099) (leaf 4440501)) (leaf 52232238784583)) (.fork (leaf 4391247) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 70926621139033)) (leaf 122606352326811)) (.fork (.fork (leaf 123709622493337) (leaf 141304224768237)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 66524279136309)) (leaf 985462536780692576485103419406)) (.fork (leaf 4309329) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1238016210762704572061983604852)) (leaf 105015105675311)) (.fork (leaf 4440475) (leaf 4235779))) (.fork (.fork (.fork (leaf 43756789853) (leaf 34636696870927)) (leaf 140204444672231)) (.fork (leaf 70926084153425) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72019286777859)) (leaf 68725718556749)) (.fork (.fork (leaf 4210971) (leaf 136904835899561)) (leaf 4276501))) (.fork (.fork (.fork (leaf 51809779796) (leaf 822053844696854088489839919116)) (leaf 1049843277800734667185996464168)) (.fork (leaf 458543538941) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 139103322218709)) (leaf 120407194820635)) (.fork (leaf 443643552467) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 40132468775) (leaf 443777786579)) (leaf 125909315919971)) (.fork (leaf 123709622493385) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 85218258280459)) (leaf 615)) (.fork (.fork (leaf 53565813) (leaf 4374849)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4571533) (leaf 1257824460501553204927940493436)) (leaf 851768033450251791294591041608)) (.fork (leaf 4456905) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 70927023743041)) (leaf 134702322458677)) (.fork (leaf 106113677861009) (leaf 4456919))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 649)) (leaf 70926889394241)) (.fork (leaf 4243835) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 29139004497941)) (leaf 53778831)) (.fork (.fork (leaf 623) (leaf 4260113)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4260137) (leaf 114912724066501)) (leaf 56892171)) (.fork (leaf 132505178595533) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4358523)) (leaf 439079592649)) (.fork (leaf 141304358969569) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 62125695688749)) (leaf 136903762026697)) (.fork (leaf 35737953558581) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 66527500738633)) (leaf 5014110)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4358455)) (leaf 4506063))) (.fork (.fork (.fork (leaf 53598585) (leaf 67626072694811)) (leaf 96214716899343)) (.fork (leaf 118208171548823) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 88521223397525)) (leaf 123710025179297)) (.fork (leaf 58384725) (leaf 4424141))) (.fork (.fork (.fork (leaf 4440523) (leaf 138005018534011)) (leaf 455590388467)) (.fork (leaf 48933703852101) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4440541)) (leaf 129208120270947)) (.fork (.fork (leaf 4489679) (leaf 473711993635)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 435992208065) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1163730740281207899548793618518)) (leaf 4260177)) (.fork (leaf 693292364427837485998026178580) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 4456841)) (leaf 58384669)) (.fork (leaf 4309265) (leaf 48933972287557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 123709890863261)) (leaf 4227449)) (.fork (.fork (leaf 4424109) (leaf 53332555702301)) (leaf 4506085))) (.fork (.fork (.fork (leaf 52828443) (leaf 35738356146207)) (leaf 121510330736837)) (.fork (leaf 128106594902153) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4374811)) (leaf 58384717)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 47832447000599)) (leaf 4424117))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 58219437)) (leaf 599)) (.fork (leaf 46734143692805) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 66524816023605)) (leaf 141304358985975)) (.fork (.fork (leaf 58384665) (leaf 4276569)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 127008827564131)) (leaf 653)) (.fork (leaf 68727597867061) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 95110776053797)) (leaf 4587989)) (.fork (leaf 117111747322053) (leaf 4440451))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4243781)) (leaf 53582199)) (.fork (leaf 4440461) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 54155709)) (leaf 4309361)) (.fork (.fork (leaf 132503030849709) (leaf 836910939368709853920291733522)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4506029) (leaf 55630449)) (leaf 673482905652376172523805573128)) (.fork (leaf 4358441) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 43891023967)) (leaf 57088803)) (.fork (leaf 1134023806189555049689116655690) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4374809) (leaf 577)) (leaf 123710025212065)) (.fork (leaf 138003407855771) (leaf 123709890896033))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 137997233135739)) (leaf 123705863938193)) (.fork (.fork (leaf 62125695672361) (leaf 1262776220732490710621275799678)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4325757) (leaf 767577834835439091427274276902)) (leaf 4391251)) (.fork (leaf 16079734143533146123) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 134702859460661)) (leaf 4325661)) (.fork (leaf 69823216672815) (leaf 42414448713))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 46173003905)) (leaf 463241732871)) (.fork (leaf 106114751783085) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 26941189365801)) (leaf 4522421)) (.fork (.fork (leaf 31339772813353) (leaf 29139004465157)) (leaf 4391281))) (.fork (.fork (.fork (leaf 673) (leaf 76424849481731)) (leaf 822024830477183337389646970892)) (.fork (leaf 136904298930329) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 478275953455)) (leaf 98416693764227)) (.fork (.fork (leaf 69826975162455) (leaf 4555257)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 54352341) (leaf 44535522664463)) (leaf 4210991)) (.fork (leaf 4555177) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4424137)) (leaf 645)) (.fork (.fork (leaf 42334217707533) (leaf 87421711769627)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4563499) (leaf 4358445)) (leaf 4596271)) (.fork (leaf 138004481728715) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 95110776004621)) (leaf 140202833862815)) (.fork (leaf 4374789) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53332287234073)) (leaf 1267728283084220674327277207680)) (.fork (leaf 52883652708) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 945862961526514563876414799934)) (leaf 139100905971885)) (.fork (.fork (leaf 56548065) (leaf 135805726941411)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 42817151055) (leaf 123705863954585)) (leaf 66526426882133)) (.fork (leaf 4391271) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 51132727140421)) (leaf 56171187)) (.fork (leaf 1247920940039705221736103870584) (leaf 4424073))) (.fork (.fork (.fork (leaf 4571523) (leaf 1247920940039705221737177874552)) (leaf 57731273269289)) (.fork (leaf 85214231748619) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4211039)) (leaf 464718308107)) (.fork (.fork (leaf 141302345474209) (leaf 53975463)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 42145980485) (leaf 461630923525)) (leaf 1153833264669796396540917596242)) (.fork (leaf 583) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 131403384938543)) (leaf 114912724066449)) (.fork (leaf 4489725) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 643)) (leaf 4301323)) (.fork (leaf 86322065793051) (leaf 65428391780451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4342021)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 66527500754985) (leaf 4506057)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4309295) (leaf 62127843434573)) (leaf 866625127531766708720460546126)) (.fork (leaf 132503030833297) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 123709085573325)) (leaf 124808194449539)) (.fork (.fork (leaf 4571529) (leaf 4456849)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 15971647750865510403)) (leaf 911196409186092209084383756336)) (.fork (leaf 4497955) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 132504104607917)) (leaf 54494462076)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 51129505521691)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 123709085556937)) (leaf 134705544077493)) (.fork (leaf 123709622509721) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 58384753)) (leaf 1084509830362490931464203714614)) (.fork (leaf 139103322218653) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53025075)) (leaf 106113677910169)) (.fork (leaf 473846227747) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 136905775440055)) (leaf 141304358772929)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1158785629363652716749034913876)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 970595771292620742025836265480)) (leaf 114912858317001)) (.fork (leaf 4588027) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 39058595863)) (leaf 123710025179351)) (.fork (leaf 99515801968661) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 53926305) (leaf 56875785)) (leaf 4440493)) (.fork (leaf 121506572230797) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 1158785629216065251710269030484)) (leaf 52229017165851)) (.fork (.fork (leaf 461496689413) (leaf 106115288703129)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4588005) (leaf 141304224686305)) (leaf 250)) (.fork (leaf 655) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 35736342749209)) (leaf 46843117578)) (.fork (leaf 44535523123217) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4268551)) (leaf 792339655980340863884071403552)) (.fork (leaf 1129071441495703231432567619656) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 1208304440340565946931072008296)) (leaf 139103053652125)) (.fork (.fork (leaf 52232238784587) (leaf 88520417976457)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4522453)) (leaf 123709622509769)) (.fork (leaf 464449839883) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 16084238292916330507)) (leaf 139103322218701)) (.fork (leaf 4473267) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 30239724216359)) (leaf 132506789159081)) (.fork (leaf 101716973494325) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 127008962797667)) (leaf 4506061)) (.fork (.fork (leaf 121510062301325) (leaf 732911281978543932467369508872)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4358521) (leaf 4555237)) (leaf 1109271653573455062324326301760)) (.fork (leaf 62127843385361) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 124807791796355)) (leaf 4530727)) (.fork (leaf 4407767) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4571585) (leaf 68726792429613)) (leaf 1129071441495734758279361364040)) (.fork (leaf 437603017411) (leaf 683387635040034771392100712452))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 455858856691)) (leaf 4407759)) (.fork (.fork (leaf 4489697) (leaf 437468783299)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4506097) (leaf 107212249784323)) (leaf 48933703852103)) (.fork (leaf 631) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 881482221023039860632889884708)) (leaf 1143928535060736335292688089166)) (.fork (leaf 140204578660475) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 68727732084829)) (leaf 1084509830362490931463398277174)) (.fork (leaf 458812007165) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 53385567)) (leaf 54876693)) (.fork (.fork (leaf 100617059377319) (leaf 4243805)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 57285435) (leaf 445120127705)) (leaf 4555235)) (.fork (leaf 56908557) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 136904835670185)) (leaf 130304007577645)) (.fork (leaf 1005271995260933923337441165334) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4440525)) (leaf 4268551)) (.fork (leaf 792339658304644129070137081888) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32263668c56990f0c8462b4c8590b6315a63dc70703dd31ce41f82ca989331242d682fc98e30dcc5bf8b7d18e21f0450c85c7154a319c3768c7309dd320e5fa89250d96156c6408bf70ba211a46418c4917ee2fb463c833908ee0bf41bf85ad053a050c0bf8c7a99070bcc1e782fc98f71a5463d4c8197da186c63e4c7f851a1efc5ec8bdd11f531f64068c7b966a0f5a63ccc4514ca2d745ad8281033a1c4c6264c7793fa31d62e38a3e98e725a42104c7198ca0dcc06587c10e4a171c3378a3f173e0974550c9cf15422a6c54e894909de02342504aa1988623b40838809011a252455084ee98b331145328281033a1c4c6284c6f98d63194637854b13fa171c45480cb18a628fc12e808d18b213bc5648b990561316635c854b13fa171c06588a918b131be6328c6b1152152c0658acd15a631b61588b950cdd31ae35c8c65843631a643f825d139e319c6348a9d15423192634cc6905a21e3443f834304ba28640468b7b09dd31a608384a111da310c54d894898cf2a7c5518c6598862524631c80911d9318617983cf08d1317e22d8ba1173629dc019865318bb19bc56482b098b710842774c598cde314c5cf8a3f09de09740464c55939a315262bc68918ab1e9421d4c5398a62b2456882b1172e2862629c66f172a2e741588acb143131466118c29189f113c5ac87b8989b113c61087b898970bf45f98924989327b4623c987188b29941b04c438e0e17b2620c5390add30fe0d0856e987b26242b74c3b8f6615ba61cc4470add30de515856e986b1b742b74c33849215ba618c56f081a074a617c56f1376074a616c56f057e074a615c56f0fe2074a614c56f0916074a613c56f11aa074a612c56f0ae6074a611c56f03b2074a610c56f0732074a60fc56f08ca1fb260ec56f01a61fb260dc56f14021fb260cc56f0d7a1fb260bc5e30ce93056119867498271d7c33a4c1187ea19d2607c0570ce9303652a867498171fb437f856e98131fb41ab856e980f1fb4444856e980b1fb4291856e980728dc3f64c018cfe1fb25ffc7fd0fd92ff624a87ec97f703fc3f64bf98e7e1fb25fbc7ed118612225fac7ed038e12225f9c7ed136612225f8c7ed0fc612225f7c7ed08f612225f6c7ed143a12225f5c7ed0da612225f4c7ed064a12225f3c7ed10be12225f2c56f03da03ca5f1c56f074e03ca5f0c56f003203ca5efc56f150603ca5eec7ed0fea0e525edc7ed091e0e525ecc7ed01f60e525ebc7ed11be0e525eac9e30ce92f4e187867497a3213c33a4bcf828a19d25e6c9390ce92f2e2e986749793089c33a4bc78eaa19d25e2c3e70ce92f0e028867497830f4433a4bbf8cea00ec15e4bbd8cea1b6c15e4bbb8cea13fc15e4bb98cea1dcc15e4bb7885603ca5dac09501e52ece4ea80f297631a4c0794baf875e03ca5d6c73501e52eae1be80f2975322ec0794ba788ea03ca5d2c0f3142623425d1c0f3063a23425d0c0f309d623425cfc0f3128623425cec0f30bca23425cdc0f3046a23425ccc0f307ee23425cbc0f300b223425cac0f314ae23425c9c0f30ffe0e525c8c0f3092e0e525c7c0f302020e525c6c0f311ca0e525c5c7230ce92e261b88674970f0e542a480f2970b0e540d680f297070e544ce80f297030e5432880f296ff0e5449f800096fb0e54116800096f70e541f6800096f313240e94b779242074a5bac20b03a52dce51881d296e31b840e94b6f8666074a5b6c07903a52dae4df81d296d319e40e94b67858a074a5b2c48d03a52d8e0e98a930add2d860e987450add2d7e1c681d296bb074c159856e96b7074c512856e96b3074c433856e96af10cc15e4b55813e0af25a9c9df05792d4634f82bc969f0b8415e4b4d903a0af25a5c07d09112d264e28488968f0b242444b458fee12225a1c49109112d064708488967f15f42444b3d8382122259dc66d09112ce624489470fd92cde24485eb0fd92cd624484390fd92cce0e9814711a12cc60e9893b11a12cbe0e985d511a12cb60e9822911a12cae53982bc9653062415e4b2792e20af2592c62305792c8e13382bc96431e6415e4b1f88620af258ec9db05792c6e34c82bc96330b7415e4b17902e0af258ac2bd00ea19d2589c2bd137a19d2588c67705792c3e15e82c10ce92c3615e80f70ce92c2e15e88d70ce92c2615e85750ce92c1e15e81db0ce92c1615e80090ce92c0e15e8a910ce92c0615e87430ce92bfe15e88c70ce92bf615e85650ce92bee22e82bc95f306e44684af79356234257ac66311a12bce15288d095e31f5c4684aef88de2342576c0dd11a12bae50688d095d31d644684ae7949e2342572c6fb11a12b8e1a888d095c323443ce80f295bf234404e80f295bb23444ee80f295b71a744684ad991a2206c0794ad791a2044c0794ad591a216740794ad391a20edc0794ad191a200940794acf91a229a40794acd91a20d940794acb91a222740794ac991a214f40794ac791a213b40004ac591a2054c0004ac391a225140004ac191a217a40004abf857a0cf433a4abd82e60af255dc96305792ae630682bc956f095c15e4ab58f060af2559c41505792ac6000868511a12abe0c08000955b25b40004aab8c3a0002554c79500012a9e000891707292a96000886b07292a8e000895307292a8600085fd07292a7e000840907292a76000807307292a6e00089b90729) (ReplayFast.packedGroup 6 0x38445f58a0505fa29ec1e784c10f9618f45e1883d089e21941b4896f1a1a127c68d8df0989b14cc6264e0b9c162452714ca0514f60bf2708c8f318fa1e4c5f48e109c4f2fb45fa8bf707ae249417e810d14f61e4c50287529c4b000c26f87469c470b2c710c5bb0f01387e60c8c1d066138761c785b29c37137c0014ddf8e36138c6ef4e1985fa249470bc3cf1be938566ac85d69c27309c6178c31089e0bf4492863d0ea6130453d8a049bd30fe46f44e118ea62492707c8a308a537be6f7877c9c1b14944104e0b8f72225c3d84dcd9a823732704c49d0c6a0852703c38f0d9138162608c4d888618f444b8c4c9b8333846e04df99a761d7266bcb8119ad358e6b182fd184636e42e88df9089d380e3e5883c9c030bac3924dcf985e373c17e4dff8a4a12da6fec71b1bbd37ee1518a0e9bf318f423484c10e5537de3a987929beb11a42e84d8d9b1a26d26f9cd0d123537c648d8349098a37be41985cc98cf337c6334ded876a0b7a6f5c2eb02b2019c31c4c5582b2019c4bf4c579a5e315a5bcca1514b12dd65ba8b7918af10743c48c570292315262cca8505aa312e0bf8c4b053a312601c8c4918b20bca6edc0bf1146376c4814de98c6204cc25b8de78e361eea6f2c45b06e60bac6eacdd50c71378e38d83f91bc318c425b4ddf851201fa623c3cf188e02ea6eec9a91095376e3188977096e05ac38d8dd905120b1c03f4dd9945e33cc36f4dd78fca21826eac06711c60564400856308fd374e23f815900cd37461da81829b9f309c618844f18c324946228c610ba137365c98bdd17c630740ee4dcb821a26ba6e4c9b51b8f1ea407585f314b93716406855a989708940a18c4b08d1370e1038bc09b83020c5288dab0ef936fe60383ac9b7b354c2524dbb8ce228841208709087a31aa6dccbf3124936de6ae84bd0f5229742f980eb136a040c3c082110b76182c24c88010716158c3f2847f10c205642018067032e18e44f582eb00661c9422d89fd0276171c629896918b6286451f825d1b0a0b2a6dac903114536ce2ab81d49b63324c6968cb51b5f297c5a185f49b5b34b42a68cb50be936ae419831a9b530e3c49a4da789be04fa6d2cd7f0b99368e66f81ce9b4309cc6cfc8e303c220044624d959b2a2a6c4a484a118de12f43d48a5d0be603ac4da810311c536765b0840e9b3723c458482d29b3333845f683830e720c6450588530b5e33445c08b851781365e5598d2306be2bae0c98aeb04e1365662188ed020e31bc25e87a914ba17cc07589b50206238a6c9cd6b143136463d488e314ba040c2f989b501d5363e2e387c10561363608188e29b070e5c6c181c89b17360449a4d89873a055c4a54d879aa625bc3338a4298cf34144664c5b954a316c6334c5386e61bb41ef85c713fa1f043928c529b0b2df45504d83935207926c0c38f153135fe41989fe9afb04fc26f85f09af70ed421f4d7993520e726bbc5570b0135d641982089ae72a646b8c38f151131c65bf8b7d14322a945688c6709de31c42108c5312d21c946b786ec98ef2b24565866f14321c9463b4d6f93fa171a6b6cc650a9612f40e14d6b947e0972635c1c3121606bc6354c7d8c3631f2625c92517e630946158c4b1abe1ee45ac8d6898970a0417983cf189535a622782fd188a359e17983ce9acb357c3dc4d6385020bcc1e7846907ca1744502892514f630946b0c4c10c7a113a6afca650e253116622819c988f311c05a4d5d915231aa632c0cb18c931a64988c689ab71c1c4bd4d598156279a6abc6a305c9355641184b89aa7045c4824d518b4a07f26a7c3c3005d3536538871e9a970dbc4534d498a8e06aa6a3c99b0c9d351614687be9a87115c0634d4193ee1aca69fc303108934f626981369a770f640224d3994721b9a69bc33f10f134d628881769a6725943074d3184b61e1a697c41b011134b608288e89a57161c0f54d2987460052693ca810e5d34961bb88ae9a47269c32f4d2185421f4268fc54f18a934760d98c549a37268c62a4d198cae315268bc29918a934563e38c549a271c1c3004d118e0e093a687c7070eed343662a84370ce9342e62a80a90ce92f565ea8c549a13168c62a4d0783f63152682c3c118a9340e0168c549a0329bc62a4cff8e3a315267ec36d18a933ee4528c5499f3151462a4cf78352315267ac2cd18a933ce62a880318ad33c662a849b18ad33be62a88e718ad33b662a858518ad33ae62a81e718ad33a662a839f18ad339e62a8a7d18ad339662a872d18ad338e62a855118ad338662a87af0ce9337e62a84410ce93376383808499b7272462a4cd98d02315266bc70714e93356383892e99a71c1c2e24cd18e0e13941ca4ccf8e9e315a666c3e118ad332e0248c569993290462b4cc78dde315a662c34718ad330e62b803105792cae5958c569983315c39082bc997f27e462b4cbd8d6a315a65dc30518ad32e64238c56996f135462b4cb58272315a659c92b18ad32c62e08c56995f085c62b4cad87b6315a655cc550e62315a654cc5506f2315a653c8b118ad329662b855518a9328e62b87d318a9328662a846d18ad327e62b80d918a9327662b8a0918a9326e62b86c318a9326662b831518a9325e62b8a4b18a9325662b82930579324e62b87c305792bee57d8c569923315c1578c54991f11e462b4c8d81c6315a645ca1718ad)) (q (ReplayFast.packedGroup 6 0x2f347444e659cca0ff2772cd43165a2cc41c38c8f0ae13b8e6a983489dc334f44fa895d040a195276fcafb1976297a76ec16b12ee240a76dc4df0c753b666a189b1095a2a52749cd3300c209d42f74deb9a9e207a636cc5b0b8e31b417581c298a734bc4214c5f9a5e133a710cdc90f02238c10885bb0c16388462f880104ba04ec2b18c5308fe37ac0e14d719ae2232a62fc8e318be200474988269daf0e3c3de4ed5877e0a22769c907163239fa768c26505b63b02767c50912061d843d14ecd99a20ed44294ecb9a7a047a70bcbd11142354c60a8b371a36061c70b4e9985a23a62738c7e510c2100c7384ec9805636de1718c4f8322386611b8c5998b203841bf8e1905e6313c2538db70c3536ee6dd88e29d8f0dfc23b4dc991c637246b64ec58e023a460538c718b423a6e2a18c738d62310a640c171154f2a9c6408d6318e536de6b18338954f373c6404c4380821e0463b4d959b2a1e042dd8b7f059531be63781c29b2b36540e14e219b0a0b2a6b5cd6b1c42310a6b5cb7d059531be74c84bd18dd310e6ca81c298c7318c6214e9d9bca3a742e34de59bca35ac5538aa09bcb2a9450c8e659cca37940798975072937966f288d1113e03ca6f2c001131e0e52732ce651bca000432383949bcb23441b380f29ccb03cc0c78394988b34bc17389669c9b2c5c6968afb133e32bc2fa4e279aae0ada62dcd8504ba2dfc5be86ed147e25a462d8a189d831f2463b878100821ac42a185a1014e1c045cd8ec106720c7c4d78e27098239345148bf5124a31141798e650ab6285452c87a31206228c05f82110c162e546c2825d16fe2df447188010ac611fc0ac81c300ce37946db8639027619bc1758e9b18e228fc26d8c7712c23a443fc4ec39d3231bc25e81c29abf332416c85309d23280c23387e10d9e2c947484e4d9c9a110a760cb9516b6113c63b878100821ac42a185a1014e1c045ae88e30f723b046af89af0c7a13047134ec197362e645cb8859063e296419c87a315aa070c481866f114602fc6db4ebf8d060e2a6b1cb5d16b6358a75ecd2f12cd3aee6ac879a98cb31941584c5d97062e1430f4def9982046458c823c9c2f057470b8def069135766ab853116821c2a746ce8d038612f42a58d5d13fa19bc6348ac90fc21afc1584d6d83862e845cd84bd1ada357462e4eb987e21292733cb191982226c1f8880b047a399c2134eb79aae32946508a629d6b2b741174e85946a3a12759cb33165a2d442b085169d6328fc3084eaf83362d441314ead93de1dd45884eab80be0ff46ad4ae5929a13d417a844504d6217411e806115da2b9456d4ea98bee13d2753c85914b13a963d189029d472bec1214c47988e0bf26dac0bf0f4636d2750cd3d17b22f6c1764e9f899632843564e899a5a3a2274ecacd15a631b408e87a914ba17cc07589b50206238a74dc0470a2a05ec62d83df1431320630d84a706fe038411b819105c600ac3268927107e1eec165871b190212dc2ad86310d960fe274cc107094223b44a48a9b1885358e6b18e979cd6359274ac78f07f531362dd825498f313045968b3116b62d7463c8c4d0d4e0aec05d8cc903ad3a4e2b18dd39ba618e2748c9071cfd31b61b989fd0f821c946364daf9a5a2bec6d74c759a5a2bec1078cbd0485385e670867d010539967328e171901359e63c8d6705f931de6ca81c298a72e945d18ba117360dcc6298c7712d20ac462d87c118ea2862747c06b19462242627cc2d184e31161408c451abe313a6e4c1031b913a36632854b097a070a745cab50d1a2232744c87d18cd3a1e2428ceb136d39fe6998cc11cfd3a163d584a49d0720e433d812e9d03354c60882a913b2290a73fc8ef196e17ba73ecd27025d39ee6918b1b0b7a064a73cc9610ff139de14086a69ceb2f5c5ec82309ce70c645468bf89ce3065c4f54e6f978a34cc5ea8a89126a157c4088a429cdb34cc5ea83cd0abd378e1c788ca98e70ce462c823703220b8c015864d124e31cc3dd8c831bc539ae6108c29185631862278c6105f939a61fd8e678f1e0c8a6d4cda9119539965fb82fc9cc734cc5ea852901320aa42af8a431cc3369c0064e5f897a35743374e5d805219f45284e19966a38626dccdb916b2358a72dcd81047d373e6188925185e17446e7846898ab11fc62a83849cb31eec0994e57876a030a6e7cc2d1b9e2d643dc82fd1abe39561e7828105e5394e5a88a531b7939466668a949c9b14cc7264dab9b5627fa727c4c10886393631e8897189d389e59a8e269c971e8c08a4e4985ea002c5af4e4791e6156a6f8cc071816187a71ec66706b638f26dccc5108d20f942e88a051b7224946f882fc9c8b19f47174e439a862a52720c55703bd38fe28687f89c7b2f5c5ec8bdb177e38ac25f4e2d9aa638b271dcc810ab538b63728e2c9bd337a41654e399aaa1eb271bc631104209426facdf5124938d647188010ac538ce05d844f188a1a9a718c3cd00c538be68b87191b8138b63208d9a9c5735ec35d4df194f630ac708c4c10f72225c2214c518a660a04179872b079e130417e84430c7a225c6284e19894e312c30d83d717d22fac70c4e139ac6186c253837f0d9611dc2ad833911e6384c3c94bbf89ba2efc09e4dbb8b0636ea624cc490cb531ae13c8c6a98b331641564c4b98961a5263ecd63162a0a04179855b18fa) (ReplayFast.packedGroup 6 0x1dfc66e5071957e20cc1e38cd6a0df32443048cdca0db2afc4848cd6a0d72afc1008cd69a1f34d45eb8d0e9a2734d45eb8d129a2334d45eb8d10a0d32c543c7818d0f3d419e58a89e50a421e7a832cb1512e61e7a778cb3702ae257c7785063966e137c3038ef0a0c32cdc1c782531de1417e59b88330efa3bc282ecb3702de3bc2640c8e303c2320434187409d7f238c6408ebe9baf0e146eb84030a5931ae1c28c6b01d617ca700c1c31c0219ba72fce5f038539c673881c2a0b7070c17583729b77070c25e854a9cb30ac43f0865309b531a615887e10f8231a2625c2b10ca604ea72ace5505f93b1e1eb833918963b1a6e2cdc507ad372e6e583d69d230ce42848e91142a016a706c339094e3b1a5bccb7906713b16762831f067138660b582511c32383274dc16b04a23a6c4bb811498e331c4137816a9bff05ac70c8dfe989f313c35082509c9709447258e9a9b6f0b2c3bd8db7077e3962764c2cb00fe3b244ca8132989b0b2c3fc8c4d1b75379e1658de702654166019866e9c17382c2274e779cee02ea62ccc590bce142271fc7610a113b563bd807f1b6e3b52707c77b14da02fa639cc7306d61dea621c07f1c1e310a624c925107a31242e84df79bee2492553caa71c7d415e3c78a45110131ee3c784a918f541563c7832aa0a71e3c20950518f1e109a827c78f009541363c788629e5b17dc0b48f2c994f17dc1d28ca6a09717dc37a8880a09317dc12250478bee291a822c5f70df9410e2fb8080a08317dc142503f8bee0932619c15710da30ca5fcc1570afe2fe25e0c15709862f0281ec1570d8140ee0ab8a96a073137c0f18bf8a06f137c0938bc099a3137c3ea8cd0a06b137c316503389be22d2818c4df077140be26f803ca05b137c22c502b89be117a67ac38f010e33d2814c38f01b63342813c38f0fe540961c78026a0470e3c5195021871e032256dc0e7110e2b6a80fc0e705ae31ea80ec0e71435406e07386d4a033039c0d3501781ce08e25afc9e511b62d7a80ac9e510e63cb2809c9e50b12329a588c9e512ae2c426cec9e50a0a3672808c9e504c1403e4f28a3aa01b27940af500b93ca1b42804c9e5064d401e2bd825919e940162bd883117812e9e2bd8559174d400e2bd81b719a140062bd828e9fff15ec4cc4eeb876a00847754ffd876a1f745d34ffb876a03e27fcc3b508a13fde35586031e593bfe355837b1dfd3fd6355826b15b53fce355834b11013fc635588769fdf1aac2084fed8d56144a7f5c6ab0b2d3fa62ff839b16bd3f9e2ff8017194d3f962ff862715b53f8e2ff824b1b393ad62ff89411d693f862ff88f518f53f7e2ff8a7e9fbb17fc3f74fdb8bfe0ad27ecc5ff0de13f5e2ff81509fab17fc4e34fd38fc20a441844fd18fc2116c26d4fcf8fc227f46344e9994321b3c1ef817a9d6328643678eb11d313f36419895518653f2e419801117f13f2641989cb19e93f1e41985af17813f1641982ab174d3f0e41986c719a13f06419887a9f7f20cc0dd4fbd90661b8a77bc2831ded3eee2248ef69f7321c46ce4fb782ce36727dac74b1b393ece19b8f2c9f6315b47964faf865a329a7d6c4fd16213eae1d48efe9f53053475a4fa789ce3ad27d2c8551d693e8e2ee8eb49f4317ec75a4f9f83162b6a7cec04f11013e6e4078c7a9f3301c463d4f978b2a3baa7cac1f11dd53e4e47c8eea9f23058c6194f8f865e30ca7c6c50118653e2e3438cf49f13105c67a4f8792322f027c2c1bd174d3e0e3348ba69f0326b45d34f7f8cc233427bec8ad14093dee45180be9ef312641c54f7788b604ea635ca5d18d5318e28a8c629a7b25a4631c42118c53b7e6968ede9cdf29246a98c1110ca39ba72ecd391cb93b666648ed89c8b34e459b8c151c893a0e6938e829abf355c6af4e8b9a463a2a575cd2315d538c66a68e309c7b34f471e4e519a8639427bacd4300093dce6a98a429ee3354c3a84f6f9aa61bca7b6cd5307c53dae6a680629ed334f41764f679a7a12fa7b2cd3d10513d8e69e890c9ec3349c4f94f5f9a9e12ca7aecc910fbd3d6e69f85f89eb334fc0364f579a8e146a7aacd4703093d4e691888c9ea334a401b4f4f9a5e24a27a6cd2f0b7d3d2e69388389e93355c2984f479a86140a7a2cd570fd13d0e6a1886e9e83350c0b24f3f9a860cc279ecd2701493cee6a285989e7335140fa4f379a720fba79acd3914a13cce69c82309e6334e42ef4f2f9aae298a796cb390ef13cae69781789e53355c3394f279aae03ba792cd27025d3c8e69382fa9e43350c0eb4f1f9aae0d7278ecd570e153c6e69c80a09e3334e421a4f179a72278278acd3904d93c4e65588aa9e2334f42314f0f9aa60422786cd530b1d3c2e69182709e1334e43154f079a721e82782cd5310153c0e59b88be9e03348c4bc4eff95be22ca77ecd230a4d3bee69186329df3348c0c94ef796c620da77acd3d01a13bce69e89a09de333840414eef9aa60132776cd2303913bae5b18a669d2733047494def9a6637ba774cb211b5d3ad65958eb498f3350c63c4ea39a5a3a8a73acd391ce938b61a98e2c96eb34bc5ba4db1964236c2633cd2d18cd387e6a18e1e9bb3350c6ec4e879aae3a1a66ecb8d19b931ee6498c7a9b3b330c6ce4e8f9aae3a3a74fcd271d3d3b9e6a188d3194a15c26cdcd531b35365e5948d9698eb2c5c2a68c749d13))) (q (q (ReplayFast.packedGroup 6 0x2f745eb91891ba6451c65b8ddb10263b746ec891f205636ac6248b27231e425a8cacfd11fa6416c82c918d1ba6451c592919515a62b448c68bf51bea31443b88b7f205646146d58dfd232231228cac91f0be2376476e91951bfa12b40cf91931c7e31244328dab23160a546548cad196a36cc8008c811bae334c5e7827f210146565ec8bd7129e465414a80cd2002381c8be5195964a2e6c64183f917b62f5c4248bbf182e2adc7608f0115ee133484a8e371ab224b47b5519395a62b445bf91919b2e34f41098efaa31f44cc72a4dab97b62f5c60888651091376e65b8f7b1d4a3afc5fa8df51736320c1fc8de11a8e2f645ee8bdb17ae37f44a79185123e376c16c88991c7e462c5938b1f1892375c608859f109236ac798518d96fe3614631ce99153e2a8c5528c62a31717c46288a290e563a4c84b8d591ed608647608d65182e39dc68a90b0a3131dc45bf8d8520b631b47bb8ad122f23a628c3c00f21f546164a7917ea30331dc30591811cf1460e82d8e351ba5460656e8c5b17ea37d471a8c511ba628a482d8c6d1da63f426b8cbc51a06244434b8e271ae245528bfcdfb205a2f645eb917d9cea45ee798830719a943d664183f918ee31c476e90f516f145e658d81351df545de58d81351e0145d663b8ea71d8a3a9487a4bed8ac23e626e5cbf517da372a8b9cb351b8945c67b0916fa08221728b6c27f20f945ae60a807b20c545a65cf8b9d1f85459e86b8a7715ae2b5456790c720b22e7c5ce8b95154239646c951659cd6186a8b1cd630c3545865918b27228e31528afc345084a3daa8aec05f1cca400a8adcd0720f9456688b8a031fa1435686a8c54a2af29e479551558a5242128a9cb99172e3342863cfd1218e31a28a8c98520f9453e30d8c051bea31444678c0d189243be58e90eea29b2fac89e514b959e2b547008c64a2930f148475147954e38d28a2cc97183e0e3c14f80d6a287309c7c051419e4e36a4771513f9b76397c7e78b9513a2319289ec6cb166a3b1c6e28dcf0c3544ee1858d64a2732f243338eeea26f35648998c49179244d63338f72a267226c0fb8e96a263310c75286cb16f20fe47108de11bf944be7008c64a25b36ec72f8b9518c943ae82d90eaa25732d484850f9999a43e2894cedd1885449e65b8f24a24b16f469e51239ea644863da911f996a424288ec1b12121446e5688f531ec22acc0df8d3ca2330c1c6695117a0b6363a88acb511f59444e58d8a290ee244467a9898b2129442e25184232215443e6f08f7b1c1e443487d8edca21b37847bd8e0f001e3b72885d0591b1d441e82d9106a213397c6dd8ac918c9441e63491011f9d44167bb8a7720b22b246255103953e2a8c839510195923802762cea71d8a3a947bd8e20a1ff248c85c50fd94a61b947824d9d8cba3672667cccf217143ee55d8c8f1f31393e2998e4ea1f33dd4728848320ed43de6c68dc6a1eb3dec8734dcb9bee372a879ca290a6640746b08e77004633147dc4e0b966a37126e5cb351b953df66f38c5b21ae29dc5678e59172a437a865d0cb16ba2d6c7be8e29184630a470550f19c1e43be5298e84a1db416c56a8acf21d73f3c6348b951c0143a656a8e5f159e2e546dd8c64a1cf0844711860b21cb375486750e3959e319486b8ad520b2363c62d8de71c0243863058dd4a1bf435c56a90591f9e3f447008c5b21bb374c6f390d4a1b72d745ad90d99cee38cc6108d6496f72a9c71a8dd315aa2b3c6b790cda19a3802758ceb116f61b3c376817a96f72dec55050d79d7e39c286ac60b1c69434e67f9080a1a305f4587896aa19f2b545678c6ca19b416c5ca8d8e9ab72b6456b8e650476356a865cb5d16b614cc70250c9a1922b5c56a8acf20b638045cf8b9d172a2a846c78d92a1932b5c5678d6f18ca431e5cc8b971b262a826e0cb371a7237026adc05f1ab539fe3098d23164a39fc734888c9c5f34e459b8e2e9a7b017c277894914320f7c69e4c6380be13bc4a486cf008e318a862ccc11a660f142f74e859aa62d447424e639aa62f247314d87981e2f246c34df396c2055c4f88df2a187325c4f285d90df1430664b86ab00a61be2781cc950bfe1cec78150bf992e17fc1f486f8a17b2d8441984c51be53c4e60c88330e523c4a85dcc1f10661f3406b50b9992a074478150b796c204a46f950b596c20bdc6f950b396c202dc6f950b196c21aa46f94d5f997e357a740c86517923a02759c7ab15763aca6c1cbcd1a5a341c5c48cdf1a461bac27b88ff1b060ae26d6cafb163e36b2857cb8f1a4a0bfa856cb8f1a4a1aba71ccc1b1c7142ae69b8bd9050d42a657d8d2d0809429e57d8d2d0ed1429657d8d2d14bd428e69a80fc9bf32ccc6fc50a1965a35242a9509f965a35241ba509d9a962cbc287509b9a4a2b0c46e5099998234cc3b25097998234cc0305095998234cc1ff509395f634b452f509195f634b42fa508f998234cc11e508d998234cc2f7508b983635544c150899a561dba6a0cd4117c615da843cbd91a6e1912842cd3317aa157a6dfcd511b7d420e6908b830a55420666f8d2d1199368e6968da2a0ff34b466f82b8a0fb34b466f856aa0f72f7c6a4878a9a772f6c69d8be50fb141e65ed8d3b17ca0a9a83bcd41158e289a66bcabf09be16a466b5075957e15ec08d8cd6a0e7017c27789490dda34f266ecc911066) (ReplayFast.packedGroup 6 0x226473b8ed11d21446e6398135177e033470e8dd918e2280c7e88cb71da63224191885d1d2a410488d51e597b62f5c5df8c72a38b32d48494ed19da20f747b54ec18ee22c9455b81351ea53da65ec8bf517b631243338d871ed224b476051b397b62f5c8d94edfa2ea372c7bd8ea516f2432c0b090cf17ee359c64183f91bc234fc6a384b106be09f4409842d1dbe380c70790f521b6375c5e48c111a3247128f0c771156e04d47a94da597ea37d46288a2917ee39547bd8de11a7e2f6c5eb835f04fa0bbc6248e0f1c6e463c5df8c111b4a44da79bca2918b6416c6368ed31fa1472e55b8f52a1bf437c8e58f3723c2479c8f08ac923ba3ddc82d90591ba62e8471a8c830c160fe41088de11ef63a948f28f7b1d4a47748f08ac91eee41645d08c8307f237845fb91751b9638a482d8dd323aa2edc5d88a771a8e2f745eb89371fa6204c1d98edd1c7e31fc34d8d7523c547966fe8bf723962fd48ee91e115923ddc82c8ba1159e2de471d8df51caa45d46e58e2920b6374c8ea8a29048e320c5db8bb114ee3cdc6a389371fa6321465b8f61138238fc63f809b22fe288c6248b1923c9479e5fb91751b9638a462d918d164a2ad48e987710ec6296c8ea8dd320b643945af89371fa12d7e8058acf190a32dc75a90971d262d9c5af51e5a266425a8f1cdd91a92162c8da8e0ea3c3437c79b91cb23ba2fdc8ba8dcb1c52316c88b8dd323aa1dc45148a771896477c8c64d639ac6373c5bc51df964a29dc62d8d8f1df6466c82c898b211a32dc49b8e58a3bb3afc73851d78422182c71a4f379e6e374c8a391cb17ee45d46e58e291ba647548eb918d0ee2477458d91d2a3bb472c5fb91751b96437c7148dd323aa475c8c6877118b6363c8edcefb1d7e39c4426813520b147663338f66a3af437c75f8e7114ee3ddc6258ac9109a416277ec75b1e1d3bee77d8b071df947568ba8dcb17ea31448658df51c6a38ec30582111ef63a945bc91c1984e30b47274f37a1be31dc5fa90cf21ca2e8479b90df2396416c7bb918d18b6445c3b88b1b23a53cde6288df51c762de47528f7b0422213473c51d3956a3c2a8e5d0df2396374c8e98f3721be470475f8e7118b647348df51d3836a451a8e8cb511b79473e08c9094a39b2fd46fa8bf71caa39ac6b28c51145232dc58c8e92a397138487251c19e6e437c8e491c11ba6138487251c1836a451a8e4cb1917ea37d475f8e7114ee31445148c5b239235248e09097212a328c6508cb71f6a2c3c7d08d8f1cb2241c1119058a3930e245fb8bf51bea39545ac8d651d7e39c46288a291b9e320c1fc8d4718b62dfc5ee8b7d17ae196427090e51ffa46746e983d3080232dc71a8dd9212e182c6ac82111ed63dec10c8ea51dba226471f51c78cba46d28e2cd07238707e48a051c197ee2fd46fa8e5516b2359475f8e7118a2373c62d9133189246fc75f8e7119060fe46f08a2918b62dfc5be91c11ba638d4305821109c23e046d391bd236a363c7699058a383138487251bf8cb213848ce51bd9d02383a8d9cbbf1c1d3cde86f8d4722ea372c62d8bf717ba2f5c71d86cb1c520fe46f083890cb206d427090e321ca374c8db8ebf228e39c48ce8e35196e182c1088f7b1d4a2de45f08c27185a393c51491b91aca358458c90971ab2008c7b58e770be21d9c6fd8d751bb23b7440991311e6e0ef48d951bb88d633347da51b9996e2c6474951b397ee45d46e591b31c5146de27090e51ba61b2c1fc8de121c62f7c5bc8ea51ef608443058e34a36b321455e8fa0a367425c7498d651caa35840fb8e02a3632d5c7da51af990e08ea8d6cca11f4146ae84b8b1f1c6a31528d4cc2d184e39548d3d19f1ad1439662d91a31add46968d28ba121ca2de28d2cc5b1ade38d46e991a39c022b2488b51a19c6639dc8cfcb591ac9467653b8e591fa22b2482c5191957a281c7d0518f9632241c84a51819aca358286fc46714061f245cd8c8307f237845ca90d721be1f245d58bad173631dc8c08e3b16f23a947bd82110c1639e48c7918d23063dda86fd0df22fa3ddc82d8dd3228e464451491929e6f2f645eb8f3709b23cc28cdc1351df546668ba8dcb219646428cbc5330b360d8c702517d972a2e6c64183f91bc2435c56e8c7717ea46348be8e79228e08446e98f7b18da3a948bc8b790ee238ec6288df4a1bf2e545cd8c8307f2378486b90df18b63f447e9905b231a374c8be9146a1bf29dc75f8e70a3272e5476990591d7e39c28becc5b22fa416c6e991910ee2464c3058e34a2fb3f445cd8bf522fa32dc58c8b9b19060fe46f08771145245e484691951316182c78090df042145f66288df51c762de47528f7b0422182c8ca8ed31cd245e28c9cb9b19060fe46f08b950422383c75f8ab71ce245dc82c519197362fd46288df51c6a38ec3058b791b6b36d410850df956e383a86bd1751b96316c56a90d716f6437c8659059196e1dc45148f77231a2c94846898b1df5463e6d59194a313374c82d5195972a316c6b78e011c6a374a6d5cb2517ee45d46e58e2918b638d46e9905b1fa232dc8bc87710e061d8c628900b1d26425c7088e4903ee380c6d58da51d0146065cd8c8307f237845ca8d4718b62fd45ee8bd71bea3afc6288e710ee228a453b918104223dec7529195230208447bd8bf51bea31445148b9b19060fe456e8d4717ee)) (q (ReplayFast.packedGroup 6 0x2dfc6c28f7b1d4a2de45d08bdf17c2309c61691a920b2393c7bb8e99238b2ad45928a290ee2378469f91c5156a3dec69f91751b96066c0908e031c6e199c7508d7b08023dac6ac9112a38b46cc6bf87671ed6356488851e3956a1dc45668acb16fe0eec7a985bd1a7a322c7cc51ad94522c9455a91ad212d472e71d91d715ba472c71d8dcf19060fe46f08bf51bea31448eb8ac921be34fc6a391dd14ee2f745eb8f7b1d4a478c7bd8dcf19060fe46f08bf51bea31440b08ebf23ae2b745648acb21be34fc6a391dd17b22dfc5be8bd71b0a24dc87290591f023ddc6fd8edb1d322c9455a91d91bfa3ccc7988a3d1a9e47128f1ce9720b22ec45db91e317662edc5d88f7b1d4a38ec6e78c8307f2378486f8d3f1a8e477453b8bd917ba2f6c5eb8edf17663dec71d8dcf19060fe46f091d721be34fc6a38bf5164a2ad48c5835f05de47647078c491c6e26046088bc90cce47a471e4edfa31a3f4c40983b31dba38fc63f809b0d363b6c6ba8f651bb238dc2c582051c1d478e6fe917f123e026c63f8e3f219e47b48c68fd31132478c76e51cb8422182c71a8dd320b6439449b8e96a3db3dec71d8dcf19060fe46f08bf51bea31448eb90df1a7e351c55a918b1c1e46cc88dcd490b163e846468edca19f2f645eb90cea3d3377413b8f729d2f2fd46fa8c5114522fdc72a8acb18b62dfc6c28f771fa23a646428cb7164a2ad47d090971d262d9c74b51c5a38a375a8eccbf51bea31443b88dcf19060fe469f8bd917b60d7c1778f53189238dc69091d8a3af475c8ee8a77189647a488d81b5154e47b288dd1dd14ee475c62591e9223638ec36583f91bc2472c27090e2a397472c88d8e3b16f23a947bd82110c1647b68eb8c5b222e38d46e951cba3ba316c8eb8d8f174241645fb91171ba645d46e58e2923aa28a453b8c4b23d219647698e58a2f73dac8accd7f0ecd446e8ee8a7723ae312c8f48c5b2392473432c8e58a3af475c233911aa3af475c23391e8a3af3ddc82d8dd30f92451a8f4cc5b21be446c8c691e9222e374c8eb91591c7647a46a38f7b1d4a46945538ed19ef63a9436583f91bc234fc42689a5079a438c5bc8bdf17c23dac2f8902b22fe46cc13e9130a2b3477462d91e9222e374c6e78e35228e182c10891eb9ef6320c1fc8de11a7e351c62d8b7f16fa21344d28f81233a40ac8bf8dfd04fa204c70791b30b163b728f4d1e918ee47ac5fa8df51736320c1fc8de1175a34fc6a38bdd17ae3dec8ac8f7b1d4a2e6c64183f91bc22eb469f8d4718b62fdc5ee8bd704fa04846fe8e3714061f248bf9147123e17c46e98dd920b63b747e882d91132311c7688e3ea2b346cc14a80cd1c0e38746ec8edd20022e6c64183f91bc2351c62d8bd917ae280c3e491471ba6416c8ac881322f637f28f5c2110f9239e28f4cc7723d238ec5cd8c5b1ef63a945bc87c916f547a610887c91cf1433e14a90cf0199446e8ee8a77223647a4625511b98b6446c88b91eb23962fdc8ba8dcb1c52316c88d91171ba647546c7918d21be34fc6a391ed1d7e472c71d86cb07f237846a390df231a376c7078bb717622e847bd8ea517ee45d46e58e2918b6446c88b8dd323aa28a459291dd14ee34fc49b8e59196e425c6ac8edf1bfa461404d85f118fe3dac71f858b11323b728f6cf7b1d4a38ec36583f91bc228a48ee905921c63b045bc8bdf17c2463c8d98d591afe1d9c7b551eb8422182c71a8dd2a3d347747bb905b1ba646645148a771406464c7e94d2591363df60fb91809bb72ecc5db8f7b1c761b2c1fc8de11a7e2f645ed8bd704fa04846ed8dfca3972fdc8ba8dcb1c52316c88d91171ba647546c7918d21be34fc71a860b042230cc6e78c5b222e374c71a860b0422320c1fc8b2521be351c8c59133976e2ed46e78c8307f2378462d91171ba638d4305821117ee2fd46fa8e5522ea372c71491d51452477453b89371cb232dc7499097218a35946ac9133190239ac6248023237a0aa46238da702463e4a8c5cbb3176e3dec6f08d3f17b22f6c5eb827d024237f46edce3723c324dc7b2819904f6433e8008e0722f745ec7994c339b9e320c1fc8de117ee2fd46fa8e55145246348ee8b7f16fa3e047c290592056369c7608e0f2366463c24f9133186646f4624511b97ee45d46e58e2918ee446c7bd8ea51736320c1fc8de1175a3afc8c68b2517ee45d46e58e2921be34fc6a38bd917ba2f5c8678e3b17ea37d46288a291736320c1fc8de117562eb45ca918d164a477486f8d3f1a8e316c5fb8bd917b62f5c5018f3723c22fd46fa8c5114521dc45fb8e551736320c1fc8de1164a32dc84b908d1d2644cc6b28c491cd6008c6ed8cb71ef63a945cd8c8307f237845928d3f1a8e09f41d98e0f237a38fc6d3918a9bb7376c707898b239547867e890591b4a37f48f08e0f120e2efc84680cd197232d47038c471bae23fc79850cf96f2433c8658dd3048e28a471a860b14063df465b90971ab23b7c6fe917f123e026c6ec90f505b2322444c90db1ec238fc6928f3905e24314640511b8422439c305911b17ea38ec6fa8e3518a2374c5018f36a23738d46e98b9b16f23a945d6918d164a437c69f8d4718b62dfc5ee8bdb17ae416c6368ad322362e6c5bc8bad231a437c69f8d4718b62f745eb827d02423b048988e4b0a66280c7e8917f123e17c46ec8c7105b2) (ReplayFast.packedGroup 6 0xf347c08f85233a369c8da91c71a921f3c6b48d87181e37cc68e8e9aa317433c7688edb22f2463413e8add1c76373c64183f91bc22fd46fa8c5118ee316c73c91470422374c7bd8dfd20b643948c5893707d63f4476e87cf236945e656491dd1eee462482c884d154d46466429190a19f3b6c5fa8e3b1bea31443b890cf156a2c6c78550cf9db62b2476891dd231a3ddc8c49059109a2a9a8ecc2a91ed945fe8428d7322d93da6643913395762fb28edc1bf1d3d2b0e58d82470ee22dfc77d8f0b1d3e2ac42de8ab3158634f276dced117ea38ec6fa8c51048e1dc475f8dcf23da477453b8c5b17ee2dfc5be8e971db638ec7688e9723b634fc6e78c8307f237845fa8df518a2091c8f68c7718b62fdc5d68a030f9239e48a382111ba63dec82d8c6d1d4a3ddc7e8918d22663dec69f8e3b1b9e320c1fc8de117ea37d46288bf717ba2f5c13e8f691bfa311c65f8e751dba0fac6ec917f123d44ce8d98b1b0d7635ec8998ad315a22fd46fa8c51048e39ac8ec51339bfa44cc86751db9da22fd471d8df518a21dc48ed87c9228e374c82d8c6d1eee45e48c651db9da22fd471d8df518a21dc48ee8a7718b643946c78c4b1ba646348ed91469db743947c08d8f1896374c70d9059231a451c5688ad3134a467474f8af1037e157469e8c81190e2acc67b8f251ea632ec65f8b131652375c6238c49239307e48b64e6b9d3e2acc0df823a9ceb091c6448e7c9d2f316c5ca884d222e451c6e9513387d6147c2718edd1c7e311c64488bd197e3c8a768ced1172a38ec6e78c8307f237845fa8df518a228a45fb8e5523da477453b893722663a5c82d8dd31c6a182c1088f7b1cea3f4c8f3918d1a7e2c9455a8e6b188e472471d8dcf19060fe46f08edaa393383c8e48b251a7e2fd471d8df518a228a43b88dcf19060fe45fb8e5506be0bbc8ec8f53189238dc4c0898b1822377489b9094a39337f488d84e3239144ce7688b951c76373c64183f91bc22fd46fa8c5114521dc45fb8e5523ba29dc62d91171896374c8c68e35164a182c8998e6b0422311c76d91de9ceb38ec5fa8df518a2091c64291269db7462c13e8dde9da338ec6e78c8307f237845fa8df518a205843b88ebf23ba316c6b78b7f16fa3b445648add20b238047c08f771d2e374c6fd8edb23ce463471a8d3f164a2ad4305862f04223dec8ec8dfd224239d279bcf6f1b1645b2768ce3b17ea37d462891dd14ee316c7688e3b17ea37d46288a2914063cdc6e98e350c16084461991931a7e3dec5018bad1c76373c64183f91bc22fd46fa8c5114522fdc72a91ed164a39ac6238f6923661aec6bd8da50976475c6fe835f05de31247508e369b4b033470e8d3f1ef638ec6e78c8307f237845fa8df518a2091c8ee8c5b17ba2f5c8678dd91bfa3b746d2905923c63f428c9d193231930ce71d8bf51bea31445149193231a2c6471d8bf51bea3144514877123ba316c8cd90591fa232dc846898b1df53b4688b8d8f1896374c82c918d1c6a2c9430582111da234fc6194ed197ea38ec6fa8c510ee2466a750c6671d41478e64491269ed334fc7bd8dcf19060fe46f08bd917ea2f5c0cd827d024231246fe8e37077a138c79880df10ae37746bd8f68a3af3a945fa8e3b1bea314451482471b9e320c1fc8bf71caa477453b84e30a3e0fac6238e3f1dba32e47358b25231a3ddc7e99059117a32247914e6b99723a4c84b8d65004639aa8e4d0cf2365464e8ee8a771eee464c7e951eda3da47248eb8add1b0b06d427091471ba6439286fcb791c6a472e75291cb0c1547b68f68bf722ea372c71491c923ae2b745648acb159e437c69f8d4723ba31dc62d8b7f17ba2f5c6c28db521ca41646e98f7723aa3a6455a91e31ef63b447528aa72349478e1088e211cf22de44d28ea5233a32147d08d4923c644c48bf90cf123e47946ec87cf18e1478e58d91e29b6b2e844268b791b6a39e28e5cf7b042147b671d8dcf2392475c56e8ac921be47748f68dd31c6a451c305884d042241648f591caa3db38ec6e78c8307f237848e491d715ba2b2c86f8d3f1a8e31dc5bf8d8520b643947bb884d126e3a6473c8ab504223dec8f686bb219e35ec6fe8b1b23b1472e7bb918ca393472436583f91bc2472c5fb91751b9638a48eb8add159e437c69f8d4709c246dc8df90e5196e374c8ea8e351452182c1088f7b1d4a2de45f08c27185a46e46b28d611632471c84b91b31ab245ea8e4d1cb23ae2b7471d91c9239a46fe8ee91bf18b5472e8eb8acf23962fdc8ba8dcb1c52437c8898e2116f22b74108860b231238f48988acb1b0a2dfc74c8f791a7e351c63991d7159e472c5fb91751b9638a486f91131c422de456e82110c16462471e9131159636145bf8e991a7e351c0908e4b23c2439471a8dd298e731cc82d8bb121c931ce7528c73156a2f645eb8dd323aa1dc40b08c7f23ca03348678e0722423cca63fcd490b163e846468c70a2432c9451e8f532242375a5d8cb791d4a31cc6a38c5b17622edc49b8fd122fe433c04d91e518fe162c748889918e147865ec8bdb17ae2edc5d991e09c7b3a948eb8add1596437c69f91751b962dfc6c28e99164a0d7c13e82ef23c631cc7258c5123aa380c6e98bc91822199c8728bb717663a8471e91e9130146267bb8e352311444e36583f917ee45d46e58e2915922b2c5678d4723ba)))) (q (q (q (ReplayFast.packedGroup 6 0x46264208f00a3bb395416d8265234d36166c28e5497ef2fdc6cf51b5957a46d26c2c96f13b2469a5fac2d919123c928d2c9b11ca131de4d88f169c773954217851d234d4756846898b1ea545d68468c9f1f592fde7268c54a1cb2c6c8dfc1351ea5316e27b8eeca3db47b462d91bf190a43945fb91751b9638a48ea82471c7631dc0da91272349439662d8c7715ba374c27090e4a37f316c56e91bf18ed38ee71d8bf51bea31441238c5b15ba31dc8f691bf1b0a321465b8e7c9da302640c3834d2341358e1f5858b1bb1316e62d8d63222e374c5fb91751b9638a48ea8a2918ee46fc76881b5234a47746c784e11da641626b1c46718ed3b467688c7723ba29dc62d8d6308ce31da6b1cd8f1cb2138463b8bf51c7637d46288a2923ba41647698d84a19f2c6465b90969da3196463bd1ed18ee316c76890cf159e358c5d08b791d4a3dec108860b231238d48c68dd3156a2c6c82d8db5126e358a6dacfd11b6a3214893898d16be1eda6b1d0cf15ba2b245678d631da247b48ee91751b96316c6b78ec31b8e2fdc82c8e011eee374c8c68ab5163638a48ea8771048e474c69f91e5134a3b448d291dd219e2b2482c8f77231a2c6c62d8d6f1c02374c5fb91751b9638a48ea877123a63b443178bd9159e3a945bc91c51c412f667bd82110c1638d28f2d19d190a3c947d091271ea632a46588d49234a34844cb8bc523ca1b2c1fc8de117b22f6c7528e3716f22f847108f651c5646ca8f2cf7b23ca084414a860b1c82368473650cfa19e21347688edb231a2c6c8f691dd22ea372c62d8bf722b2445c6c78dd320b204d471491d51cd626948674e6b9cd646728acc7c9219d39ae5698ad10ee2091c7358f52a19f3b4476d918d16361b2c1fc91ed23ba29dc8ba8dcb18b62fdc5ec8bdb234a433c69f915917422e545db8bb31d7e445c6e98e2923aa1dc4123816114521fac49b8e59196e423486280b90346262c6408e350c1608447bd8ea516f22cbc5998f531d3e447c5598dd71ab62f0c13f8cf9155e3bd471b8f65033236cc800916d223242028acd0cf1da2469436583f91bc2477453b91751b96316c5fb9159219e34fc76891a51ac63b6c8c68b1b0d960fe46f091ed23ba316c5ee8bd717362eb45018c6d1ba6466486f8771048e28a482c91951fa2182c65b8211211a3dec8d9898b1d4a03345bc8e1d1ea6449c74f8ab31912356c87a8737158637628acd1171b1e438c6e990591c5247545148ed31cb2358c6e98bf722ea372c71491d51452463c6ac8d3f1da21b2c1fc8de10c5e45645bc8ea51ef608443058e34a2b32f7c5f08e211ed645648d94ac384d238fa636cc5b20b631b47e88ad115a604d44838ed310ba39fc8208e6aa26b304489a50cf9da23b6c8c691ed23ba29dc8ba8dcb18b62fdc8678b95222e374c71491d5126e2b0c72c50cf9da23b6c8c68b1b23ba45d46e58c5b17ee433c76891a51db6463436583f91bc22e6c5d68bab1406435c8be8b791d4a3dec108860b1b564652867d1171b1e374c82c8e2923aa1dc48cd4d639ac621346b190cf159e3b445d08b791d4a3dec108860b1c6a374c82d8add2312463455e91ed18b646948f38d3f024209f47259131126e3f448f08c85196e0fac7928c710f6e1f3c75a51b5991a1f3c7d04d63a19e2af456e8acd15922b2c76891dd22ea372c62d8d6f17ee41647008f771ba6463471491d50ee2358c8678ac918b635bc7008dd317ee45d46e58e2923aa091c8ee90591eee463456e8ed123da479c8da8dd317ee45d46e58e2923aa18bc8e282110c1638d28dad19d190a449a6b1d1a51ac626948ce8c85236a22dc7cc823b16363a5a6b1cac918b635bc7008dd317ee45d46e58e2923aa1dc458d91d29d2f16f474551c5959e1b2c1fc8bf71ef63a945bc8bdf17c246a48e250cfa19e3a5c62d90cf172a445c6e98bf722ea372c71491d51da2358c76d918d0d960fe46f091ed23ba29dc8bc827d126e396465b8e350c1608447bd8dfd1bb60fac73a8edca2f32c9462d8b95222e374c5fb91751b9638a48ea8771156e3c2a867ced11db6463455b91ed23ba45d46e58c5b17ee433c7688edb231a2adc8ee91751b96316c5fb91791c5247547608bf722ea372c71491d5048e1dc459291ed23ba316c5cd8a0321be41648ca8fd10c1608447bd8ea516f22b5c56c8f53224e3a7c55491ae9d83363c7609058a2f32c9455b91ed18b6374c82d911718da280c7e89179196e2bdc578908d22de3a7a8bccf531cfe017457990411d3d433e8d287c9222e363c6e990591c5247543b88247134a467474f8af116363d4a86fcb9b21bd472e734918ea34b31dc62d8aa71cf22dec1088f7b1d4a2de45cd91a49ac7358c8e58e349db7477453b8f771896416c5cd8b951ba6416486fcad521bd3b467688edb219e45e48c5918d16fe213471d8dcf19060fe45fa8df518a231dc73c82111bc2383c7bd8bb3176e2c6c55a8d3f0ee22f645ed911b23661aec7a98d7b132e3e125bfd1791da23b6c867918b231a2ad469f8add159238ec6e78c8307f237845fa8df518a2316c6b78b7f16fa38047c08dd3205638d430582111ef6383c88d91b29f0b3d9471b518b959247747bb918920b221345535179a19e34fc76d8add1da238ec6e78c8307f22fd46fa8c5123ba316c5fb8b7f16fa45e48c68121033631248c5884d134a) (ReplayFast.packedGroup 6 0x3fd2924d1eb237241ca923cdbb1cbe35bc5648ad31d2239d2922cd6b1b2a388c5be8ddb1541490e66c8fc8a47b2c6473590c51a6248f46cf4bed957a322c5f651bb96ae46ea892c533186639dc6109124a23339dc6648d61186611ac88c50ada15a422c79d524196a22c9c3d58f651c0a0c8c8288f0c9efb2c9c7498f7d212d476e47791daa47f3c6c2498f189e6f33e479b523d99f23d1c1c89080a29332b48a44eaf956e3aba91dcb21242d48e640a8e4ea46f32e474990970046392291ac58d21c9480e5928abb1916108c9018f98a4672c6c785503f963240fa918cd8d18d536466c88fce9c5f1b1471750f988d643e2917c1871c0548b668d905ea32b21947714ef59dea42325ecc7191e4d40fe65a8c8b1576274490e903f17b242347d480b90cba4654724894c9b2336446dd520b990e3e625bccb791d4a3dec6b58d951542482c6ed522b96ae2d9c21452239576488a914cb19218947fe8d08cb9212e3a4c8ff522794d6264c7e552259b3e371a77ecb51163a3bf2911c27d1e15462658d81212311426e6ed8aa0a35734b465a91aa95372c748ef503f9d52410481f8a9b1976426a910cd1320bd486e2b08c8715762c5c65d8fe12435487e6ed8aa0a413321c55d9208a43b0c8c8268daea437056c6d7521999fe3a846c09112a137393484d5217997636ba90acabb001e323c7f05213894646fa908cb1b120e483e251908ca41b32d458d89070946423473491bea417388c5be52098ac231ea74dc7491b02386c8c58e9b1f21481e7118b7ca4071dc455e9202a40b1dc46458abd0d1a2c6c7cc92039f4222dc7854f139f9a2fa47895201956e09f457551ff804646028fec4a322ed392e58d8f0d1b362c3c7255159910645647b54d899b4236228fcccaf23f136264288e6d1b1238c28fdc5cd1dc546ce5ae8b5b236547e64cf8ea2a3ef128c211912e98e32c6c63851e1963634fc29791e0a3eb15342db90a697bb2c6c69f815d0a5e380c71b88410eb62f728f9cd9f1b423d1e7fc8e571e8d3b7e79289c11ec12de636583f91bc247bc5bc8ba3174a2a846ed8edf1bce182a8f8cde70c15376e6ed8aa51b2547be8648dd31c6a379c3054edf9ade3b7c5678ac91c6a2de46e98ba11c01461660a807b0e993b7e8f48b7915aa38d46e990cca3d32e6c6ea911698ff3a448a58b9f173a31fa748cb99172e31fe6ed8aa09763190c3db8e95225531ce58c91d58ee228a48ea4f7996322634321900b1d2a475271ec2d91ab943368668d6ea2272a2473651cd96362acc09a858d1ea546fe58d8ab3237d45ee65883811ec146e68f190090ec62c5c74b4fef8ee2091c7cc91b79e160eec7924b3b99a6434a750ccff1d413d5e0958eac994f36cc82e500d992623248238fdf1faa403484f8b6b16ce2db46538ead0d16201417c8f5711fa264480a4f57a1463d5c59d8f2e9b7314cc6dc51eb96361a3455c8c93190a2cac65d91eb1c9a056c8048fd51d6a3f843b1898d1ea644ac7928835119246dc75651eb99762c6c3468ab91536321456491eb1ea61ed4848894d20123fbc4c6909aa36f2cf485151eb990a2b24381805d1fde410484d51e3962e32ec88e515799620e048ab4ea19d42434a840d0811d430c1c83e51d79b1641f27a3cc5f18a602f4857509b9e4a3d844e0909a9e833d0446c8f469b4b32c42ae8f60a2e323bc2ae9170a32732dc769916f1d0545c665b9171211930ce6b080231ced419660a867d1de13e167118f851f9d410e59e8b6d06221c34851904320c92bc62118a290ee22ad45668b1b15e24442895cab516363d4c78588351126322c6498b2b1fbe3ad48958ead22432db484f4c839592388c64151df8a9a00fc85351379126466a85dcc8f2255325e64b90ba9d37306460f8f88a1bf304486f50f7a1ee39d26f9cd911ce92df66b78f85a1ee36ea641cd911cbd2dfe1c38f98a317302c6028fc6a2570e1c7f04c71908231c2891cb1b2246262c05c8f5322563aa402e5125834a3842578cab515962c6c3b88af1224a3d4a862ccad21892bc66458c93156a2cac58d87711f423e647a98f0b16ce0e1c39e883511260d7c84f8fad20d20e82891cab3196a2c6c8468323209a3a548914af7982a417a8d7cc5105761cac7218e51199238cc6118c469d8306946b24e759b7631926edd1031b253ac68818eb0a1d3364487451799a5247b2638c2ef1df131de4098c76a1f7003c87d51e19c6e210477c51319c3641fa725c53b1df1479e5118dfc9b572d5485c517d90fa41fa86bcb55199d2b0e58b85b71d4543d665d8b23089a424a8caccbb21213c460608785029e3c4286fc15d0b3e3b8a8ccc42f0a3a393a64ecc9f193a3eb2636cccd1fc52f5e64f811902563ab45b68e4897bb3c3c5878f00a3932f246e38ca9197232b465a8e771b3e472462a511996ae3ee25d9c76314b6402c5d98eb49deb402c7d24bb39942425a6cec65d157a328c6508d9d1f492ede7028b271982402c8088f65212a3c3c64f891d162139ae65b908ca2b335f47714edb8f9e323475a4e2b93b225bc72751b393b225bc8c04e058a6607dc44d8e049ecb14cc59390971d2607dc7024bdb83ee226c72451c590ba4104791517599821dc45148f01131620d48ba4bd9963e32d474951e59caa061c04c91a6a3a7395434b8621234d3b0e68e8edc9b6b303c8c6cd152179)) (q (ReplayFast.packedGroup 6 0x42144088f6c97c715046848f26a3d30e245bc8dcf0c36371468f8ce123d22f8c5f08bdf174a2e8c81e8dd918022f1c6768ba517463342676c91f0be23cfc7188f6b19d233b466c8d2917623f0c814874920fe41f450f863f1f0d2ec67538c2f1c5246a482b8a2902c235b46168c2717623fcc701500da0ae28a46168c2720193fce4418ff3234137665f18bdf174a2e8c6ec8cd1123d40f67538b791b9e186c6e291e9185e38a48d49057145205846b68c2d184e2f8c5f08bdf17fe37640968d75207a1d9c7188f6b1a5219648898c2d184e29ac1b48e14a2272ec470180a323423fce63a8c55228e403658c91fe9f372f945ef8b8910912ec67538c2f1c52415c0b08dc917422e6c5d88b3b1cf2451c7648dd321ea441a59dd057145230b46138cb51ef92ec675f9057145235b46168c2717422e6c62a8dd7228e441c65b8f7ca3d3415c51491e899ab35bc5d08b9b2345415e7538c2f185a309c7278e28a1ff2d3466390fe9dfb243c77e51e99ce203b45f08bdf174a2e8c5d08b9b1f862a843b38ddb1c623dac6b78d290cb235648ce90cf154e451c8f48dd3220143a658e871721f9439e68b875722d637363a38f26a2ab2f148aa5027a04e38746e68dd89d6337947584e479ade34b46e38dba9bef38346fa861a9d572b4c56888251b4a326464391571d5543de6418e2321ed372e6b58d951542376c7118b7c9d4f0f9430d8b351d4e372c5bc8df717d237126fbcea71b962de46fb8e469d8b2e847388b9b22093a9653b8e719d7e39c2753cea71d4a3dec76290e721d12a965518a9f154a41ca807d24b1bc23794758900f20ae335482b900f2496378472f8dc71a5a37846f28eb10f922ec46f08de70c16397c6e38e351676315266ad0731d22335472f8de71b8e182c6968e5f1b8e38d459d8c54a36f35ac6ca909a976332c46f3860b1cbe371c5598c8719262c6c6c68e351c46374c6fe8e0118ca2cac3468bb11e4a275c40991b71fc23e6c63d8a5b07423e9c7a9909f106a2db458851b7990e32c43468bb11e4a275c76f8f6116562acc58d91b70ec6296c02e900d1d6946de5598c87236d415e8078de51d622c6c9258de11592163409a90571592403c6f2924b1bc2379c7f98de51d62321c2c691cd00ba41046d28de11bce182c71a8ac9178a1f2473a8dc718aa367c6d08cff04fe444c8108d8119a6434a7f9ce791d2243da82bd0731d2206fc87b8e751bce39e47118dc70c1637f471a8c551676209453c90570896190c7f68ff11fe63bfc74a895d0a162dd489b909ca0af369474f8c9922ae1ba474a90570a7e466a59dccff178a367c6d0827f222640846c08b3aa01f3794758924b1bc2403c927900f2496378472f8dc71a5a37846f3860b1cbe37947588ab3190e324c69c8b1b16f248646f28e90a433486465892511656320c3468e351ef631547528f5b19fe2f142388e071b662dda7adcf5b0d1a2cac6588ab3190e324c69c8b1b23821dc41238fa11ea63c2c79280c5106a23247d68b6d167a49328e0cd351d4a1a345958cb11566321c6498b1b1c8e14cc6dc861b23822cac6588c871a721d8c52d805d1faa3ad48208f611dbe3c9480680f5166a428a8e0d1e11ea6210441a8e37166a37145f48beb182a00a46fb8e292382383471f898d0f6e2c4475a8b6d1a92358468d851d24893d6e7cc8fe11f3631ec2998db914b61edc27d8fa70c3647847a98f0b1e4a031442088351eb638dc5888b4d169e3714709867d005238fa928d1f118c9493e8398e911cbe379c6e3860b19aa48646964cd58b7a2c6c8f88c650d1a3214745917b20820172926d09f2493428c82983a0a48b418485a4e3f9dbe3c9471f8d379a8e16d47984b77a2260ec475052199cbe371c71a924718a948d682f8568a01f37947588b1b24963784564858d026a403c6f28ac9249637846f392351bca3ac4643858d239a01748208da51bc2379c3058e3515922f143e48e751b8e486462a52359cf23a4487b500fa0e63a440df90f71cea379c73c8dc70c1638d462a92471962209453c900f08963fb47f98b4918ad403e74f8da519323cac374900f246a1e3c08752359d2a415c0218fab246a466c2058b010b9613440f98b772139491e5e292199b3e368413f9218a2074184066524b9bc2492c6f09103248e37846f38d371bc2379c3058d6f248a37846f3860b159238d46e987c9222d49167008e351ba534de73c8b7ca207379c30591831fa23f3c6f291031a6e4912925d24b1bc249246b7924d1ade37846f3860b23063354922524d9a5a371c6dd524b9f9e379c305918323e23f446f291031592431a66acac90f92363a924cde51d62492466a8e9118ca379c305924499ab37949248cbb19aa492c8e64cd5826a16346f28b1720e63a448f181b1037e43dc4a690091c463fcc3b1898d1bfa466c29f8e9e9e67338460a90369a6f2b2471a8dd320b6431a925c76320122c5c6d74f9d959a2b4c86ed0dd219934b66c68de71cf147c68f892459c0238d46e952479bc2491c6e392451ef632ec6968de51d62440c9248f9d1bca3ac49249103249648ea7ced0731d22478c0d890f71bce25348048e790c163fb47fa8bc5131a1d8c2de858d037e3bec7b08e9f1f3a34fc64c8c891a8e34dc76e82c71e5636846cf8cf7222640847038cd51e653cae4128f2aa49725348048763239a) (ReplayFast.packedGroup 6 0x355c1e68e149c8b468427186f71ea2451c51e90951c8a068c6e28b4d1e0930c67648a3506be40328f4d103174a2e8c5e1916d1f861d225eccba51746334257bcba519aa2a945d18d931541440e75f8ba52206375c66a8aa51746364c5504f9b964a47fa881cea7185e38a46168c27220639c47cd8e5b20ae05845d28ba317422e6c5508ec51bb62bdc5d18ba51542376c66a8dd31c6a182c72d8ec51642415c0b08bd917462e945508ddb19aa374c6848e5b1d8a47a46188c8120ae05847264bd99d9216dc8498cb5134a451a57bd23b2339440e8d08b172205394e13990849c8b14bc72251f9962e47e291ad2351e4d442e6e78de716f2415c467861b1a7e442c69f8d170e323c9c2b48e5312b62bda729d057119e394c6db510b9b8a2d346de8a610eb6313a59dcd17181a45028f4cea7185e46a48f48ea71ce233546e98c2f1c522e845cd86f7228e442c59d51e99106380a618cba517463f0c2b48f7f186230bc8f48bf91a2e2f628f4c82f0c923a1a7cdcea7185e38a46168c271f3646848f48d6d197638f42db8ba1173636242718ec89b13182c71a8dd3062e441a71ece7117422e6c65d8e3d1ba638d43058d89233a1b148ac8ec89b13396c82b81611d622c842a690a69c7b396c82b816119aa3ac4590854d214d35b675f8dd7174a33545528ba31b262a828acd05702c22c5c8fa51e9a3d2456482b8161162e424a8accebf174a2e8c6eb8cd5154a364c55051e99d7e47a47538c2d184e30bc7148f9b2342138c2db8ec90c1638d46e99158a3d3375c8ac4ec59d8a2e945d18dd998c62a828accba519aa2a945d18d9315413e6e75f8e5b1d8a2e945d18aa11bb6318c66a8dd71642440e65e905702c236ba72dcba51cb6374c66a8aa51746364c55052439a3e490a705c61b06d2382a806d057119e294c6cd4e5b9d4e396c6178e29235230b46138e350c1640347019103146a3b247cd84e32341440e7538c2f235240347018e350c16440c71491591a4a06d48a34f9b9d4e30bc8d486e51c0545667538c2f2352380c6db8b51163a415c4678a531e09440e7538c2f235240347019057119e440c8ac8ea71b9e38d43058f9b1d922de430d8b351b8a30541948b89185e46a48068e0317ca2f7c5d28ba30f5617248018294a2b345647538c2f1c5234940da9146a2b3294c6cd4ae18c820c2c74751cf919e2d3c8744f9b9d4e440c5bc8dcf0c362cd46e28c15065230bc8d4900d1c0638d43058de71bc2396c6a38e2920ae0e4c6168c270cfa3e6c06691cf2342147c5708c58a39f13a468b9060a2073a9c5bc8dcf0c362cd46e28c15065230bc8d4900d1c0638d43058e29185a309c6a786e5146a46847648d170cfa440a85cc13121712b860678e8f1fe71c5c7f9500d9d4e1f9c71a860b17462e947e185cd1efe2f4c6f38de107f230bc714900d186230bc4418ae11dc63dbc606847317f1440e8818f9a95c32b842a0913ca01b34a40da900d228d396e72d87e7239d48867de9220a39f473c7538c2d184e30bc6e78b791c52396c5e9861b166a37148ac91a120ae058463a8dd91492373c5bc8e5b17a6186c59a8dc522b247a469486591ad9376672d8c0d17a62f845ef8f6b0be2369c77183691bb145666068be117be15048ac4d6d9d4e30bc7149057072635b46e38c2d184e2e845cd91a1201a34b48a38dff1ba633248838cbf1c79444e682907ea39f2f845ef8ba5174635647e187671ed537267b48dfc9cb73a9c8f48c2f1b9e2de48d4861b1c06396c5c48b351b8a0ca46e48dff239e3a9c60a8c2f1c52415c4678c2d184e2f945ef8ba517463f0c55090290ece376c066911319aa21248dd8dd30cfa358471a8d650c160d4c7648a350f56366a8e7cdcf16f2396c59a861b1b8a0ca460a8b8917ca2f7c5d28ba30b92400c14a4dc9974a2e8c6f3860b1c6a374c66a8aa51b262a82710c6eb20fd444e5f08bdf1ab23daa72dcba51746396c7538bc72226353c61791a91c0600fc51a8e21163a47a47149057145230b46138de71b6e37fc8dd8d611aca372469481b5239e451a72dc60b1c6a374c66a8aa51b262a825dccbb90c3d37265d28ba31ba633545528d93154138867538e21185e46a47018e291b9235b45f08bdf1ab206d46928e79228e3b2462a80ed0dd6341c7b58e5b20fd34966168c271a49444e7538c2f2352380c5298b1d1c52415c4678dc9185a309c8898ea7185e46a47018a53163a415c4678be117be2e945d18d3f1b123a9c61791a91c062e945d18b511b6e182c71a8dd319aa2a946c98aa09b133c146ac8f6b19a217c2889cd9b036a36f45a88b4f1b6e358473c889b1ac938867538c2f2352380c8f48e2920ae0e4c46781611ada371c6e48e21185a309c5f08bdf17422e6c8d091131d4e30b46138c2f1c5246848d48e0323d22e945d18fc315421d9c6ed8cd51ba638d43058de71bfe39c482b839317422e6c37283291b122f845ef8d591ed536266af86592339444e5e386e518ea444c5a88b4f1b6e383c6b0860b1bfe359471a8cc91c5a0c2c3208dd318aa34fc7478f2f1abe441c68284ad197232cc76a8d891cf1408632083f11e09444e3729057119e30b46138a53163a43a47828ff39ac219046b24bb19646424a8f4cb3523d136ae0e28daa99db09fc62f4c01a10a0ec483e4dd99d7e2e945d18dd719aa2a946c98aa0a07b))) (q (q (ReplayFast.packedGroup 6 0x43148658df707f237846f3860b1c6a374c65a8b1f1d5221746b78b7d1c46363c5648e01173e2e7426b91691efe3b343b385cd1fe62de47bd816118a240347278b351b7243146fa8dc5219637dc1fc8de102b63f647ee894d17b644945b28e030a82345c60691bd1de22af469a8af71a8e1d5c72d8edc95ef34d46ac8af722be34fc9154ff3a12e2b8c5658ea910ba452465a8afb02c2432c0ad8cc1217e3f9c5b48ae49b1f2de48f6816118a2432c8628df707f237846f3860b1c6a374c82d8b351bea371465a8b1f201a3aa442e894d219a363c769890722a62e8c84787471ab22f6c8928e03153b0c5c5f150c598a240346128c2b1c9d442e8668aa497432e8465a8b1f02c23144754885d0a662e6c8068d6122162d948628a9f153a32d457d8161219641340ad8cc1120e0f147cf90bf1fe54316694908ca2170584628900d17422e6c2998d6121962a7c54e8cb5163e2bec754885d209a056c660908f2292241c85f8f9f19163f9c5b48ae497bf288c5ef4ff399163f9a806cb791c522fac5f98d259bea45ca5cdcc21184638447144ba1963e32d4754885d1a523a4a881cb5b16ba4602739cc0f030e2f4477150ff988e436c6fb4e5b8f9e32347214bef96f22fc45f78be71b8a3b1c6b38df4a29f2b3c56a914ea0f32f145f78bf108e63f3460781871ed943067268d9e95cb2c646998ae49fdf2acc7f74e679a66354c73350f996b643e290ecb1719764872821c893116e410a75ccb1d1aa63ae289acbc906b644d2891cab3224545f66828bcd22f934f67328d3c98ff2b6463f4ac5958a430264bcb91192d45165c89144981330245c390789a7730245c38d3aa0ef2cc483b4c499892186a6facdf50c35472671a91c8a3ab2c648ea4e718f2e39c259dc54116753cde5e18f36a2eb2c948ba524399c2490a5f1cd1717c53c4e60c8e5b1e2545c60ff9170a1fb2c7487e4ae18dca2b825d8c44d1761373e5948dce98e7184c63951f5962e47d28c4cab72311477e58e91dea1bf2f3c86f4d9d96ae3672561c54d158546b621191aca2a32f0c8a850c7997636ba6c3c76b1b0d452658c91489d432f2c750520b9566482a76dcabd1db536d63cb8db497472e8c863511f963e447a869cbcb21a52e8e5d18aa4a0e737948394e919bca3a425efd1ed0d8a20546148c2b17be2eec60682a91ede173449a8fcb1bc643fa5efd1ed1a121b1440a8c2918562f7c57b8e7317922cea87fc5ab1d0d2bde40a8221039a3dc461e8e8697bf205450885ab1ee231866d48e869baf3ddc6eb8c4aa347468c6b74c53971e2e44629514d974a44f430d914d17d231826dccb790a6636e46b0861b1c522fac6e24be197ca39d471a8c5497cb2b2471a8c551cbd43a65a790e896f32de48f6cd2923d9309e2cf9112985b2a246f18f26a0af0f247fb4c318c7e41f2705ccb9034a37ba6c9d0711f8d2e8e7e88acb15a239646ebcb9520b145b65e18cf922d9469623591a49d4b32e48475113947a444a8a7d0591b1d469e72a88150f2e469a738cd15181e4502753cb170a9a429a572cea910ba056c6608ae51eae423a6fbce5b1bed3a6e72d8e9a97bb2f7475351059ce24412706ce5b1c1a453c89e519d9ce24672763ce5b1d8d380e7018ea6a197432c7534fd39d4a3f4a5d3ce5b174d3e0672d8f809ffb396c7fe50599ce2416275fcebf1bad3e0e72d8f829f1b396c7c64f919cb63e427c7ce5b1f1d3f3672d8fcc98973a946254fc59cb63f125d2ce5b1c1939667528e589c5338a47534cd58ac210a2917cea718a248bc72751799d4e38a47688e0323a6311a72dd1791cb5435e54590d69cb7396c3058e351ba633545d28aa51746364c5504c73956632dc6394ec58a6a3e1a617c67d20bd396e72d8c2f1d8945ae68f916a9b9b386c6e651a98c0a0f5478d4c2f96362e945d19029185d373e559835f1e1530be7538c2f1b9e2de48d48e0b1c0630c471490570c3630b46138be517c22f7c066823f15ee3b2487f8ea715ee3b2411f8913185e46a47058e03186234a46f391031cb638a482b8771185a309c5f08bdf17422e6c0cd8d251ed621442718f51234233fc3728ea7185e38a46168c2717c22f7c8068ff32342138c8858f6aa1ff36dc4a78f6b177e138c69a867d234243fc6e24d25956e29848c48c4e95ef3a9c13d8a89185e46a47058e031a522bdc6e991031c52415c3b88a3506be40346929147179633fc73690c51f362adc7854f9b9aa2379c5f28be11b6e12ac3ad8c4f111e3b2a862ca3506be415c46787711b7a2c3c7854ff3985a309c7f94e0b9d4e30c46948af71ba6440c6178dcf16f238a482b8a29185a309c5e78e0b218a373c5bc91031c162f3c6188d2919fe3e6c54489351cda47a45ec8ec9144620447b751e99cde36da862d14723fe3e6c11f8935218a2f845ef8a2309c63daa862cec917b236dc8cacc1123292f6613e90570ee22adc7854f9b974a2e8c8144c319d4e34a457b8dd3185e38a482b8a29185a309c6188a4911063e6c8a34c319d4e356461791a91c0630c47538c2f2352380c5948d2915ee374c8818e2920ae28a46168c2717b2353c37291a11a0e1bdc8a390c523d232025eccea7185e373c5bc91a91c062ca46ac8d2915ee374c6f391031cb638a482b88cf1452186c6168c2717422e6c806819b016236dc6278bd9024a0c4c7228c2d184e) (ReplayFast.packedGroup 6 0x31d46ae8f6509f245b480e91491b3d48e63cb92389aa7354c628900d013248ba5bbd0c516ed45ce8f68b9f173a3b325f9cb7917e62fac8b94b7798a2432c6fb51018f9226946c48be12476441a7b2cc551b7635bc7b28e911ce92e8e82d8fd11f9e2e8c84d91009eb731a4928cfd11d2148665658ad11f71493e8f68de9173e2e746684de9a3da3afc612914b17c237dc6f4860aa13b06d4270846716ea371c5b091471ba6452c84e8de11c260fe284ed1ed1a592c8e6118c21184a1c646928e551aca2dc444d8b23036a47b46128d25226e0fe46f08d2d1b8e2dd6270846722112c8e38c8c251a4a44dc1fc8de118a2233c47f8d4f16461c646128d251842308c72a8d6518a2233c5a88d4f1d721c646128d251846066c5ba8c2116c2359c7098d65184a3144467913d11421c6471e8c4716a2190487e4b7587f22dd289bcd67166a3b1a5bacde122b2182c71a8dd30f9221346c45159a3da379a6c4d1a31d612c8e8f68b511a5a31ac5918dbd0336391c7584d678e562d6c5ae8d67184630a48c04e3d9c0631246b38ba49adb2e745cb8dd59baa468a7b3c733033230247b34e15a3da388c5be91b69a4b34945bc4e4596c62f666288e4f20193d5e701900918913d9662a8be51b762e7c5ce8d6f243d36e68f6874907223f1c72b8b8518a63f0a7dcd0cd1d223194700915f973e2e7490f512f89c2119c897500996b230945f98d68a1bb433484d8e91225d45ce62491729fe734a48f6816118a23fcc299900d21ba3aa442e8e0b1cee432c8628df707f237846f3860b1c6a40248af8ed31f3e3ee47028e0315ee35645b18e4f1a2a2c647498db923da40240b08c51201a43745b18e4f1f7238147018c0f218a432c6ac85331d5221747058e771a2a37dc1fc8de11bce182c3a385691c3642f416791c91ce936e679383171f512b962338eb0a01347b40b0853318a2403486e8ea910ba382c73b8fb91c0a380c57b8b631c9e303c86290cb1ab2345408c8b191bee0fe46f08de70c1638d46e9905b1fe6402456e8d291d2639ac6548ca115ca2ad47d28d49231a15a479383171fa2426c8834ae5a3da058457b8c51219643146fb83f91bc2379c3058e351ba637345cf8b9d126e376e6e9905b1fa2376c5504fb9a1ba3aa442e8119163234a484a4dcd95ba2f948d191071d620c5c6e6917ca1bb058462890cb1fe64034754885d129a384472490dd1f722b945b391491b72058462890cb129a39245728b6d16ce2c648068ea910ba056c6608f651d5221740b090cb129a39245728b671a52463a7b2d15f15ce2ba484a8f65193e3d5a6dcce0302c22bdc6dc51e99b7635bc7585099981a42627d4cdd320b62e8a572cfb921ba058462890cb129a39248068e111fe63aa442e8d2924522b940b08c51201a3aa442e901b1c0a2d3c7d48f6495cb380c6dc8af796f243146288df50a822cd46e24db9a3da2de416d816118a2432c8628df707f237846f3860b1c6a3e7c6fa8db916f2058462890c51bea303459a8dc49b732cd46e28db90e8e369c1548f9a96d33f447584db9a3da345c16d8c51219643146fb83f91bc2379c3058a9d1e523f3c0918ba1a44a36ea7cdcbc91ed93ee658c816118a2432c4a68e49201a3aa442e85332036056c66091251cee452465c8cc5246e2b148478aed22be2b8c5738fe7161a3ee28afd1ed02c2314486590c51bee0fe46f08de70c1638d46e98bdb129a442c7fa4fa999463ee2579d09b1d22442284cc54117c636a47b64f9f9a12341c7e78c551b7543768f6816118a2432c4a68e49218a2f6c6fb83f91bc241343218ea910ba402465b90dd1f3e32945b28b6b212e42645838fa51bce182c71a8dd322163fd45798f609f3f0584865894d1c923e7c6428cb71d5221740ad894d198248a48678ac516ce3f9c5858fa89f3f47b40b08bdb18a2432c8628df707f23784754885d209a3b4c7cf50dda3da05845ed8c51219643146fb83f91bc2413447789d11f3f3e7c86e8aa4a2172b448854d8f9926321c7f34ff382c23fcc5edd1ed18a2432c8628df707f237847ce8de49fe72de48f6816118a2432c8628df707f237846f3860b1c6a374c82d8b351bea371465a8b1f201a3aa442e8533129a3fcc5cd8e0b1d2637bc73b8d5917b6380c6c78add084627448af91a31fa245a42b48a9ca2bf426c758915f220d363e8f68b7902c231444a690cb1d52217465a90c51bea3fcc5cd8def17b6380c6ac8533201a382c73b8b1f1d2637dc1fc8de11bce182c71a8dd320b62cd46e28d8f154a3a4484d8ff523ee3b4c758915f17453fce5bc91ed02c2431462890cb1bee0fe46f08de70c1638d46e9905b166a37d46e28cb5163e4034754885d209a25347f98aa51f362de48f68ba11fe6426c8db8f7b1d2241cc552816118a240347278b351b7243148658df707f237846f3860b1c6a374c6fa8dc520360fcc4a68b691ab22f6c8928b651c06345c606854115ee441c5ef8a9d1bfa1d1c2db88751b4e418c8de8d351e0e34fc1028f710fb638da5b4cff3154a058459a8db9196a2c7c57d90cb1d5221740ad8cc1212e452457190bf1fce2da45724f9b9f3e484476989071d622e8c8478d5917b64494701915f9a120c5c5e987e71675426e5cf8b9d21352bde65a8afb1d5221740ad8cc113a2321491490bf1fcd3fce8f6816118a240347278b351b72)) (q (ReplayFast.packedGroup 6 0x37848e58e0f1ef631446f3860b1c6a374c90c905b1eee43148068bdb0a6649546e58ff123563ee473a84a323260c8c74a9213233634f41af82ef1c0638dc7159135061a36cc8e4911d1eca48dc8f68d391b96314492a8ff116ee0fe46f08de70c1638d46e991ab1f72128c58c92192396383c73a919306463a548cd835f1c063dec1778e37201a38ac89a830d1b66400449a8de317b6416c7bb92131a7a14cc8e4911d1eca448c5e48c51201a38ac8628af71a0e41fc6698a9d1a49448e59f8dc6a46f0da4692511d96323fcc88e5193a3da128c5bb83f91bc2379c3058c51201a14cc908918f1c0a30c4701830d1b6647228d5d1ed18a22ddc1fc8de11bce182c71a8dd3243249546e58ff11632472c7bd900d156a108c8d591091b8e464c9148d9f246e448c7b290bb14b631c47858f531b9e38dc69f898b1c06199c84a8e2b224a2bdc79b5237a3da31445bb83f91bc2379c3059255235644246e38dcb1fe2108c71a8dd324322c648c992291b3e2ad48e58e0f20b63ddc862900d17b6432c2998d3d0b7a3d4c381876314b648dc5eb89d116bd2f5e73b8ba319fa2f5c6ac8e051c060c5c5e488651676349285dcc8b08462ad4628900d1fbe42ec8958eb517ae2d9c8cb909e97af296c3818b191982432c84b909517ae2eca8c9d1ed06463a542788ab516ee0fe46f08de70c1638d46e9905b1eee2f6c8c951aba3da49546e58ff108462ad458c8b7707f237848e58e0f1bce182c71a8dd32432416c7bb8bdb22d2173461891ab064613c474a9192a35747b46288b7707f237846f3860b22be35bc6dd8dc72452367c8b48749163238d480685332356425c7b291c922da380c6a79028a32744ac7a985bd1a7930c6628900d1ab244947028e03179230444328af71dc53fc68f68b7707f237846f3860b1c6a374c82d8f771d6236246b69257973e318c5504dcb98a2372c7018a3524ae31446e58e03146a40347028b19064641447f88b4f14a63c127f8d1ed16f231445bb83f91bc2379c3058e351fe2495473a91cb1b96380c58c900d1c0a28d4191905110ba41240aa90c51bea383c5c48bc71fe6432c2998d611c920fc47828b4d1b8a30c48f68b7707f237846f3860b1c6a374c82d8ae1085a19647ad4c319cee30c462a8cb51585495e69490289fe347b45bc8c511b96380c58c900d1c0a28d4191905124a620b442e904902aa3fc480e90c51bea35345bb83f91bc2472c7078b89178e348c7f98de70c1638d486585331592495c6b08e49182e127c08c83f11e0a2d346e2919315863d946188e7715c20c2c00f8ef71a962cbc0ba4c319a36127c60b8d0d04ca341c535918d21621d246188f32a32747b468d8c5116ee0fe46f08de70c1638d46e9900d0a6632a465a8cb719723d9473b826514d642cc9268dcca4af0c8c8288c51201a381458c8b4f14a63c12814d1ed18a240347028b1919822ddc1fc8de11bce182c71a8dd30a66425c8c790951946327c7dc812b034604645cd8d61169e3c144e98fe315d23ab26e5d1ed0a66314480691cb1a7249546e58da7061a49342e68fbd1afe31bc5bb83f91bc2379c3058db3239240a46b08e0f19823dec71a8dd324ae35242c58edd199a34a432c9107102632248c98f251f72112c4c687b71d6a402c5859229158a3f9a92bd1ed16f231448068e2b239634e46e58da7061a17347de8fbf1afe14cc6378b7707f237846f3860b1b6647248148e4f055235846e385f1044235ec49a90251c1e1b5c6088b89218a37d43a685c91a6a34ec057892d1ed63d8c6a39257230a1d5c6e28e77224a331c5a9883b1c7e3d2292bcd4723963dec5bb83f91dba343c6668be717fe42ac442922e9c7f3c0c3b6502996ee0fe46f08e0f0dae30445c48c51201a38ac24f90b10e9a346c68e8d0e9b9746f48e5d1ed1ad63654903921ea37b1f9c628900d1c562f1c5bb83f91bc2431470791bd171230447278ee31ee6343424f87151a4a3ccc5fe90b0a4ab47b45bb83f91bc2379c3058e351ba6416c7bb8b99172e2a8492a91ed0a6631445cc8b971f861d248068e911ade36ec5bb83f91bc2379c30591cb1c06472458c8e351ba62b747dc89071dde2bdc892908f06463a546e58e0f1ef640a449a8e3f05de38dc7159134a4ab119c63151cba3da31445bb83f91bc2379c3058e351ba62b747dc8b9915422e5c82d8f77201a38142338c630946472c1af8e3ea4a7294c6cd4e3fa3da2ddc1fc8de11bce182c71a8dd315ba3ee409a84a31df53bbe8f68b7707f237846e58e0f17162e645cb90291a1621945e48c11126a43146288eef0e2a34946708f86967f2de48f68c5116ee0fe46f08de70c1638d4299900d1cee3fcc63a8f65197244946c68e231ba648648628df5166a37146d9916d1b3e00d41e2846122920554278885d203a402c7f68fdf2092315c75e8c9b193248bc79783d5167e1b946fe8e03249a3f548f68b7707f23784707867d02ba351c5e18c151ef6379c3058e351ba638fc1548eef0b9a24d482f8e071a3e470472e4e3fa3da31445bb83f91bc2379c3058e351ba6468c6a3900d17b6432c7278e1116c2346c77b8dc115ea1bac51e8ff51d62441c55a84231f4a025c16c909e9fab2e645cb9002a49b47b45cf8b9d2005470676e8a3d05b2441a917d1ed0a6631448068e7716ee0fe46f08de70c1638d47f991251972) (q (ReplayFast.packedGroup 6 0xfe46f091cb1c1e305c5c589a523e22f145ea8eef1bce182c71a8dd321961d2470d9169001a468c8078b891f8e2e1429a8f81210a2e345c88c351f1148f65bb83f91bc2472c7078c51201a431491e91ed1a9e472c6288b7707f237846f3860b1c6a403486285331e3a3d9467f91bd1c0628d43728dfd1cee3bd48aa8739185e349291ece4f247a346c692523d98a2431469291ed16ee0fe46f091cb1c1e305c6a78b8b134a47c47778c511bce182c71a8dd3201a432c299923d1eca30c47018a350dca37f473b90650cfa30bc0f2905d0e9249348d58f3ca37b30446a98e609e3b353c628900d0a6600fc7018c111aa63984681820f1ced3cf68d1900e986333fc60b8c21178a354c61891d7210948f65bb83f91bc2314401f85b71c06385c6fe4c3198a2403472790c5001a30c468d8d24a3af20441d891d71ed93bd6628900d0d2e18847274c2f982a345c6174f51a18a31445358d249863354c6088bc517aa43146288da71eda3b8c38a8d251e6602448314e61978a0aa48aa8e611ed9495639c8d991aef2e345c88fc897833fb465990cb006a11847978c9b198a311472450d3969a331c7828f2f2092024a5cad033205608743a686651a752e2e8f68b7707f237846f3860b1c6a2e2c7b28eef1d22391c5ca91cb1c1e432c35f80d524952e2e8f68b7707f237847778e911c8e2f145cc8b971d9a1adc1c88f7f2396383c5c58d0b21a6337c8628c510c7e35dc5e050d39d421afc86980d519a535de60a8d249ddf47b45bb83f91bc2379c3058e351dde3d946bb874924aa2e645cb8fc2a4ab47b45bb83f91bc2472c6f3860b1c6a3bbc7b28d771c3604943a4916924aa37f46998c310dd628f47a84c31a3da2ddc1fc8de12396383c6288de70c1638d47778f651aee36cc1868c3108e21d248b492551bfa372c58c8f7b1ba640342998ef523da2ddc1fc8de12396383c6288de70c1638d47778f651aee36cc1868c310e9231bc6e38d81002611c470d888b0722395c8b48d7f1f7e2f0c92a8dfd16323dec6e9900d0a6613dc5c48eed1a522e0c2c984ab015e3ff471b8d3b172248f48f68b8f171a2ddc1fc8de11bce182c628900d0a6634146298f3d1b3e351c3628a4d127a32b48a48e771d9e3b7442e8cc90f8a412478e523da20e48f48de832310ba380c82890490eb6357c5bb83f91bc237f462890c509c639746924d5f9cee1b947828d5f162a3b741638932a47b349c91e4ef59fe2448c77a91ed22462ddc1fc8de12396383c6288de70c1638d47778f651aee36cc1868c3108e249546fe8dcb1ef6403429990cf064621748288e9520822f748e091ed16ee0fe46f091cb1c1e379c3058e351dde3d946bb8db3061a30c489190cf1ef649546fe885d2082449c6e58b7707f2378470790c518a20b1c9178d24a24f3b7416c8c89224d470673b91c1218a314464491271a8e397469251c19dba0b1c2ed8f349deb441c77a8edd23822cfc6a386c51cee32e4664909710ba41246ae4b3fa18a314472e8d24a3832ddc1fc8de12396383c92a894f1bf9464e8f6912316322ddc1fc8de11bce182c71a8dd3202e4074780918f156a3ee277ac2c7127a253c79a522f982a347c82e51f1a3da2ddc1fc8de11bce182c71a8dd320b6441c7e8915e9ddf3fcc6d64d77a3da472c5bb83f91bc249546fe8e0f1bce182c71a8dd320b63ddc6e5916d1aee2e645cb8add172a3a447778aa11f863dfc7dc8c7102aa21745478dc71fda41048d58d9f18c6448c8f88a3d1d563f42777d1ed18a240347778e031c0a3a446b78dbb1b8e2ddc1fc8de11bce182c71a8dd315ba3ee44838b99172e3f0c3a48b192292423c6cf8cb522da3d926bbd1ed16ee0fe46f091cb1c1e35dc1868c3124aa37f46e5916d1bce182c71a8dd3245e2e7c5ce8adf22be45a47bf8fb91ade2a3c6dd91ab1b8e3fc46cf8cad078a452419184f123da2de474a8ab52246472c5bb83f91bc249546fe8b191982383c6288de70c1638d46e9921920b63ddc8628df5201a2f6c2998f53106a16f469e8c93191631ec7568ef5167a2db46e291931ac148be8f68c711b8e35dc8e58b7707f2378492a8dfd1b962f0c7078f7b18a2379c3058e351ba6403486285331a4a305433e905d195633ac68b8d1f245e41fc8e08e76a3e3372c5e190c518a241fc67590651a49464e68d90649aef2ddc1fc8de12396383c92a8dfd1b9635dc8d59003224647b45bb83f91bc2472c70792551bfa31448628d250cfa372c6bb91ab200649348b68bc316323dec6f3860b23262ad45648e5f23e2371c6cf8b3f195a48a46838d171ef20c8c83f90651d2a28f406f91e11ea63f3c4208c851dbe3c9471b8d371d9d464e8f68b7707f237848e58e0f24aa37f46e58d772356400c628924d22da2f0c6f3860b1c6a374c90c905b1f72464c8f68b19120e31448068e05212a0c8c74a81551fd6294c5bb83f91bc2379c3058e351ba6416c7bb8bdb026a484c8728d3d16020f240f951939c063bbc8848dc72326367c59f815510ba341c7f6904120fe3aac51e8f5a9fab47b47ea4c719b7644246b78e90a177371c8845123a3da2ddc1fc8de11bce182c71a8dd30946466e2118fb8a3572f0c27b86eb17123bb42c98da2a00747b49268b7707f237846f3860b1c6a374c7588d891ada2e648014dcba18a31440148d24a4ab47b458c8b7707f2) (ReplayFast.packedGroup 6 0x1db45b78cc9198e3b745bc830b06d23a3c6ac8ff50b9a3b8c69f876b235238da5b7cf4916de3c7a91ecd3718a2399c7018b7707f237846f3860b1c6a48f479e8c5117363bbc5bb83f9218a37d480b8b790616346c7478f1f1ab232946648fbb1dba3dec70a4f3d82b642947b24fbb973617846078b7707f237846f3860b1c6a23ac8598fbb22ba3d940d888751e7a47d27ddceef157615847f0523d96ee0fe46f08de70c1638d44a8904d15863d9269bcc511cce380c69b842d16ee0fe46f08de70c1638d4869923d1f76371c62a8d2d1fe62b0a69bc4ad085a2ddc1fc8de11bce182c71a8dd3174634765e78cdf18a240347158c0f1a0a34747bd8dcb940624dc87b4d1d9a1a2ddc1fc8edd1a3a23ac66c90b1216642d467a8b91126e280c5d39101970a2e0481b4fbb926e280c884523d9a722ddc1fc8de11bce3f3c6c88dbb247a39e2869c42d15c53fd668e88eb21792b8e5bb83f91bc2379c3058e351ba62b8a808cb7707f237846f3860b1c6a374c4d28ba29e2f3bbc5bb83f91bc2379c3058e351ba606d469487c9109a488c6c44e6798a22e6c777900d0a662d441f88e6717ba39dc3208f050126412478b8b9b1dde2d44733901118a22e6c299900d17ba39dc8628df51dde2d441f886411e0a024c8248ea91cce2ddc1fc8de11bce182c71a8dd31fea2b2418590d31e5e2de46558cc918263b7447589c31f7634b48cc90b5036a21348308dcb22013eee6e38dbb1cbe35bc8af4ff598a22e6c299900d17ba39dc6a68eef16a20fc43208f050d222ddc1fc8de11bce182c71a8dd317b6432c8858ff513d20c2c7dd50119ef631343e4884d21ed3c5e5708aa59dde2d445cd83f10c823c1430b869116ee0fe46f08de7154a2ddc1fc8de1167e37f48e54aa5989a39e47238dfd154a10b475886591b212cfe5bb83f91bc2379c3058e351ba610b4571c9a50f9221348835017998e07147814aa59dde1eac5529017156e39ec839856115c53eee69c8b9b0c823bbc5a88f0501264124823904120a23a3c7978eb71f76332420c8af515de3d847aa4bdd84ca2f745cd8eef16a2399c8078b3f1a2a2ddc1fc8de11bce182c71a8dd320b63ddc5ed8f1717ba2e6c7778b511cce30c468a90111a0e37142718f26a0232ddc1fc8de11bce182c71a8f649e2f3de47a891e11e4e3ca46a388191e2e385490c8f7b1bfa34f476787ab0a163ae48088f1a9e2f34547a891e11e4e351c5cd8eef16a22ddc1fc8de1239637f43d585611d72024c8228f16a3c33d443a3902d1c362ddc1fc8de118de371c6968bcb20fe06d46694f7996ee0fe46f08de70c1638d47b2500f96ee0fe46f08d031a0e34b46354dc59a0e2ddc1fc8de10e8e001c70d8e4118de371c6968bcb1d420ec48424c31a18a31446184b3f97363bbc5a88e6717ba2ddc1fc8de1167e3d446358dc51a592cfe5ee826517363bbc5a88e67167e2ddc1fc8de11a5a0c5c8074b3f9b8e36ec6b78af29b8b2ddc1fc8de11bce182c71a8c551d192b8e80b8eef15762f6c86592011b9e3fd4571901e9d1b349c2e78e8ca01f342468a8f27000e39043a38e1b16ee0fe46f08de70c162f142e790850d7e0ec483e8be09ccf046473351eda3da403a7ced1ed1f393aae8f68eaaa1ef47b487b4e47a3da391a696d1ed1a59492e8f6924aa44f47b49135207a3da481a8f7d1ed23dd320e8f68c829f0b47b47c25169a3da45a26a0d1ed172635028aed1ed22b9454e8f691529d9b47b47664db7a3da36da6f3d1ed1bcd3f2e8f68fcaa07347b481c4bf9a3da2fe27bfd1ed1efd2de66e28b7899a347b46684ec9a3da3b227e1d1ed1f8547068f68b33165a43446db4e23a3da388a626d1ed189931f663e8b7897bb47b46288eef16a22e6c1f88bdd1b7a40347828e0503362ddc1fc8de1238234b472391279b8e457c63851c18f9206d47f84bdd81263aa48495251a4a247c272ecc172179466662891992019357e64b8fc8a35716dc78e4c318e32349277ad0c518a2228469251bd996a3a8a7c4c5cd2271392642e904902aa432c65c8e8f1e9233141858e48a47b47b45bb83f91bc2379c3058e3518aa48f478e5011a022015279ed01b1f6542764e1905e97432e847e7522d982e19f4916523998a248e4806523da3da2ddc1fc8de11bce182c71a8dc718aa36342db8dfd1c453c767f98cb521252e2e132918ca27f2b7c211913f0cb23ac2777d1ed16ee0fe46f08eef17163c746968e4723d7371c837d15f22113c768f68c51201a3c747278529171626948f88bc51dde2ddc1fc8de12396383c6f3860b1c6a374c865906f134a06d48f5506f9eca33fc736873922d2468c0da900e9e3b47b45bb83f91bc226946f3860b1c6a3c747b281b523d546e665d8b17212549566709254a3d747b45c591f11dde2ddc1fc8de12396383c6f3860b1c6a374c90c905b1eee2f6c8658ff124962b7c7dc91eb237234f278ed1ed16ee0fe46f091cb1c1e305c5c589a523e22f145ea8eef18a2379c3058e351ba643148658cdf19fe3c746928d1b20de431462891cb171626948f8923d1a4a2ddc1fc8de117363bbc806853306d23d446e58e031cee37f41858641085a3a3c4a8905124a60d7c84e8ff0a0df41f48b6907f0c7e41bc5c08b891e7a47b45ce91691efe27ec8328cd2a0df3ccc7c39061228a01ec8378f889e3b47b467f8cdf16ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dec7a88fa7209e37f451a92530c2e4074628900d24822ddc1fc8de11bce182c71a8dd3243246a47778bdb219619747f28d29231d49067f18ca31a524902801cd6117ba32dc8018ba2a02716c484a525196ee0fe46f08de70c1638d46e9905b24a12a967a88d07225a400e5728747000e386c8be9002a4a7314480692531dde2d4458c8b7707f237848628df50a662a946a7803f0dca39dc59a8a5316f23c3c68b819b1b963e946fe8e23240e36347588dc716e9413e84c8fa4976f32d401f90a49f4f2f6c6288b7707f237846f3860b1c6a374c82d8f77243234f458c900d1dde2adc0cd91230b7a3e9c5a88bb69f4f1d8c780509996ee0fe4628900d1dde14cc6558d191a2a3b746b0846b1fc547c65bb83f91bc23e946fe8e23240e36347588dc716e93e96683912d09c63c9c3a380071c36400c3758bcd20fd372e5bb83f91bc2379c3058e3518aa36ec6b78b751d612a967778b511632294c78251a989e2314480691a91c0638145528d29231d2a965bb83f91bc2379c3058e351ba62a9486e512d98a2403416d82651c9d2b9618b90c518a23c9c68b8d24a35346a491c8af716ee0fe46f08de70c1638d46e98aa515ca241c86e4ae595ca32d42788b191a5242328d4cb7707f237846f3860b1c6a374c55284f116323e8c48390dc97432ddc1fc8de11bce182c6848cfd17412b965bb83f91bc2379c3058e351ba62a942788ae51da64372572cb7707f237846f3860b1c6a374c5528ae5120e4372572cae5235243146288d29154a296c2788b1916ee0fe46f08de70c1638d48468fa3195245dc8968c55179e434c6924b1189c63c9a8bbc3171dde2adc628900d22ee34fc13e8b1116ee0fe46f08bdf1bfa372a588ce4f179239c2572caa516ee0fe46f08de70c1638d46e9905b1eb546a65bb83f91bc2379c3058e351ba62a9482d91a918d23f44572519788ce3ac28d4d1a915be2ddc1fc8de11bce182c71a8dd31bb719645018d88a3532ddc1fc8de11bce182c71a8dd3219a43ac32c8eb09f47314480685331cee44947524aa589e23fcc6288b7707f237846f3860b1c6a374c862900d154a35648928e051c062bdc7d1922913a2108c6928d171c9a3e7c8d48dcd153a2e7c5ce8dda9f472a9458c8fa318a2403455291251c0a465c6ab862509e22c647f98eef196a34a4749908d1d762d5c32e909115f63bbc55e8acb163233045bb83f91bc2379c3058e351ba6416c7bb8bdb036228b469e8b1119163e927d1cd2918a240348928e051c0635647d18ca9196e40527d1cc51201a44947028e03218a465c6ab8d591dde2b7431287b709e233045bb83f91bc2379c3058e351d26384475d8b570cba2d947b28d07179e3e8c64291f1062e0aa484c8d249f4731447778abd15ee43146fa8fa31f4e3e94562904f202632545bc8d17181a48f45bb83f91bc2379c3058e351ba6351c18b8e7d174548f659d92351a7e219469a8428a353303468b8af70e8e15a46d38bc91dc6288c43291a8a02b31445bb83f91bc2379c3058e351ba643145d18f65179e3494869c31715ee345c5f18b3b0e8e15a451188651b4e46a278ecd09062e43146288bd30fce2cec6924aa589e234a46cecb1918a240347778533212e42546ce811917363582929cc51201a3bbc3d58a351c0a494a68ecd0722a13cb66819154a35331448068e2b181a3e6c91082a91fea393a59fcc51201a38ac5bb83f91bc2379c3058e351ba61f9c7b98da70be23dac26b865908ce441a663cb1f1b5d3b0e1b48bcf1dc534de1ea8eef18a234dc18585e107aa2ddc1fc8de11bce182c71a8dd320b63ddc5ed92191d8634f482b81551c16449c59f8cc69a6f380c5a890210126412469b8ae0998f0f5472285e106162f6c5bb83f91bc2379c3058e351ba6486482d8f771d8634f482b81551c16449c4a68c751eca331c65f8ae29d87391460783d51dde2ddc1fc8de11bce182c71a8abb0ac23b0c8d48f2d1eca331c6508b9b07aa2ddc1fc8de11bce182c71a8dd324323bbc82d8f7717b6101c4a885e10616415c69e8abb0ac231ea810cb1d20413b0e8e58f7b16ee0fe42568ec31a3946a672290c518a237d459a8b791a36304c8d48d371a3a380a69bce4507aa34e47778b51163a34dc65c8aa49a3b31442568b7707f2472c7bd8edd11d610b41ea8de11bce182c71a8dd3201a38ac85890b322a649348838c711a3a371c7b28d8d162e3c748698e78a35339146288eef0ac22aec1ea8b7707f237846f3860b1c6a3cf47968ae11c06449c7b28cc7197e2b8a663cb9b07aa3cf48938b7707f237846f3860b1c6a374c90c8eef20b63ddc5ed85e10616331c203895120ae34f49048ae2998f2e6c1ea8f3d224e331c694830b0bc22ddc1fc8de11bce182c71a8dd32432416c7bb8bdb23522dbc69e8ca510ea0f2480a8ae3131a3c9282bc87520ad405e5aa90169e5b2c5c65e909302b641347f08951194a2dba69bcd3717362ddc1fc8de11bce182c71a8dd320b63ddc5ed92190bc20c2c7968c511cce380c69b923d198e2e6c8d4895109f23a5480e8e0b1e2e449a796cd3d10ea0f247968fb31fee217480c84071c162dbc8938ca5202234a47924f3d9aae31448068e0b224a3922893cb7707f237846968e47224d46a6777856115762e6c5b78ca51fc1331e8e58f7b18a22ddc1fc8bcf181e2e6c8628df506aa) (ReplayFast.packedGroup 6 0x38d46e9905b1eee3bbc70a8d3d1ef63fac8e48ff31fd6314470a8f7b17b6442c5bb83f91bc2379c3058e351ba6416c7bb8d3d24a6380c57b923923524034777853309c6288c5ef8a2309c63fcc7f58af7179239c25efce4f1ac22f7c5ab8ba32132478c7938f650e8e369c92051c99bfa47245cd8c0f1a2a40748b7830118a2494c7018adf16ee0fe46f08de70c1638d46e98d3f0ed61f9c71b8d8912ba464c1e58f10a2df411c6c48bd31ce2351c18b8ba31da645bc8ed51c99fe63fac6288e151ef62b7c63892531c062bdc91c91a91fba2ddc1fc8de11bce182c71a8dd3201a3bbc2998e4f1ac22d5c84c91a51e4e41043a38d3f0fce386c8a98d8923922adc9088e6923f9411e4838b19156e09f425191fd1cd242528d2ce151ef62ddc1fc8de11bce182c71a8dd31dde351c18b875717463b7464491a4a0832bdc91c8f270e8e369c1548f6e9fd72f6c8858b7707f237846f3860b1c6a374c82d8f771a7a34246838ba323c63d9280ed153059e42c2885cb7707f237846f3860b1c6a374c565910a9f4714cc628900d1cee32e49298e0323522c645bb83f91bc2379c3058e351ba6416c7bb8eef17b6432c7d181550646217480e8feb1d2a410482390491ee22c0c5ab8fe91a6e046480185e106163bdc6a58af90a6631448068eef16ae35842118edb20a12be67f2841915f207cc5a183c91e7a3cbc69e8cc9239a3d526a5cd4b0a6631448068eef16ae35848d490cb1fd2178408c8b0324a6380c58c8b7707f237846f3860b1c6a374c82d8f7717b63fc48d490cb1fd20c2c2f081191a6e32e458c841915ea2be457781f316863cf47978eb719923d847aa4ff19fca2b747f8853318a240347778b571ac243146fa8b5516f2346c58791a919163edc0858fe09f6f322c56e91a916ee0fe47db8eb5093e23ac63d910d1c46481c87b8d8d1b8e44fa7f8ce151a7a3d947f88f7b079231f43f381f3203e34844fa85cd044238dc7df8d7b0cce2eea7b8cfa306463a5480e853318a2403473b90c51bea494c70191a916322ddc1fc8de11bce182c71a8dd320b63bbc8658f7115be43cc564885d208232e4628900d24a6380c71591a91fbe2ddc1fc8de11bce182c71a8dd320b63ddc5ed8b591c8a34dc60790031fda428479191a9242a3bba791ce151a7a3d946fe8bcf1dea288c771830d1b663f548898c6911de06fc64482d91e453fb669b890715be05547f6901d0646314480692531c0638ac8d48fd91fae2ddc1fc8de11bce182c71a8dd320b63ddc7778bdb223217841858ef70f0a2bd45778df920263cdc55d90551d2a098c8728f589e6f385469e8f6518e23dec6fe83c906d2371c71b8a2318ae3cdc6cf511998a2431469250f3973638447f490f3223233146a4900b1f4e0f549049201202e39245bc8d47181a2f241548b3f1b12280c5b44fa79a923e9c58c91a9192633047778abb1d5a2ddc1fc8de11ef637f476e883507d6241c65c91a91fe6330463a8d8e9f4f388c6c68dc7240e0c8c74a921316ea3ac2805c9071592402c62892531c063fcc5bb83f91bc2379c3058e351ba6416c7bb8bdb1c2a34f47bd83011dba3e9c42e904902aa3fac65c91a9163233041ea8e491e5e10b45a28b4b08c207cc85f8aff1fce2b042fb866b1eb93e9e6fe8fa7179e2b24628900d1c562ddc1fc8de11bce182c71a8dd320b63bd451183eb24820c346d38db31faa17c48898f6b18d2352c0df8d291f553e9e63a8f649ee33e8c2998c51201a39dc8628df524a6380c8d48fdb1fba3bbc5ed90cb1fca3dc47228d371f4e448c7f98c74a247448c6558d1b16f241445458e5b191a3dd2891cfa718a2494c7018e451a6e3bbc55e901d1f6e127c8918bb718a2494c7018e45023246a4862901f0b9a34947228c0f1fb23f5c7778bdb06d21784185905f1dee34d42148791043e37e27b8cc51201a3bbc8658b9b1fd219748794bbb98123b2a7b7cf6f17763dc26c7ca231dea2b24805815518a240347158b7707f237846f3860b1c6a374c82d8f65179e49041868da71b663f542f891131ed631a46948d4b1b1e3eac2ae8ac4a4832f3c1548f6ea0073fcc63a4f378cce3cda809ce091ddd390e7ed8fdd1c863dd629b90771ee9407e6078c51201a38ac761901ea2472ddc1fc8de1144637f470a4fb7981e343456e8c51201a38ac85990bd216217345db901f1f6e0da438a8f9aa03f31448628d24976f2ddc1fc8de11bce182c71a8f649f4f31449298e031c8a34dc77787cf20a13ede6708bcf1d8640dc43287e720e941466078c51201a38ac5bb83f91bc2472c7bd8dfd1dba3bd45118ff50b9a2f247714fa38a6631448068e77197246a458c8eef17b6432c7d18e0b212e241c7f48fe516ae33145738fe2a4a746a458c8c5116ee0fe46f08de70c1638d46e9900d1dde2f6c865853316a2494c30b9051203a3edc58c8ff316ee0fe46f08de70c1638d47d38bb71ec93ede73b8fa31c16241c7f48cc51f6e19748858fe49b3b46a45ed90cb231e36747f24fa7a4a6185c80e8eef16a246a458c8cc11f4e324c55d8ead203e066c89190132325407e7778abb23963dec7a88b7707f237848278dfd0ac22a949288c87203d3e9e8e58f7b1ea2341c8968eef16a246a458c8c5116ee0fe46f08de70c1638d46e9900d0a663e9c8278dfd146a400c8e58b7707f237848d48eef16a2)) (q (ReplayFast.packedGroup 6 0x3d4677787ab163a399c6548d1516ee0fe46f08de70c1638d46e98f5115ca3c9c3ab8e1517463dec63b8edca1eb34e47228b1d1cce32a48928ae31a4e43d48f08f789fd744948934c2d9c0a391458e8e67195234545bb83f91bc23c9c2718dfd1c2946a68928b7707f2378462887c9109a43dc6f48dc51bf9384665d90bb96ee0fe46f08de715c639e46c88a0316ee0fe46f08ae3126e34b485d504b98a240348658fe9209614cc38b8e7716ee0fe46f08e11186237f470a4e118a66314480690cb1fd21c5c73b90c51bea2cd45bc8d17209638446ac9125235230b2823ce411e5946a66819126985b2ddc1fc8de11c2a449c6fe8f2d09c630b2868ce0516ee0fe46f08de70c1638d47778ab71c2a3d947d28dfc9c0b2ddc1fc8de11c0944a627187572251412e2998c51201a432c7f487171cee2d9c7088d59163a3bbc89287ab146a294c742869101263aa4822904b163a3bbc5298e8501263aa43488a350f5643442a691c8a1a332a4822853318a240348688e76a097494c80790d0a34b345c5bb83f91bc2379c3058e351a6a46947b28f5124692a968858b7707f237846f3860b1c6a374c82d8f771dde2f6c8658abd15762adc7f28d3d154a06fc18088750792412a868cfd91fae3f747778bdb1c12415c8688df90c0a3c1a82bd125221631445bb83f91bc2379c3058e351ba6416c7bb90c51bea3bbc5ed81c50ac22de469e91a51a2e449c7b290571e5a3d446aa8a891bc63d128e4ca35163a429a702cc311ea237f46358e231b19494e2a68ea298733c9c61c8f44a24b35348858c51201a4494628900d1c0a494a892ce03224a31448968eef23922af456491a916322ddc1fc8de11bce182c80690cb0a662bdc8238feb19163c7465b903f13a23ad46a4865d202a35847f487670b9a22542b48c21181e34547498e871e4e3e6c1918c0319fa341c9048e3917ca31ac2e18d8d1ed6479c7114f1da3923fac6458af7225a3bbc55e91a91e3a3fac8d491c9208e3fcc5bb83f91bc2379c3058e35238a3e7c7268ba0a38b3dec8e28c8b15ee44b47778abd15ba2ddc1fc8de11bce182c71a8dd320b63c9c2b490151d6a108c5e98d891d6224dc7e84f1d9c46481c6c88d0915ca3c742b48eb1202a108c75a5125a24a3e8a80acc51201a3bbc2998d490cba36d46b04feba3524724823912d1fe6442c5bb83f91bc2379c3058e351ba6416c7bb8bdb1c2a34f47f58f7b202a2bdc8968eef157a2ddc1fc8c51201a14cc4e88c851db63ad476e865d1a3235847938c0f1fb5405680a8cb522393f6e7fa8568a08f2ddc1fc8de11bce182c71a8dd31dde0c5c3ab8e1517463dec4e88edb1db9472662891a922162ddc8068eef17b6432c7f28adf239235648928e051c06411c5ed910b2352432c7f289071fe62ddc1fc8de11bce182c71a8dd320b63ddc7778ab7026a3f6c5ed910b2352432c7f281351dde2adc4838adf18a22ddc1fc8de11bce182c71a90c5241a39fc7cf918d14062f845e790d31a4946365ed910b2352432c7f28b7707f237846f3860b1c6a241c7778ab7026a39fc6e9905b1eb53f6e69e8feb1cfe405465a911ca08f411c7ed918d18863e147699209064546367ed8adf18a240348928e051c06411c57b8d5916ee0fe46f08de70c1638d46e98533231a3bbc7ed8adf18a240348928e051c06411c5bb83f91bc2379c3058e351ba6416c5b08b5716ce393c8b88eff220e3f442338eb0a2e32b7c82391a916ee0fe46f08de70c1638d48b88d07203e341c7778abb15ee3f645bb83f91bc23dec8e28fa5208237f469f886519a9407e9038bd31d6145c662a8dbb1ade3f3c7588ed317a633f48b8518d9ac2303c68a918d15be3bfc7c2518d954a46347698cfd1a0e45c28c6cf270e8e15a46d3918d059e36245f087e7203d47265ed910b2352432c7f2890718a22c645bb83f91bc2379c3058e3524a63e8c7018af7239246ac90684a3212a0c8c74a91cd1f3e45dc7d451aba35631449298e0317b6442c8d490cb1fca241c56f8b1916ee411c6218d29212a3e1490e91e9232e341c5e78af716ee0fe46f08c51201a3bbc2998f7b1bfa288c8278e7116ae35828cbd207232e43da77fd21d1da53f6e56f8c51201a44947028e03208e356448391a91fb63f747f9910b16ee0fe46f08de70c1638d46e9905b1eee43146fa8eef17b6432c70a8d3d1fd62e8c7bd83011da623bc8f181bf02aa3d9477f8bcf16e638447f490f915ee2ddc1fc8de11bce182c71a8dd320b63ddc5cc8b971faa2a841868c630fce490287ccd890fce43e48d48fdd16ee469462150f9a0822cec68c8b791dba2a2c64490f8a38b3f6c7ee8b7707f231448068eef0a66346468a8edd1ac2003c64790f8a3d32ddc1fc8de11bce182c71a8be118aa119c8f44f8596ee0fe46f08de70c1638d46e9905b220e3f448cb517196322ddc1fc8de11bce182c90e8c8718d645c46cf4c4387f237846a384e30eae22146fe8c431dba3b3c7c28c89117a32dc76988ef23892f4e91c8c51218a2f4c3f38b3b1a49411e91c8b7707f237846f3860b1c6a374c5018f1d1b1146ae8e48bdb221646a48658fe516323bbc8d590471b3a3bbc1919209154936768858d291b392a965bb83f91bc2379c3058e351eca2a9492851c998a2494c7018af724722f6c88591a921963f9456f8ff316ee0fe46f08de70c16) (ReplayFast.packedGroup 6 0x2de468d8c0f0b9a417c69a8ff5218a31446fa8eef1c0a2d545bc8d1b2096380c6a98c0f0b9a42f46a48b9b16ee0fe47158f7b1dba33245718cbf05b232245b78e430ed938ae8628c511bea3bbc7028b5516f2346c8258e031aa6303c2e690bd059e213487b4e0598a22e6c69b8b7707f237848628e051c2a3dec6fe8e2b1dba3bc46924e2b9c5643146288df51dde33247818c512096380c5cd8d3716ee0fe46f08e151bfa38147158d1b19923bd46a98c0f144639cc2e690bd20be352469a8e4319122b8a781cb7915163c0a778cd1b19c231448258e031aa62f446078d0d1dea385c4e1906320be418477890b10b9a022c7718f6d09021c548368f86a07b2f44831905f001a173481e4bf5a0c224d2702d125224d38ae8e58c512096380c5cd8d3716ee0fe46f08dfd14463bd47bd900d1c561edc6078e051ce617347fa8edd15c634a465f8bf49c0b4494893504b98a24034777853316a2412c4e98e05173643447028b9b07e2412c4e9815b163a3bbc5a8912516ee0fe46f08d1517ba47c475c8f050f5635648cc8dfd1646138c79391a9237242ea8d4d1252352449a8ccceef1c0a2e6c5a8904b13a647c475c819b224a4662868ce770dca40828f8ce0517ba34548258a5b163a449401f8a3523e20eac868912d1bbe313490381b51d6234a478551f1946a00fc6a78e0517ba34545cd83f12096274c58e8eef16a23c3c0cd912d1bbe388c8f89230a25b44b451a803f1c0a44948d491269c0b314480685331ac2381438b86e51c89381673b8e151c0a44b4628900d1c9e412c4e98b1d1dde2d448928b7707f237847bd8dfd225234fc5308e370eb636f401f900f2196001c8239126a2532ddc1fc8f7b225a31448068e4f2096274c58e8eef16a244948948b7707f237847028dfd1862138c8968ae51a8631448068e4f2096056c58e9125218a31b489690c518a200fc8078d251a2e377c00391271c823cb2636cc6d18a24034727892d1862138c89690c50ad240ec7e0894b1ed62eb483d8c2f1a4931b66928d171e4e32a4929900ea25338dc487875b1b7a00fc80790cb000e449c7208f2ca197431462890cb1bbd3816777904b13a62c745a887ab146a294c6de4ae58a6631448068d611c9e412c4e98b1d1dde2d4457287171cee38146ac912516ee0fe48628c511a9e00fc51a900f225231b4892803f201e001c8938e4122a9381670287ab14a636f2702d04b13a62c747778b51224a294c6de819b1c0a412c0ad912523722b8c8934e059c0a372c87a8b7707f237847bd8dfd1dba34647d250f5a1ea3132572ce4518a240347279125007e14cc628900d0dca39dc80791270a66314480686e51cee44b45bb83f921ea3dec76e8d191bbe001c7209154a333313490381b51d6131b661c90cb9a2e3492722d04b13a62c747778b5114a63c12825ceef16a231448068533209639148658d4f007e28d43728e7718da46645724c6d9c9e358463690f50a66314480686e51cee28d401f8eef16a23dec84c8fe4a197412c58e8eef16a2432c7ec8fe907e23c140498ea91d4e41142998c51201a3f646b090cb1fd23fac73b8e45233230b287ac84d0f9243da636c46b18d930b68d48c2ca08b412c7778b51163a432c6288fd91fd20fc47828093208a3aa4299900d1ac23fac73b8e45233243d47a88ea71ef13f66722853318a240347f58e771a0643146fa919920963f647eb8fdd163a3bbc5a88bdb16c2393c7f18ca3195633345b58ccb16f2294c782869101263aa482292531fca1eac5529057182a469428b8df90c0a3c1a82bcc51201a2d847278eef20ae10a27f1cc51201a2d8472785331fd639dc722919920963bbc5a88b7707f23f8c2358e6701263aa47088f03038a38548948f7b1e5a42648244e119dde2d448258fe31cce024c754869108d631448068b611c9e39142998feb1cee340c8628df523323f745bc8a531a2e38446a48d0323322ddc1fc8eef1a7e1eac8948f2d151235e46f1894b1c4e30fc7184e119c22472482b8c510a6640347f58e7701263aa48e48aa5208a3f647eb8eef16a22f6c70486191bf218147834e118a6631448068feb1cee43146fa8b791a2e3bbc5a8904b1fc6399c0498ea908d62d847278e451a0646645bb83f9225241248aa4fe59a0646645bb83f92252381461c9047000d47262a691c8a093340c8cc8a891bc63c9c70291b915c5399e8258b1d1dde2d445298f049fd7412c7778b5121fa3144722904b163a3bbc5a8900d0a663fac6288e45163a40342998e67012641243488e452096442c5bb83f91bc2379c3058e351dde2f6c8658cc50cba3f9456f8e1118e2391465f8ae298e33d2470a8f6518e22f046e38dc5085a491c6fe4e679ac2399c65f8ae29fd73fac6b08e67197e2b8a54dcd1b24a93fae6628fe29b8b2b8c7224e1181263aa463a4e45a24a449a6efd12d16ee0fe46f08d4f146a377c7934bdd963a4494654900f007e2f72825cc51224a2ddc1fc8de1201a14cc6ac904b1c8a190473b8d151c22353c01f8a35201e2b946968c4d18d637f42718dc51e4d38462998c51201a412c3208e7716e239146ac8b1d1dde2d4470887ab1b7a024c75490451fd643d47a88a9b1ef138468258e45163a399c2998c51201a190473b8d59224a384461691a9224d2b96892900f1a2a2ddc1fc8de123523c9c2718dfd1c29))) (q (q (ReplayFast.packedGroup 6 0x36da731c42f16ee0584426914b18ea3afc67f915496b737841fc8b35226e2fa457b90c516ee233c5ad8b61174a37dc8cf8e3b1cc62cd45b0919f218a44dc5f48b5b1bee38ec5bb8161239e38f44d28cc3095a0b647648fcf0c1636ec71a8c0d18ea31541b4901a9987431459a913717d22ddc8e78e3d16c2467c10c8b5b1bee38ec6628cc31a8a0e4c15d90d516de430c6448f2118822b1c83b81cb1f5e40441ea8ed91e3e355415485291f263e546d3915322d23a047638be0a1872cd45b0919f218a44dc5f48b77239e38f46ab90c29cc737fc91c90e9189148e65bb816118ea1f2459a9137043248e41548bd1181a347c5ea8ce11cc634fc3f39233001a1ce46d38cd71aea3e6c7e38bff170a442c4268fc4a4672ddc3b89155109a33fc5f08d291d7e182c6c48db7156e48ca731cb770ee2398c67f8ebf109a2f848d18d29036a182c7588ec91b6e2adc13e9232a2172e4c5c68f42a473162c91c501b99fe39825b7d0c5166a44dc5f48b77239e38f45b0919f1aae32fc86150d5966a44dc8628be916ee473c71e8c0d16b637dc71d8b61233e33141c98d4916ce11ac6ae8ca9197e32f491c8e611f9e36dc1b490d51b752bde6f083f9218a38a45bb83931a8e0d3c44284af04d2147c6ff8c79166a44dc5f48df7188e332457b8cc316c2473c8cf8e3d13b230345e48b6f20362d9c6ae8ca9055214a473091551a9e0e0c7478d551dd5406e4428d47069e430c60689d9218a22146a3834f1c5231e45f48df7188e332428f84af1a8a2ddc1c982bb197e32247908ac720ee072c6208faf20220f5478f8d55055214a47c98da712fa3dca5b7cb77072643147148c7917d237dc6238cc91c9e473c71e8bc9181a351415d824716de2ddc1c98161041e32f478f8b4b21512dbe5538b6f06d2406c5b3910b228e374c65f8ba2a217442c64491af1e4234d456390770ace3a741b48c0d13b233241c983d51e3e35541548f9b0b9a088482f8eeb19d6475a74ecec91cf23a745be8d8d1b8e3a0c7928adb1cbe1a3461e510ba28e374c5d1501b93b233245bb83931aba32a46598cbf23ae3f3c1548dbb1f36371c1108d9f01663baa5b7d147154e3d9257bcdff1bc20fe48628d471c5231e45f48df7188e39545d2914d22ca2bdc6b28d85179233246a38b770726408c6a7836916de32fc65e8ebf1745430e8628e2918f22fa46fb8c4718822ddc0b08ba318ea3afa7d7c39315f6083c7d78f1f08c2430a808cec90c1638d47b24c41981a27641b48cff1cc130f62708eb09c9f32e40118d5ca047304c68d91fb2442173477186a5216a408c6899060a3f7304c4328b9b23f539ce5d192551ba632047299146a18b2fac826cb35226d2bde59a8b77072644dc8cf8beb16c238f47148c791bee384c6238ae11ac931e663c8c8922cd3bd65bb8df7229a473c623523993b221947408d7d1ed5436e5f58e2916ee0e4c15d8b31165a436c8a590e307aa374c640846119663b9c82f8cab1a3e3c7c2568dfe9dcf34d403d8dff095a3b9a5cdcd1b093e42f2825cb35226d46066dd8d6f15e537665cf8b9d1bb1390e609820d2166417424f8e4296bb099416d919e9d8f36dc305519fa26e2fac7148be9220637dc8a6919f1ca944de89b8ec7201a34945ad8b5d184a30ac8c04c518e3244dc8068d25184a30ac59a91031d8d47e671a912502c2371c62a91f91b3d48a68928a292451483e65681ff241d449e2128ee2a24b44948938c512096380c5cd9239201a2f446818ef51736340c628904b1c062bdc00687391512369c6f1904d218a36d43528e72a18b2e6c6818a891bc600346d38c512096380c5e8923915ee43148068e4f187a3ca468b8d249deb421477a8f2d1c9d3bd65cd8c512096380c77a85cd1b4e36d40568c409deb2e6c628904b1c06303c5e8923915ee20447b64c3d98a2412c7018b9b24722bdc8628c3d1a4a49466068f6ca09b31448258e03173648e457b90c51e4e345c6924c419736340c628904b1c062f4491c8af7201a00343a390851e4e3a1c68a8c411c9d354e70d800d210948be03d922ea39720942ae8c5696933c7c5a48f18973714cc628900d1cee2e6c8258e03224a2ddc1fc8de11bce182c71a90c5224e472c6a98c51201a393c67f904d181a0da4730504da18a314469251cb9eca34941078cbd18a2412c7019125224e472c5bb83f91bc231d4826895124a23bd46fe901b20214946628904b1c06303489291271aa62f448e58f7b0a6640345cd8d61198a393c5bb83f91bc2379c30582a91cc23db46758d0119ee17349288c6f20be371c6cf84611e3e0b642168edd138637f280dcc7520360fcc107910b16ee0fe46f08de70c1638d46e9905b1eee3bbc5ed921b085a34f443a923e9c0b26946694d7399fe45546b991509a6f33fc6068e60973731448258e03224a2ddc1fc8de11bce182c71a8d0d1736303c69b8e051a9e083c8e58dfd1c2a346c8938f6517a2354c67f9255210a20441d88f6d1b163a8270acc51218a3492702d125224e31448258e03173634dc5bb83f91bc2381477a8dfd1c293816628904b1c06354c5e890c51bea3bbc7028b5516f2346c6708c0f1a1a38247158ee31eda1c5481b8ae3041a42cc82e8a231c8723ac68950379a3633846868bad21622eac81b4ae3a00a11f483a4e2b98a2412c7018d53218a37d47778e0516aa) (ReplayFast.packedGroup 6 0x1cac806521f9ad63654903921e9c6301ec82f4aed95da425a5d6cd0902963c9a674cd3d1f3a41ca576caed211d330e74c8aa0a203141c7a14bb5976a421267ac41f1cb941be6dd8d6f1d2241ba729cbc51ca545fe139917e97f72fec92a5245956e09f473d5145a28a024412f9244a28b3e1c79990610d1e42c2716d12514523b4a8b2cba51c2645947168d6497ef371c89281611c6a2fda848d12502c22c5c65e9090a16f44945148b19196e27447d08b67212d35c667e81231e51431e8928161162e431a8fcc30b07261b6401a8cb3188a326c7974e85973e2e746684b7794a62c745bb88cf1d092e165c28b811f8d43fe3a3902f1b4e15a45ae91371a2e30345e485411f363b8c83182a91446467c7fa8d129ed737841fc8b35226e33845f48af7218a3dac7148d1716ba340c3e490ff1bc20fe457b8b351ed638a43e4884d2212340c5ae91371a2e33845bb88cf23f237841fc8af7166a3dac71491371a2e35c46f083f9166a44dc60a8af71ed638a43e48d0316ba345c5ea8ce11736127c2b490b1216e42d471382f1228a33d45c691009ae335c48cf51f99ae22c74529919f182635147138f2705e2353c38c8a6b198647e287fce3d181a2f442a08b3b1e4e21946a2c7471a8a001a714cb35226e2fa486290ff1c513dae6f083f9166a2bdc5ad8f6b233e08646748de107f22cd47b5919f085e2d6c6ab913717d243147148bad182a201c4a7858b1bfe34a44d2884d1c6200346d390831dea422471e4e31900e10bc5bb824722aa32a467f8e3116ee058463a8ebe9c63441c16c8c891e492eb66f083f916ee058463a8b351ed6467c21786d91a522eb44d2884d221238c43d3884d036a2eb46f083f9166a3dac5ad913717d22bdc8628b77119e003439c8dfb1aea3f0483d8d1f1386442c6e18b15181a2fec71e8f3121d21b9458e8a531b7a16d48a68c4f229e02c47584e31a2aa33dc67f8c551d7e2f84640914b220e182c01a8461239645346db8e01238e3192674cde107f22cd48cf842f226e2fa486281b50f922134674884d0f9226946f083f9166a467c217913717d2431460a867d129e38c42f884f30ece40ac6d38d75211238f47b38dff1a3e442c5d38b8717022122674cbc519d22ddc467848721d245345968b332296453c6e98eb11c6a3abc7634ce99c7a288c6068ce91afa38c27b3cd57166a44dc5f490c51c52420c77a508997a233a2841cd57159e2b5463c905905b231a27b5cb5b17aa37841fc8b35226e338457b8d1b182614745e28f6b1bc20fe45ad8bc50b860f7462785a705d22cd489b8c130a3a346c85890331a7640ac85e85910a3221a403290b5216e2f546708b3916ee05843b88d29036a1f248808b8d1722420c67a8cf719fe03948448f671826308433e8e17109236fc5dc4f6798ea3afc5f08d890c1646246db4f6b9ed6127c16788eb1bfe21347b38b7702c2127c63a82cf0a3a2cd489b8c131a361dc46f4901b17aa338467f8ec5001a42140da85351b25406e75f8be10c1636dc69481b5231236226f4c49f059e147459a913718262fa486287490e7217343d38ce91c7a43846f44f67989e16d45308d29134a42b492a908501ca12ac408901b1ecd3dae28e8de107f22cd489b8c131a3633845f490c5217a42c485987671ed6253c5308a230f9221346a28c4f1c7a33fc6f450ada2122ddc0b08c750db233dc67f8c551d7e2f8464091070c1600d423091cb1b6e38048da8c64a1c333fc75083b1210937a65bb816118ea308486288cf1bd22f8472a860b1aca36dc4878e2c9d8b33fc7624ce991423b8a5adc7c916b637841fc8ce91bfe43846748dff1aae37841fc8b35226e2ce457b90c516ee05846108d1b182614745e290ad0a3a2cd489b8c131a3630846ab8bd519c22ce4862902f20623cfc28e8b35226e304c68d8d5724723d7c67f8ec49ebf355c91c8d4f206a369c59a913718262ce47af8d871ff635246e18b7702c231d46108cc9218a0e4c15d8b9d249e2f8472a860b1aca3b246db830b1db212b46508f1e9ff740c428e8b35226e304c68d8c2119c22ce486290bd216e42cc34d88951ff635148808d4119ee2e3c84590871e713cfe8318d13093e2e6c85b90b50d3622547fd91011a822e345c78b9119ea33dc8458f3b1e720f7484350ad8c960034161809b0e1e42c44268d411a92127c63a90ad1a0233fc75f8be1220e182c6448f3ea15b421413989a50b4e42b2870d14d134a2b545678d57218a38a463c84ad05b23b2487090eaa0372f145ea81b5210a41d480d4ec5978a2f546708dc324aa2e345c881b5210a33d466b8ec49e7f2ddc15d8ec91db236da6e1cbc517aa33846689101170a2e046e15239a06a40c46d3851d166a44dc6098d1b18422f546708b39218a127c5cd90b7216a1a6c44a8ffb220235045c68b8f172233d467b8cff21163d7c79c9135210d33a66f083f9166a44dc6708af71a3e33a45ad8af71bc20fe48628b77119e3084217914d1ad248e47018f3f1bc20fe45e28b35226e01ec60a8d1f17aa398c39c8d752216366279fcb1d14a63cfc6e98cc31c693cfe426914a99d3467c609851d11d642cc85890b7216a3874674807b22164402674cbd5178a21346a28ce91e7e2e4c7fe510197aa2f144268ffda2023ff26a2cbc51c822f540da908519ae406e29a90049987182c742cec91d0a)) (q (ReplayFast.packedGroup 6 0xfe46f089371c4a34146f3860b1c6a374c60f8c1b1e9e2e3c7e18b991b12466c5798d2c98cf09fc6334e259d2243141fc8de11b1a388c6fe8c2318522f645148bcd1e8a0a6c6968b191a5247fa7a2ca3d1a0a306c60c86c511fe3d14712907e9d1b2c5c6118c2917b2058460d8c19214e42446a791a10d8a3d12635cc2318522f640b08c6b19f63a4486283f91bc236347118dfd183630643628e8d19f6307c60d80071ffe317c13990c507f237846988b17184630a45ec8a291a5a32d4694908c9d1b389c7a28d4f1d1a1bdc6964c6b98ea4682746cb17184630a45ec8161196a494a748ce911d1a31ac7488f65184630a45ec8161196a2b0a746ce91218a0fe46f08de70c1638d47468f4318a93a4674889a51c8d2bce5ea8bc31a0a337c60f8c1b183209fc1398c5f0516115470d8fc91202319a748ce91184630a45ec8a2915e634a48c74af3984630a45ec8a291d22452486283f91bc2379c3058af3218a0fe46f08de70c1638d46e98ddb1e7e09fc68290c507f237846f3860b1c6a374c82d8f77184630a45ec8c1f18362bc458c8e91218a0fe46f08de70c1638d46e98c2318522f645148771051611548b491531f7247dc55a911095e33d3c7dc8b8f15e12bce6cf8dc71b7635bc5794e91a18a0fe46f08de71d222fcc76089a51cf247aa760cc291846226c7604e919ab23a4479f8d39218a0fe46f08c2318522f6460f8c1b18322fac5e490f71ef6383c6088d6122023424626913b18d6219418b8a031c4e1d1c003902b1b4e40bc8198fff226a3dcc6878d3b11ee20445df893318be2afc5c4901b1b7639d46b78ddd223544066b08c33134a31aa6eec4231d6131366848c1b18322a246f183171c4d44ee86283f91bc2394c80d8e8c98d743141fc8de11a5a3d0c6354d619e7e43141fc8de121ee383c6088d591a0a35845e48c1b183207e479487471c36369c89d4d61986643141fc8de11bce47ac4d28e78a277456c47b8f6ca1ef24dc50190f69e87308c6148bd902c247d2748cf3f218a0fe46f08c291846336474891a11e860f5489d8d59186608ac6b08bf3189a37748804c4d9c1e2694626513ba276308c6148e912342387c00f8d4719b23cfc86283f91bc23dec7078ecf22020f4c6f68c1d1406442483d8dc6a277280c49b90f69bbb3cec6ee812c9ac330a461186410e2e36fa79dcbc9232941ee86283f91bc2379c3058e351ba6308c6148bd9145234a44d28ddb20f634b260ecc1b183a0cec2e18f3a9c3f308c6148e1f1aca358479f90c507f2378466c8e9123422f641c98e8f22763d247258e0f197232a4467822b2202387473790e917e5387e6118c291d2246845ec839306163a3a737d0c507f237846f38e6f1cf247aa880cc19183a440470f513b9852308c89d4f439e86308c6148e912342336469c90c507f237846f38bd91452307c60c8bf117d6247c26390351bd6337c682900723d62f5473c8c3319722c6469490969e8708ac66c8f3f1a7243141fc8de1183230745f58e1f1e86141c6888e0f066a35ac6ca8ecca277331489d8d609c97388c6c68dc719723a346264ceda18a0fe46f08de70c16307c60d8d9f1b4233b2748cc191a12052c60d8d3919b23a447138c2318523d146a780a317e6356486283f91bc2379c3058e351ba62f6446787711bb60d7c7254e91983230745f587470ad240bc6ba8e1f1e86141c68851eb96fa363474891ea9ecb43141fc8de11bce182c71a8f649e7f43141fc8c2318522f640788f3f2062351c18b822b23420f547af918110ea371c6c68e231ef63b744d88f18a063196481890c507f237846f3860b1c6a374c82d8f7718c6466c723924f0b9e280c8d1524f9e7e308c6148bd9218a0fe46f08de70c1638d46e9905b1eee318c3b8924520e52d261ea839301e226c466484ad16913fee1ea8cbd0e4e42a27afd0c507f23784674cde70c1638d46e9905b1eee48646744e47a18a0fe46f08d2d1c8e371c579519b984630a48d08bd9145230cc8cd4c639d6237646b68d8918c62e64550519b99722c9483d8aed233548e67ea924d1b1247dc83d5031a18a0fe46f08c2318522f643b88d090cb240c43a391531d0a31bc6e38de70c1638d46e98d89156e09f44d28d2d164a47dc7855031a18a0fe46f08c2318522f644678c1b18323d147138d4f0146356437b8bf316a21eac8188f0d165245647588e7916f93cfe79f90c507f237846f3860b1c6a374c6118c2917b21dc45018e751b8e376c69489a524462c946964ddb926e376a79fcc2318522fb45ec5031984630a45ec88cf16a22c9c8e88f0d16e23b060fb8dbe9867308c61491a11d8230ca6c9cd9f1a5a108c9144ec5980a308c6099038a037379c3058bf69e6321347984de9984a30ac6dfcd651ac12ee61fc8de11a5939761a28e5c9afb44945148e55188e382c6b24b8b9c522e2c8a64ec79bce182a5c3cc21185235a2841cc110dae3b8a806d083201931e663c900ca207440c8064c33986640327becf7d201947fe8ff900ca36746cc80651a1a3424032768ced1201938ce719900c9ac3358480650d9a1b2403273bce772019464604791909ecf345460b849f21613cc63e48f809b8718845e29084a21733dc729507b99722c9484b51b18cba33148d84fc190ea0f247d84dfb8f923622903cf2d1a062a246f18c389f0f337c5e58f86a01b) (q (ReplayFast.packedGroup 6 0x3592711d181001a388c0ca8dc31f1937ce5958df2a2972e9471a8dd3229547fe5cc8b971f85391e4178c5ea17344945a6873d2171306668a82651e4d2b7e5c68cdd17323f0a6c8cd151e5135be1c991249b77233c89250c785764492556c7eb224933a624391249b7f03c4892511f945244927b2c6d9224947ae0b0912497b3091c8924c298ee24492611cb35226d43166858ba91d21388e34b91549d23386c00687491a2a370c1398d5e9ceb2f3468388ff1b0641fc5c18fc30e9146068c08e751d22321471190c507f237846f38c2318522f640b0824723d63d9473c8cbb13a2447c6df8f61155a33a26dfce751d222ae46df51819c4639d456e9181218a0fe46f08de70c1638d48638c5517c236ec6b781411d61431e8638e91a18a0fe46f08de71d2236446118c2917b20584711860b1c6a3f3c6dd8c551ba639d46418e792302416c7e88eb115ba05048834c83996a2c7c6d74e239cea388c6428c8315be460486283f91bc2379c3058e351ba6416c7bb8c2318522f64514824718322f0c6318e470652274465b8b19219e47fc7928f7d1ab2341c6a38bf31822470a6dfcc85184630a45ec8a291b7d388e73a8add23023a4486283f91bc2379c3058e351ba6416c7e8910709c23ac2641ce7515ba460474890c507f237846f3860b1c6a374c82d8c831cea43141fc8de115be388c7078abd1bce308c6148bd9145232145be8dbf1cf12df68c08b7d1b1a3ac46e38b7499073f4488384e11d6136fe4e88cb7163242dc7498dbe9c47388c6418b7d21352b7e73a8add230243141fc8de11bce182c71a8dd315be05046fd4adf909a362273ad1811cea2b7c86283f91bc2371c6968ed3208539d66dd8e751ade119c7584ed3a30243141fc8de11bce182c71a8dd3184630a45ec8a291da643348978eb0a08743141fc8de11d22379c3058e351ba6416c7ad4adfa18a0fe46f08de70c1638d46e990dd15be37ea854c7270b6e42a28e5c46123953a8670d8ea09bf7460486283f91bc2379c3058e351ba606d46fd5181a18a0fe46f08de70c1638d46e98e9123022e8a834cb6d20d144865958b1b0ee23c2c7a98fa1106a3eb48219120a30346046948dc71b1a388c86283f91bc23aac7078b1b184630a45ec8a2923c62acc3b88f53131639ac6968835183e482c6438c931836350c6918d4d23e62cac7d08fad167a2db484f81e90742419c8298dcf214547ce74890c507f237846f3860b1c6a374c6118c292206433442691ec9d5743141fc8de11bce182c71a8c1f184630a45ec91e31ba648147dc51e3983e43141fc8de11bce182c71a8dd3184630a45ec877119d2437458d8e96983f306c6918e91218a0fe46f08de70c1638d46e98c2318522f6451486d902c2091c3b89103183e306456f858d2302371c6c68e2323c6308c6148bd90ee247328f1cce923c63b4c8728eab18aa391c55b8d9f19be33fc5ea8e0f04fe47cc8f68f8b19b6468a60dcc1b1ef6388c5be91b698373a4486283f91bc2379c3058e351ba6308c6148bd9048e1dc476e8c1b174632246748e8b184630a45ec81611d3e32a467f8d031eca4684590820f21253a7e60d90c507f23b746998ce92302371c74890c507f237846f3860b1c6a374c5d191eb1c4632246918c2318522f640b082470ee2440c58d91e30b7a3a5c7b290dd19be2f2c56f858d037e36947a98e9f1b3e2afc55b88131c1e47b46fe827f23462fdc7504e8b9c8e2c9465b86131ec206fc5548e8b1f7133a686283f91bc233a260dd0c507f23b748f58e231a463a4486283f91bc2379c6118c2917b205848818c1b183243ec8878c6718ea3a9c8ef8ee91b6246846a78bf3195239e49258ed122e607347944c67984630a45ec90fb18ce43ac6978c2318522f648f58e23218a0fe46f08b7f1bfa43141fc8de11bce307c60d92131d2243141fc8de11bce182c71a8dd3184630a45ec8ac915ba397c6e38c55178609fc67c90810722395c8b98ced220e31cc73c4e5f9d2243141fc8de11bce308c6148bd91b76397c7e78c73109a39e2909d2131cf233dc5e282731cda2a2476b8c5f04fe3d92875cab3191e308c6148bd91f3243ec8f590c507f237846f3860b048e367c8758add1b264424658868d1e4a23247d050eb9a4643141fc8de11bce308c6148bd90ee2484c73c90eb1a5246fa875ce91218a0fe46f08de70c1638d46e98c231852440c86690eb109a47b2633d1eb218a0fe46f08c2318522f646918e911bce440c6e38dbb1ade3f3c63991ed109a39e2907cb25241d2fde6858c2918462ea474d51099d2243141fc8de11bce182c71a8dd3109a441a909ce91218a0fe46f08de70c1638d46e98c2318522f643b88c73242643aa5bfcc8f15662dfa748ce91126e280c8844e919d2243141fc8de11b8e36347118dfd1bce182c5fb8c671b3e3b047a28c33134a34b25fbd0c507f237846e38de70c1638d462a8bf7162e3a4486283f91bc236347118dfd184630a45ec816119f631ac6958e25214e424474680071c82394c768803f17e5389663590c507f237846968c23185234ac5ec8161223d30ce6118c2917b228a461991489d8343141fc8de1184630a45ec8a2917962f3c6968bf31d824522633ce91218a0fe46f08d8d1c4637f46338bc31e89319e5e18e91218a0fe46f08d8d1c4637f451e8c6704fe0e4472b8749218a) (ReplayFast.packedGroup 6 0x34e45ea913716ee30547328a531c5238ec7b5917b1e5a31647298d6502da0a5c64080351f612cf659b904a9deb308c8bd8a9b1de9356e0da8c231c7a34a43e4884d229e3ac41af8dcf1b7e356a852d0c9214a3afa8f9c51d085e440a6dfc5bd1df53d968a98e85229d3e068b4914e9ccb308c6fb8ba51c76294c51a90e9229a2df46a68d1b203a0c2c7e08cd100be39944268f8099d32e9451a90e914a62df48b2902115c219041858b0f07763f0475b8f9920e548ae34b862122053ae65a88b1d1d723c345be8ce9245545ee68b9254a07b303481e4ccb999642e2795cf2b0eae138c59b8d17110635bc6b8919f1792408a795cb37110635bc5e491c29adf15046a14ecf9c361d1c6d98c2318323e3c61c8d171a85451659b91fd0a8230445e48f6d0a82345c6708b3718222f2438a82a9233e34343cb91451dc547f63cb8815233d481e34b92069dcf36dc2b091c0a13b347c84e51d19142350a834cc2323ca061c04c91031bed44961b48d42a09b00a48264c8b99163e645958b1b192637f4696873d16fe108c8928fa11ea6373c1d0883520d23eb26f9cd0d19be341c68a8d5e9983330473c8df299a3017c7328cd0a16f38b486e8abd190a42da8c0ce291afa008c5c3511f83ee226c5be51219cf22a9c6968db71d92367c03d8461249237fa8f5d147229232026e4c2191dd53cc63058e791ada37545cc8cd11e61487e6e4921e990747ac64150a9a3d642a2892d1212249483e88f920e96ff2dfc8924b49969244927fdd1eb1ff548e688f92389afb46046be4dbb9b764742863d0c71dcd2bb688f8aec985330a48fe4ea5a23e3a927e0cfc1224949166149244998f47ac6635191a322449274bcc291d2d47e68fc9124a04336ec81051659b76459277ad1811de9452688f9148a18347ac8604f7b9d9e3dea71ed1811c79396e8638e5a9d4f47ac7534e0ba23e382a8d3d181234d46ee8dd9124a39f473c89250d7a1ae44925f6cbed22492b866b78ae09d5f33a47574da5a24a157465882470db2369464c8f2aa2f346048bc50e99b7643a25d8d1eb176136ae6d59124a47747ac91d4dcf9852373a8f2d18123c931ce6399124a44f46049134efd9b763bf28fad1eb23e9485e8f5921697b32f648bd5211a23e48428e6cc29239948066149200a417482c8924edf97b23b7a8c4cc29231147568ea9124a44730a491151dfa3d6477a735d11f1cd5455e7b291569cf730a473d4f11955a3c4264ecc9d22492b0e8f58ac2a26744cc8925175a2ea44927b4cf69224947768c091dca3a746048e94e3ba30238ea872cc2921c9463e88f918ea35b46b489251b5a36a44926c2d1811b09461e8c39124a19f447c86751c7a38e44926b4d1811ad139368f58e4c9f333e6489250fba1f64492667cccf22493e867d091249c3338647bd4edd9dba3dea6f7d11f1bdd3a4e88f8e929c1f383c90f4ed59daa487a7c6d1811f193e468c08f909f1f46047c74fcda3023f327e5d1811f9540e68c0903897f346045fc4fb19f62449263ad1eb18e943c66dd90f1243d31167b28c449c6f38dc7bd4dfd9bfa487a72ad1811ca943f66dd90fca38333a48e04fb59f6a44927d6cfad2249311e8c08c4695d730a45754dafa3d636ba6aecd6f1ab93ade6b78eb69d7336ec75c4ea3a3d63a8a759cce91d6539468638e509b5b47ac6d64c579eca315a7b0cbd91ec142968f590a4a12f447c84b5095a23e42527a9cc291ea53d2e5ec8f4aa11f447c847508da23e423275ecf651d793a3e6b78e8e9e5f35bc7974f1f9ade3c7a78dcdbf1e353c666df8f189e2b36fc78a4f0f9b763c3a786cdbb1e193c2e6148f0a991f33a42144f079b7e3c1a6cdcdbb1b353c166dd8f049b7b36ec6de4f0198523c0277dcc291df53be66148ef89de72ab47794d979852365a772d0c71bce3b246ff8ee5191e0e1c8a68b671ca146f651a8605105a36ec5568dbd169e45345978b331de5494e8f58b1d007e494a573d1eb163a2b9c8f58b1d169e45346ad90c907923afc01f91bc95cf2b9c0fb914d21923afc01f8cb521492b9e8f58b1d15ce00fc65a925295cf449488f8b1d1d7e43248a68ae7223e2c7457490dd1a52463a573cfb5194634a484b4ae9a23e44945748ae7212a425c0958c9c9a9b304c6a14c7fa19a31fa6a1cb35226d3b160fb914c953700347628a9aa36346048928d571afa2e1c01191b09837447c65c8b191a52425a60fd125236243728f1d181180a30347e54e59a302301c1548f90990f321c6458e58a3973d9401a91ca96e336ec7868b711b793aae38c8c2e9da7220c54e52499ade332425683d51e3d480e90191249ef73dec90f5115a24a330459391149eaf00fc7014b7da30237a45be8df49893312461591811c063d5c6b28e549e4b46048f28ee29fdf380c5248ee2a40b1a345ec9125163648146438ab3192632fc7f78f2505b249248905043966a2de284dc4e31792288c59d4cc5a302311c6629181188e2d8484d91a0998b38cc6128df49e1336fc2b08f08a19b2b3c56a90cc9c9f35bc6628e4e9b8335bc7478f2f1a8e32ac6e04c2397d2308a6fdcb35233d426e6158df49b9344946e48e0e96eb2fb48924b7d9b863952877cdbb21dd470e3a390ff1b4e465255ccc0d224a322c55c8a6b1a2e3db42e6905f1a6a3e625f9d12514a628d47d84f7da302474c8424dc3970e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4462c891f19b23d026abce2916ba341c53590e6a28341a48a38dd321913e868fa8ebf219241bc89b8fa123ea315471a860b1b6e305483491470b9a2d948a08c2116c235f46ab849f171545068378b65226e3e848fa8c551c6a182c6db8c1520d2451c611919f229a2b9c71e8bc913b221948a089d9126a378c8c08d171ade35c46408d29245145068f58bff195232e47148d171ade3cac8a04bffa28e2c6469490969f4341a46118fa1228e38d43058db715863afc5ff90691f42451c5618ebf1c6a182c6db8de7226e308c6108f7316c2308465090691f42451c58c8a3521da35948528e129ee738f48a28d7d16ca2cbc5678ad5166643345e49137182a25bc4328d871ee644bc6278d511d6218141778ef297ff467c864914d15ce3a0471e4ae7963228d45298c92a1db226c6f74ca1a0d23e848a38ac31d7e44dc71a860b1b6e2c646118ca9194232e46568cb71c5232048a28e3d146a294c8768b5d14a644dc68b9069228e38d43058db7182a379c58c831715ce2ffc5cd919f237a048c3828c4f1c4e22e44968de31f2d2ffe18b8b5d226e345c60a85691c4e3c9c09182f117fe467c24f8f67216a409c5ca8dff157e0e1c7cc4ae796ba294c51a91371a2e38d43058db7182a41a48a38ae717363d9c2b48cd11c4e35547e050eda1da2e946498b7d113604646949094992707dc5a78f049f4341bc8fa8c54958732d45614c8597921d246d98d811b6a42f618690bc97fb1d5c7674bfb97fa2fea595cb1b156a332c5668acb165632143468e971f4234f45b68c931f5a20d47a94ccb99962b748828f7720b6374c426914699972b748828ccb20ce2e7c49b8fd2a0cf2b748828e850e8e419c6f083f91996308c5678df7173a46c47148b191eee416c6e98e350c162e948a68b7d1b9e3f4c6848317183231446b78b771c792e768338de107f2308c5678df719962b748828b9d1ad22e7c49b8fd2973f27448e34b9d9eee419c6f083f920b6374c71a860b18462b3c6fb8e5519962b748828b9d173e30846b28abd20ce37841fc8c23159e37dc72a8c211aca2b748828afd1b9e24dc7e94abd957a2c345828afb192a3afc5f791371efe3cc468d8e3d20ca467255ed0671bc20fe46118ccb157a445471e90671bc20fe46118acf1bee2b747989104a33b3b2451a87ab16e1373e65b89d11d253cc66c2849f1a9a3a148588d1b2095419e6618f76999734a46654cc39bce182c71a8dd320b5332e56e91051eee2b3c9148ccb1ab2330c6f083f9184637dc5d2918120b639546e98e351902182c1ac8db720ce36dc6118df7230235645b18dfb1d0a3d9a833cb7d1aca07dc26b81231c7a3a041548eeb0441330e7bb905b1ba638d46f3860a99972b7488290cf126e3f4a5fcc1231e99479660a8c231bee479470b8e611bf53b1e7638dd2a0cb308c826906517f12e066ea8eb098b72e0c5c08c5a9d2335bc60891411e4e10942b4905f1a853a6e5ea8e911d35371e6e3906e9d8f3b1c71a4b91949238ec7014d138a3a38ca72eca871e95352669f8d490c2a323a6ddcb1d14a636ea85ece591ed93ef658d9200988b2d44786525580462df25b2cc231bed41e66a18b3720d135ce68e8d730e9236cc18690789b2f00747b64b5ba33e2a6c8eb9084a0d3399489b8c0d17de2ec467f912520d22f445ea91d71cc2421454d919e97633994834906f18462ec475f8c551c6a182c6f390c9174a2cd489b8bef19ee32045ad8c231cca41a459a913717de33dc8378bb118aa38d43058d031b2d2d6e7148b5b07aa2d9267bcc0d17a22f5467b8e530e72495454d8fcd17fa39825b2ccb308c200d47478f1f16ca326c6228b7c9b2f399489b8c0d19c22fbc8348d3917aa35bc68b8d971cc2467c6ad8fbd1abe417c85e8e5d12b2344a6cbd1371a2e35bc6068ce120d22f445ea8c231b6e39848a2919f0b9a369c67a8b851abe388c5c691429ab722542b48f271e52206471c4e5d9cba417a5adcde11a722d6a893cc0d061a449c82e4bb18b6e3a9a732d06f184638f47328ca919fe2ec46118e3d1ab639946818e2919ee2e9451a8d391c6a320430584611bce37845ad8d9697632ec462a4b5b803e2d6c62c4d979d1e2b8438b8b7c9ccb356c6118df7036a38f47328e3b1b2e39946ad8c231c7a2e446a6914d19962e446118e3d198606d48378dc71b1a34cc89b8c1520ce36dc758884d1e61365e729884d1a521f244d28d971b9e374c7588e3519024674643860b1962379c76f8de11ed631625c8c9a517213f26874914c972321343e4800d205a386c39c8c231c7a39948fa8bc5036a34e45ea8d971d7e337c5c28fc5171a2e4459e8cd31f9244dc5fe907e9b2f36248838d971b9e1a347008c64998739946118d5b174a38f451a87ab157615847048eb8a0a7414c5cf8b9d1985427e6cb8b751f7139966118d5b1c7a2cd489b8e65166a44dc5e2909f1846356c6fb81b51c7a34e45ea91d31a2e39ec5bb8c1524aa3df47968d29032a37ec80e8f671b1233441af8dbe9cf72cd489b8d171846356c6fb91d3178a427c82d8f771caa06d471e8a3520de371c6c68d3317aa182c6318b2906be419c92a8f7d1e5a06546b28b71161e39ec79890729ccb399471450539b122e645cb8cc2a0cf0d7c5948a35162a294c6de509f966a308c71e8d5b178a374c71a860b1bce37846fb8e55146a) (ReplayFast.packedGroup 6 0x30345e790bd22da47aa5facc0d1a3e01ec5fa9194a17b1d246d98d811fea42f25bbcb51164e044478650799ff638d43058de7167a34e461190791a0e29ac8a38b77179e29ac6838c231a722cf459b91fd224e456c6958c0d1a2e3fec71a860b1bce37848b68c8111ee3db418689351bc63ca47938d55103231646de8ffb20f2451c2bc83c518ad36f68ae90fb0eae37fa5bbce3d146a2d443d58b77164e36f47868b471ab2439c6ff89b11e0d44ce2e691d91ab5449e68b8be71b66449c8f14ffb9ff6351c8998e911ba6416c7bb9219159a34f459e88751e313fee83791331ff647d462a8d071ba6416c7bb8e9124322cf45668d3d248a414c5e390c91c1a2d946118d4310ea43bc71e91a7167634fc85c5133a0de3fec8fa8c551a0e44cc6e9905b1eee3a4490c8b3d159a34f49229053178e43247068b651a72308c6a78a351c7a469c6a18be71a2e478c8ad88f71eda173449a92211bc63acc79351339c122cf285cca6b1a0e345c91a8d351e0d3ace3ab8ffa9d232cf46118e911c7a3acc5f790b9194a44ca759d06f1b8e2cf46118e911c7a3acc5d28a35157615843d58eb91ff63da48fa8f9f18aa41e46a18a6b1e1235646e490e7229a07dc69690fb1bfd3c266e38d17167a3acc5b28e55174a28d455d85610f563ae45a890791b363c341a98b47164e2df46b28f091a5a46ec6a38c3897db3b3c83f4c399bfe30e48b587469d233fec6a18b3723fa41bc6118ffb23ea315459e8f691f3e3a445f68d43179e449454f8dd320b63ddc69c91e322b641fc7e888f710fa2ae48298fbd1f71478e3a48e1b0e8e3f2c8f18d1720be488464280771e4d2fb65f38d429d23350c8378ffb23ea31545e78b3d1ed23e7c6e98b371a2e47f474883171fa13fee6e98b3d1ff63da47e88bed1f72376c58d92009fa3416c7ad8fd11f9e2b248af8e009ff741bc7148dd320b63ddc90c8acd1a7a3fec62a8c231f4238f46e990c916ca361459e8e291c1a412c1b48bcf24320f5482d8f7715a609f458d9245156e2ac477c4ad3a0a6376c3f38ba31dc610b418691c322b92b365668ad321b9470e43a8f199e36124c78c4ab1956234f27d0d0ef167b2cf47d051cf963a32e4088908f03463c12723c7111ae233f43828ce51c8d3e866e38d391b1a41a489b8ce11f422f0c8e78c0d06d2470c71483d51d0233e413f916d0e920e446d98d811cae0c347898dc71f4244dc8e783691d0245b46d9830d0722395c6c0874904fe33e48e18e29181a2f0c6709069245e3a3c89b8fa1239e0da4740916d1b6648bc18683911cae36043a4827f19f2470c71483d5181a2f0c6708b191972436c6ab8ea51dba34c405c81a318be3ec4302886522723862747cd2d1bc237fc7478c5f0e0a475c4b7919e9d1f38a425683d51d1e356479d4f139c1e36dc6f08e79163232e47898d1f24922c645e18d311e9a475a924cc5f24920c346068d591eda390c72c52499d4a02e40d18fb10c0a313c3b591389e2737846708d39244237fc68d8f1324921c1462f4f4d9ab23a9262fcc531aaa033c62f8f4d18b2338c2dc8b8523fe3e0a740cdc7238638a47d09137239e0da48348e811b660c34890922f166230fc86d8d56966337fc6f38d2d0c16367c8a48d591e7544866e38e811b660c346c0874920d2470c7148c3f1f4244dc8e78369181a2f0c6c68e0f1b6e182c73c8d9f08c245249248d591bfe3db47fa8e58a1b7356479d4e819b8e41a48e18d8d1d0236dc3058e791c6a367c6e99149230231fc5b24e819f4244dc8e7836917863a044b791fa9d03371c83491c31c5230fc7d09137239e0da46068bc319c2467c740830d0b9a436c6948dc7238638a48348d8d1a7244dc61f91211662371c7148d8d22422c648c09096966348a45b28d9f16622cb430590c71bcd436e82f8ceb19de347c83e924d1faa18fc86d900516ca2e246bf8e2923022ffc6e992389aff34b45538dff1b3e11849244c3f9b8e32e46598aa71b3d470e7d09137239e0da46068bc319c22fbc69c8d1723fa341c8e18a9d1e523c9c3ab88852046467c1548d71187e3e6c18685cd126a08846d98fbf1afe488456f90251af6456c4328d5f2156164c5de8f631a7602b42e451cf9b8e3e8489b90691a7236346118e3d239e308c71e8b1d22822b847d08c231c7a45045738af71bce182c71a8dd317de44dc5ae8dc918fe4532570ce29197204446949096a39f36dc3058e791c6a2b9c6e991cf163a32e40888d29212d473e7148d1716ba29ac63f8ba5229a2df472190ed1b6632b48b68d9e9b9329ac6838d17182a30847b38b9b1ab6386c8b64af7984638f489b8c15146a3e845e18de115ee308c71e9141163a32e40888d29212d2bde7148d1716ba341c5358af721ce34d46ff8dc902da067c78c4d57999212b46ae51419b8e308c71e8fa120d234b48a38de11ba6416c8a08ba51aae37fc8e78dc720d234b47d08c231c7a37848a38dd320b645046ab8dff226e30545e18d1716ba341c5358af71a6a372451a816d033e3c628e7ce29239e12b45708b7c9b9331644428ecf1e4e41f42b481cd076223dc5cd919f1222372257bca6b1a0e345c6f0923520be2bdc3a4856918b241f4794816d1a5635545f94d57a26e162c03d8d57226e347c5d28a53146a33a48748b7d22ca40841858ae10c820eec5878fc11d6e10b400f8f9919a2)) (q (ReplayFast.packedGroup 6 0xc345118ec2a46b341c68b8bcf181a3c9c91a8b3b0e8e18a48984bfd9a0e44dc68b8bcf181a2fbc61191e322da44cc910875721fe3c9a584cd49226e38ec8528b51161238a468b8d0717fa38848dd8db31d9e138c6fe8e4321cd46ee6e38ba5214a2f0c8b68a532376341c83f8e3b09c6444c79387470ad22a8c8a98adf189637cc7628b06a37737f47648dff0c1646ec6cf8b7d113645228a7cd17182a19f42719234a1cf37fc8dd914c9c43341c68b8e3b214a2cb45998c7f1ba638d43058ec909c63c9c76787470ad23d946178eaf178638847584bfd9a0e44dc68b8d491c7642945fe90e70eae3c9c5e1916d14a61d1c83f8aa322a63a146258b0703ee226c5be8ba522962cb4599914f0c163abc76486eb1d612c1e6e38b51214a45248f58f0f1b3e374c0cd860b20a61bac7644b09822243f28ddc1f7237535266e3913718462c7471e8c0d1c76352476185cd061a2c245838b1324560da46c690a522da2c6458d8d2d1cf22a9c8a38ec91b3e374c613909d1fa237fc7ea924d1b121bac83f8ceb1a0e417c7148d3523960b646648e5b1f71332e3468fb89a93371c5848b071626308c58e8e3d1b1a42946a48ccb16322c6c73c91471d92374c240905b1eee414a6a4d137181a0da471d830d1eda0aa48cf8d1b20ba3524859522b981a0da470d8db31b020c347b68ec31cb2346c858905d1a9334d46a44e3b9c762d748f951d3a3e6474c9158b649c772cdc6a14f9d9b1a371a54fca9f18460fe46f08de6953f182c71a4cd19596379c3054acb95a238d46e94ad195a22b2c86e4aa395462a7c6684ccb95462a7c8ae4c4b9996312a6f2cf9d1bc947ce8f98b651c76371c71491f319362d9461191b31c7a1b948528d8d1afa39e45538ec91b6e451c6e3906f174a308c8d98e3d0dca356461a8c23236638f46ac90fc986b2c545a78b4d229a2df489b8c3523f231d433e8d9f194e315264dcc23236638f46ac8b5121f935f66be91cf169e2e1a8f9cc23236638f47148b1d23e6356463f8dd3228e32e469490969d7b32f49294f2f88c23cbc64d8ebc994f33e40148bc304fe329c84051b3a36636145b250a59846429471e8ffb236647f27fdcffb1846429471e90791762451c59e8d6f1c52495465c8cc71d7e432259ecffb1c6a182c6f38b3d195a08146278d3f1846429471e8e311846429471e8da71a7230446078d7b1f1934e66d385cd1a72308c7fa8f8d1af6347c8254e318cce3dba68fcd1f1c6135ee7fd8e350c16379c59e8cad040a313c4968c23214a38f43ed82211af617347df830d04fa34fc83c8c091d9602bc31b8fd51b1247d475f4d39967a308c8528e3d1a7241a470691fd24aa35bc6c38b631bf6345489c85cd1b4e3d9c9108d42a2733fec71a860b1bce41a461190a51c7a49546b78b3d1c1a32b41028c4f1a7e44e26c3cffb1c6a182c6f3906916ca39546c38c23214a38f492a8d6f23fa2cf47068ba5195a08146278b7d1aca3b4c3ed8f9a9b0f41a47fd8e350c16379c6ff8b3d237632b469f8c23214a38f470691fd24aa45346b78d871ece369c5e48ee29b0f49547fd8e350c16379c6ff8b3d2376453468a8c23214a38f46b78e0d195a08146278d391b0e17349108d42995b41a46568ba516fa2b0c7fd90791762451c58c81191a524252656d06924aa3fec71a860b1bce2b0c59e91bb1bfe34645b08dfb1846429471e8d6f23fa41e45d88cad126a378c6b891ea9587308c8528e3d20d249546b791fd167a38347fd90791762451c71a860b1bce37845618b6116ae2d9c6fd913d1a2e32b418685cd126a3b4c82f8de30eae34d403d8d711d0e323c6408d5512220f1401a8abb18b2315c2bc915c995b495461190a51c7a35bc8fe8b3d1c1a0aa47cd4ed39ff638d43058de71bfe49545b0913d1a2e37ec83c8bb1228e308c8528e3d1ade47f46f0830d126a378c7698d71190232b47728d47033e3a1c4888c589dcb2cf47fd8e350c16379c6ff89b116ce2d8483c8d391dca39448ae8c8921523afc5d14ac3a0d249548a68c23214a38f46b791fd227a2b0c5e491fa958734e461190a51c7a41a492a8d6f229a34548fe913d1c86338459a8d0d174a2df459e8e0d1ff641e45d891471c6a182c6f390ff17922c645618ebf1e2234543ab8f27195234a47494f11a44217346c38f9b1dc6313c38a87e70c0a3c4480290dd15ba41d292acba51ff641e45d891471c52495459e8e291ff641e45d89147197237bc63a8b191d7e2bb460f4def974a38a47fd90791762451c65c8def16f949560d29254a3fb2d9461190a51b0a38f2834cffb20f22ec48a390c919063afa852d06f1ff641e45d89147167a28d45a887ab22c22dc478681f716fa2e9485290c9196a3afa83ccd431ff638d43058de7167a34e46118b3720f238a48348d3f04fa1eac1028e3d189e47f48928bcf181a3b0c18685cd044236cc8008fbf1af638148a38cb9169237fc5fa8ff5217a30248cf80230cce24b48a68ecb015e18dc7ea8b76a0d32cdc83490791c522cdc1ea8e65181a2f3c8928ffb1c6a182c6f38b3d228e32e45a48dff1a3e47f485e8bf5034a008c5be8ba5165e2b3c56a8ad715b22ccc8e08ee71bae34f47c48aad1dc13e2669a8c4f20be1dac7c44b77a29e3ac2702cbcf19fe06d4702907e9ccb3fec59e8c231cca38f45bb9146a3fb25bc4ec919ea17b) (ReplayFast.packedGroup 6 0x348aa9103093e42c26ddcca9182a474c7308e1722064792654d0a5184632a471e8dbb1d923b543058b511c6a374c54e906f1b8e332c60090a51b763b243058e3518aa33fc66f8dd31bfa378476a91d3178a2f547208b371a8539065f791371a2e29ac8bf8e411b3e01bc0038f271e52351c40c8e3918b23cb400687391c36357c83f91ff22d2324425a91071962397254ece29153a31fc5d24dbb999636ec7148d0318a2474c59a913719c2345c2718f27240e1d1c6fd91531a9a35126ddd06f199630046118ca91c7a1b946dd8ccb23a62f145ea8c23195238f467f904d22a2374c71a860b1b6e2d4454e8ba5165a2ccc7578f651c363604006908522aa14d47c68d4d1f0e2eac0da906a9ecb33fc5e2908120fe0ec437590851d623d940065151a09a332c67f91d3178a2f546118ca91c7a45446e38ccb19fe308c6548e3d0dca474c5e28bd51c3636040068b5b210a45546db81950a6a3e343058b611a9a36847c38bab22962df432091f8a2a345448408d43076231fc8428a9b1f9136ee62a8ebf1c6a182c6db8b51153a2e946dd90cd033606d47584ccb9b8e308c6548e3d19962d446db8d8d1cf22d3c58e8e3b184632a471e8ccb16a236dc3058e351ba631fa71dcba5223e2df408c8d292129332e6e38d8d214a332c8378c01184632a471e8b1d214a38ec60d860b154e379c7648acb1c5231445848b371a852c2689b8b091a2e315475f84e31dfa2b3c56a8b2d16664334757912f1d613bf65b28ba51caa447c77e91eb189e33f479381cd1e1e34c408c8d651172048c4968eea9e1f34a484a4ccb9daa36dc3058e791c6a374c665906f1b8e2b2c7148c011c6a3154683904d184632a471e911f2292367c5bd916c999731fc5d24b7b89c63b3a565cc23195238f437291ce9837306c59b8d42983741bc60d8c011c6a31546e98acb184632a471e8b7b1b8e44dc6118ca91c7a36348528a6b161239e4764905b1eee2f0c6118ca91c7a2c745f68a3d0dd62bac7e84b7b9c521b940888a9d1b762e940cd8acf15aa2dec8978eb095d7414c0cd8ab71e162bac6654c1ba0de38d46e9905b1eee300462a8bc31596308c6548e3d163a429460d8ec914a643f47878e2903362fb43759052983738d46118ca91c7a294c8378c0118aa308c6548e3d163a3c146a78c1a953b308c6548e3d0dca408454e8b7c97db413468384e317d930066118ca923be38f2720ce3b1c8236cc5e18c1b19fe300260dcdc7184632a471e8d8d1cf22c2459b8d42a1c339046d990e096b7308c6548e3d0dca2d448108a9d16fa31fc5d24a9d984632a48748e3c995341bc8528bc9195238a463a8a9d1daa36dc8e8860b1c6a374c62a8b5b18360c346d9916d1e96368a60dca9d1a86429476a91d1181a2f248d98a231dc52a7683790a5195238a46a18b3718ea2a745ad8c551c6a182c76491d11bce3afc5ea8c0d19c22f9c5e491b3184633dc63f8c8116ca118472a8c1b061a17347208fd5249a42745c28ba71bfe2e3485680351bc22f546708c211a3635946af82e71a023dac62b8fd1150e3162856d19f22aa340469490ac983741bc8528ca91c52350c63a8a9d16b6315471a860b1d9230348d98a2321112d6e5ea8d43181a2cdc5f38bc923660da467f8e6116b52a766e3906f195238a46a18c75179246cc6c690a5153a306c73c91471d92374c62a91d11676368e8898fd0983732a47148a9d1a8631d45e48c1b1b4630348d990a51d9247445118ee3061a36cc8649167184e3afa6d1c60b1c6a374c63f4c1b96ca460460d4a9da0de32a47148c75153a350c6068b37179246cc1b48da30e92386c6d98d81061a3db477191311cb242c45d787e720e1368e6e38d4306d232a47148cbf1a4e30345e491b3214a45b46d188f71e963db46f38ec9061a17347ea924d213a37fc66482d9201a35745b29181228e2a9c6e98d9f23963ee469491b49b47350c1b4916d181a2f248d990a520fa368c6738ceb20ba371c5e48d4306d2368c8b68b371a9232a47148d8d214a455c6e9905b216e3ddc73c8aa71d92367c37591cb18c63a5c86e505da0ba3d2c6f38ec9138618a46ff8ee321f6457282ecc0d19c22f2482e906120c624d47b68ee30e2a396480290b1175e03a48354a9d98aa3afc85b9146a2bb45741864f4b9b8e36343058e791c6a367c7168dd3245232664e88fb8a2af451c65c916d190247ac53c8381078a455c62b8c9910563d2a85bd0c9174a382c85b8b7c9e0316f47804ca99a862cdc65491b321fe2a72654cdc720de35bc8d98d8d214a32a4764860b1c6a350c59b8be31cf22ff46d68c54995332a45f18d429953138c8d98ca91ade46cc91a8d42995332a48a38d43213633f46408d29245132a68378c551a862c5c8d9909b195236ba5f1cd0317aa2f8c6b78bc923662f9c59b8ce11a2e303481e8e61233e36d45f391b3184633da6dad1331abe36d44ac8cdc9a170c3472085cd1a2e33846858d031ca62ea46af4be397c635bc5e491b31a862cdc68b8c0d21fe39342718757204648848cf85cd23b139368378d171ade46cc7938d031a0e33f462a9147190234a49144be39a8631d47148be31a162f248d98e4d162e345c6068daf1b5a485c6548e7297c746cc18b8d43166e43fc5f14da99b523c9a858cd1b216144c689b8c0d19c20aa438a919f1a1a3f1a59dcc0d1b66))) (q (q (ReplayFast.packedGroup 6 0x34567938e871a2a345c7e685ab207148b66f085b71bfa00fc59c8b35178a353c842800d0e72301c5f48c151d5648b46238fcd1cc23d5a603cda720722de46038c051eda3122764cc052071453e38c914ea20f37846118de70c1637548f6910699a337846684de59bca37866f08c2387f2429683790a518463b243058e35196a38a48928c7518a9308e61191d11c7a44949298c7f1d7a3afa929cc2323a2494c71e4ebd996a3af47145253a4a632d45b28d7d228e2e9471486e523e632a46a18c1521d245345be864123f232048858b9b0e71494e8378cb51c52449462a8cbd24a547466a18cb51c5231d465491d102ba304465a91f3179241bc8928c551c6a182c6f38ebf195219f46c691d102ba304465a8e29061a173449a8d1f245a381c6ff8f3518fe453472791d1195219f460885cd20be33ac6dd4e4fa28e008c727923905b20d047e84bc997923b8a6c6cdc720de350c59b8ca90cfa351c8e88c11196a47cc71491251b1a47ec83783eb10a2147c6a18ca90cfa351c8e8815d182232d471491251bc237fc62c8cc918f2033c5b28cbf1aba3c7c1078c551c2e008c8a38bd11e4a173482f8ceb23c947ee6f3860b1c6a315465e820f17923cec8fd85cd233e417c6558ceb1e3e39845a58e79163e3a8a70bcba5196a38a4654914d16fa385c0d29146997f32d47149125197a32fc75f8fd0996b41bc6e390a5196a36348d98e791d9232a46288d43185e1734892914718aa308c8a291df1c7946ce6548c23236638f460891d31a0635bc7308bc517aa350c5f38b3719c2345c8a28d0b233e356c6d38d77170a388c8a151b3a0de449485291b31d92182c71a91df18a946ce8d98c5123a62cd45f7913719fb345c6ad51b398a232a46178d429ab71ce4681910b1e5a356a65acc8320de308c65a8e3d1ade46cc8928ca9214a315471a8f3b0c1617347648c2f1a8532d665a8d42a3d738b464c90ce996b41bc8529125196a00fc62a8e350c163b2475f8d4f1a6632a463f8b65174a447c8f58cfd23ba453a65ad125196a3afc8b08c7f17494586529906f1a6644948b090ed196e447c8528cb518aa38d43058ec91d7e416c7bb8ca919263c146cd8b7d162a2d3469f8119226e425433e908f249a2b44717834120a5423e8928ebf1fa14936251924ca1db447c876908f16fa41360d18c92996b32d492951259b8e308c8928e3d214a4134764860b1c6a374c7c18d8d1cf231fc5b28fd5196635f27eacdc7214a4134764860b1f06363473c8c23224a38f471a8dd318fe2e9488f91491b3e33e45b28ca91faa1d241c88e1b1b6645a472b8ff91afa09fc8ee8ecf1ece0c5c4428f8f215e1c145fc4fd59b8e42948268ec90c163e0c6c68e791846449471e8e351ba631fc5d2911f229245b46cf524d88463ee2892cdc7214a4134764860b1c6a374c7c18d8d1cf232a48d99125179e46541868db322da367c914924d1faa3d2c8fb8ddb1fa13bd62c68fb8a09b350c5e1904d1dea32a45ae91f3184647bc71e9195061a3f5492685cd182238a4889916d1f06337c8fd867d17ea417c6758cef20fe41f4375863f1f8e2afc7978b65229a46046e98da31b122cac7dc858d21c946068a3918123d53cbe8068f2e96bb41346548d071a862cdc5ae914ea3df413477a916d1f0638a48f78dc7209a3bd48b68f831c52359c6be8ba5154e367c81086e5169e35345be50218dca40848748b7ca3df2d9463f8dd3228e04448f54d4d8c8247e277ad04d18461d246d9830d1dea38f46a691ef1aea3e0c6f08bed1f021d225f6ceb117da458c56a8acf184636cc1868ef51c7a1d248268f83147a47fc8b48c7f20b2452c6e98c69154e184c91490cf1902044467c8b7b1c512fb65f68b1d228d2fb66e98c7e9a9b2e946a68bed1c521b9481090e916f92fb68268d0716f535f671486e51af92c766118db3061a3bd471e8b1d0722395c6c08749178632a44a7904d1f06337c5f68e290dca32e408891cf211e47ac58a8b4d1a6209fc67c91370cfa317c6e04d75984636cc1868ef51c7a360400987491aea2f0c654894f209a3e0c5c486eb0cb23bb462d91ff22d22fb40578fc31c522e4c62790e3201a37fc1638d62989f371c71486e5163a2d945d28d4d1afa40846968b7d189e1c5c3ad8f049b4b2c6c74b8a791b4a3ee26a6cca9169e2d348a6922d226d3bd665491b321bd3e068ff8f80976b45a439c8bb495d72b4482d8f7715d53f168ff8fc49f073e0c67f8bcb19be3bd48e98bd518461d2470d800d1c463cb47e68d4d1a2a43147e24ef59f0632cc67f8bcb23a62f54654907d1a860ec460a917b21093f165c28d771f8932ce5358d429f073e0c59b8d429f072f5467f8e291f0644dc5e58d4f18460da471e90a5209a3b243058bfb19653cbe6ff90e29967371c71490e923a6442c8428d9f1a62065465980351e5e19045be87c922953e0e6549137182a33fc5e591d317aa337c8528f83226e33fc8e98ca9184636ec71e90e91dea003439c91531d0a48b48a6910321c53bd689b8cff1796474c654908522aa0ec48cf907d245a1d227c1cec90c1638d46e98f83195244dc60a8bef19fe2f2c8e98bd51846003470d8da720fa31fc47b8ef51eda38f27c1d08522aa0ec40ca919f20fa346c3a48d811aee2e1467a8f82a207305467f8bcb2206386c8b591531d0a444c8068dfea207) (ReplayFast.packedGroup 6 0x335c6f18f271a2a33c48c54de18b6e37f2661cde11985445e6f08ec7222d414e66890529b8f37846458dc69b27371c6f08d929c53371c7198e2903ee2ee28accde122b143068608dc69ef742947bd4d2d9bc234b46e34c2398463b72707cde11c1d3a666688e989bcf37846f34c5598aa41ba871cde121c538de6118e369bfb37846fe4de59bca334469e4d9f9b3e371a6d0cda11b8d2dd65ba92011f7140b66f0906f1bce182c71a8c54982741bc6f08de70c16304c8168c130dee37846818bc51bce182c5da8be1166a3472816ce3518aa40b46128c4721022cdc69250819bc233fc5e28bb519be311c6628d4f17aa42045bc8b391bfa28d47018c0d1cc2468468d8a9b1f8a42143a485cd1b2e41f268ec1b51bc233446f28dc71a3a353c5e28d0322fe337c6258de70c162ed48c18dd517aa3ac47e88c171ece37f413e8ef91a7a356c5bc8c491b3e35cc603800d16862d048428d291a623bec5548c569ab7337c6818bc5176a2f5468b8c151f8a356a68ecde11a9e34748708a351bf934766f08d4f1fa23d9c51a8dfc9ab71d2468e8d5aa1c3340c5e28bd521c239d45c4917b1e59304e60986f71b4e344a609d06f1bc2379c3058c131bc22f146f3860b1a062ed45f090391a3223fc6fe8d29036a37846688de51896379c3058dd51d62488c6f08cd11bca312c6f3860b1baa3ac47b08dab038a2adc13e8ca51f3234f477d8aab1e0d488e7078b1b248a488c69e4d19984637846688de51b8e40e459b8cdf1896379c3058bc51a062ed45ea917f1a3237845e28d0322fe40e45ea8ccf184640e459b8bc51a062ed46998bd5134a2afc76e90d72112340c5e28d830dd612ac6a9907e999f37f46678b8922f63cb47c89084999f37846118cd11bca337c6258de70c16340c5da91831baa2f547588ccf21ae36ac0e2827d1df23b746518ca51a7a33645579060999f37846118cd11bca312c6f3860b1a062ed46ea8eb119be34cc5ea90891636336476e88c116fe333c69e8b0f0b7a34a47a94d199c1e435c76e8d1919b22afc8308dfd243e36ac69e8ca51d9242146948bd89827311c71a8c55184a304c59b8d249827308c6f08c47184a304c91b8e031bce182c5e28cff176a375471a8dd31cee33146998bd516f200a45fd8dfd22aa35940da89a51d62441c8308b2916a247b4878502d9a26369e5b0842f2341304e59a8de11896379c3058bc519fe2ed46ea8cdf198a2f545bc9081182637846fe8cc516f22f1467f917f188e2f5400687391c36369c8168c9720fa41fc9219251171218fc79952519c1e23dc87792511c05490e6118cd11bca37846fe8bd51d62334c9218edd16fe34f443a8f1b1a7e09f41af8e0f182a3fba609d155210a468468d8c131f8a1d241d8907ca20f37846f3860b1baa34cc7588b2916e2066c70789a5220d30966128c2b23413c6e78387fb1e3542066628b79178a33fc5da8cdf17aa42046f08b39198a2de46f3860b178a33fc5da8dd51c6a374c6238d3317aa003454d8e1b2342444c83f8da31a6e1bac7018eb116522bac8448e0ea103455484291a11a36304c7e28749076241f27b0cd33134a4222764ccdf001a3b2439c4bd997b23682557cf07155e34a47b04abf99be34642ed8f270e8e15a4764ce1b1f8a347476450399bc240e40da8de119a237946258de70c162f146818bb51baa3ac47b38dfd157e29ac0fc8b79189238d41af8dd32102427c69e8d291b7d420669989a521112afe6f08cd11bca308c7b38dfd1896379c3058bc51a062ed46ea8eb119be460c5ea917f182e09f477c8d3d157e37846118dfd04fa337c70d902d20fe334c66c8edd136221d47834abf8e8e34a477d8aab1e363c1c6a389b1157d40e6707903911fe29ac0fc90811bf940e60da8fd0a1032de48778c48a1c306d47e8cde119a237945e28d0322fe383c66f8c4b1bce182c5da91831baa2f547588fd1178a340c8bf8cdf17aa4384003908119be003439c8e1b19ae462c68e91132072345468b85db15be357a840cf2d210a0ec4840874920e23a6c67984e31e4d3f466fe8ef9248a34f2830cde11bce182c8308fd09ceb2e2466f8d03178a1bac83f8e75171a3a6a7c8ccdf076214d47c8915aa2f7337c006873922f6386c8c58d1d20712afe7938d191db93be66118b7f1ed22dd476e8cd918d1305e6f08c2319a237945e28d0322fe3d9c6fe8c4b1bce182c5da8dd51d62337c6998bd521122c6c66c8edd16fe34f42de8c171636337c6818bc517aa386c8ad8d1d0762421439c917b180e40e41af918b157e3be260bc00d1e5a421469483b10a6a3d4c8ad8abf1f231d246c0918b1f8e305c7c8517b982a45ea66ccd1919b22eb46af85689ecf37846688de51b8e2f146818bb51a66312c6f3860b11fe45fc4d290891ece23fc8c38e1b1a3a308c66f8bc51a062ed45ea90fb1dba45ac68c90391ab630147e251879846340c47f874709c63c9c68c91871db93d9e69e8f671bc2379c3058dd51d622adc5e288ff1c3634746948eab180e066c5948f0a9ecf00343a38f2d210a34c42718f671d0e3e346aa8a9f1b3e374c1018c5707023f42755ceab19f942266f08de70c16441c830ce351ba5402672a8c2b201235928bcc03f22f133ae68c8baca45b37846a78b35007e16dc8bc8dfd245a33ac6818cc5188e2de47ab8c150cfa057483089352111)) (q (ReplayFast.packedGroup 6 0x379c6098f9d1cf240b46398d590c162c648a490d91bce3e7473c8d071712356458c8de70c1638d46e9924d231e42547dc898b156a3d4a5c4cb891d61436671a8dd31b3e33e45c48eb1249a463c84b90951f7204ac08c8ab5235a43645b68c9c9713383c5c48d5922922c645e18cdf1bce182c71a8d9f1ba609fc8f590611d121d241c88e571ba234a484a8d3118a63f0c5c18c5d1be230ec7e68d0d186e36e2639cc131bce3e748168e7918e630947498de718263e7473c8d91238e353c47f8a6b03f237f46248e55164e2d443d58f0d16e231128e3cde70c16364471a8dd318263e7473c91c71bce182c8048e551a0e45f43a483911c36395c3a38fcb1c361d1c6f3860b1c6a374c68b8f271baa462418b90609bab2c649148dd51b3e35c46b24fcb9f9634a458c92291baa367c7238d64a2fb379c3058e351ba645f45c3918920c1471e8e3865920c13a4e6f3860b1c6a374c6918e93238e376c8304c2598e6379c6098f9d1cf240b46129009188e483c53581f9244e1d246948b871891483e6f3860b241e367c6949228984b31cc6f38c131f3a39e4816860b184a379c7ce8e790c16420c71a8dd2a10740b48418d4f14d607e46928e031a524132841ce0f205a2f346f3860b210640b47078b89179a348c60591890cb24182605d02d1a0e337c6f3860b2452367c907916d1816301455987491f8e463c867916919de37347dc50839c06420c1868db322fa48948309189245148968b6922518dd309671a8c251ba6328c91b8e031a522d3a651cde70c1638d46e98e0f179a304c7ce8e79194648a45a78d9f1c0645b46c590829d27379c3058e351ba63a4c32c90609d272c9c65b8c991d26371c84b4c9991de32628e3d189238d31160fb8dc29b23379c6098f9d1cf236446a788ff14d607e46fe8d251c061eac5598b27188936466c88dd3153e41fc877874916723f2a6c8cde718263e7473c8d91231219648304d919bce182c9148d9f1a0e09fc8b687490722386c8b487471b222c646938e2d1cd63ee469891b51e8e308c67287571e4d364632c9060a1df3644877507f953e341c5e6907f1a4a1bac87751c798fe2c6465b8e2d219e3a4c7dc91c723223aec7f48624989331248214b879caa2c646f3860b245237546cf8d6504fe2e1c74481f7219e4182651d1890cb241825a7cb191baa43640fb8b4f212e463c6518fb915d23ed2826cab31632375484a904d1bd146267168c9898e7379c6098f9d1cf240b43058eb118e6311c71a8c251ba6462491b8e03249a2d828c4cde70c1631cc71a8c47182640b48c48c4b1bce182c71a8dd3188e304c7ce8e791d62383c5e18d9322da1d246d99169061a47dc5b091951c052d865928dd521b22d840fb8e33231e2ad47dc4e339c6638a45a79097212a04ac64e4dd58232226c84a4c7398e640b2758cc4b1bce182c7588dd51ada495a639cc4b1bce304c7ce8e790c1631cc5bc88ff1bfa321471a8dd296f3312c6f38f9d1cf2182c5bc8e351ba6414c6c98c85185237f469f819b179e345c683916d1c361d1c5884bcf966a2f3a5bccde70c1638d48c44c73966a312c6f38c131f3a39e43058c73201238d46e990531b26483c6a788ff14d607e46fe8b791892294c88f835f1b3531ce6258de718263e7473c8c731a9e23fc53581f91bfa34945bc8e03223e2a7c5298dd319d6366a639ce0f1896379c6098f9d1cf233043058c731896379c609860b21be383c683914ea1bf37f486f8dfd1a2e2f0c7078d071896379c3058d1f13f61d242b4907f1e4e334c0a58e351846374c5bf9052a1bf379486f8e0f182a345c6838de70c161d2470d8ec322d2417c3a38e031baa34d47938f291d62351c40c835f1ef6142c78a50dfa2da364c71a8dd298e738d46618dd320a6364c8b687491c3636cc8b48747061a47dc639916d1b660c346f3860b16f238d46e990531c1e437c7018b191bea447c8c79097212a437464f8119025646b455a8de916da3eb2639cdfd18e637946df835f1e76380a5e7ce551a0e2de462484e3179e39c46b48b591aca048c6309240956f312c6f3860b156e37645c051899896379c7ce8e791ba6414c6c98c851bfa45b43a48db322d20c348fb91891c6e3dbc55b8b51033645d27b7ce030cce01a47b74c29956e2c646148fb92406108c7808de4a1df37f48778e03181a345c5f48be71a0e2f0c70491e322da41f489988f724423db43ab8da8990b414c13e9245156e30a46f292031f71364668b8d071c361d1c2718f26a41f2f0c7078d0719be45b43a483911c36395c3a3920f1f9620bc7238d90a41f45a468b8c151ae23f146868fcc99d70d7c8294c739bfa33ac6394d939bce3e7473c860b20a6367c6c9920f1f71347e60a8de70c1645a468f8dd518462dfc7584ab391362aca675cceb16fe308a6c8cd911f993b0e60a87491a2e417c6d9830d1d861a3c6424dc783ee4362559c1f71bd131ce6398ab31b8e31a2609cc1321c62b3c88b915e9827304c6f091791d4d37866f08c25188e331459b8d24998b379c3058de1184a311c6628c1316f22ce465d8f5719ee430265dcea71825378637b8de118260a6c8308cbb162e36ba6f0cc131d4e37846098de70c16340c5e28bb51baa3ac47538d4f17aa48ec83086c519ae379c3058b21195e36849164b219d622c846d74cd7a182442c00687391512) (q (ReplayFast.packedGroup 4 0x280c59a4b97972e456474c860b23063dda696cd2d0f922cd256ecadd16692e5e5cb8b3497332e6459acb3518ea304a59acb351d62379c3058e3518a93ac67588bcd1a46304c7058cb9212e04440118dc31bd2380c58c8cdf1bce182c71a8dd31bb6418464c908d245234c46cf8cf904fe48dc3a483911b0245a472b8dd11e8e314c6728ce31f863f1462e8c0f1cb148de91b916ca12f2c646098cb91a52425a758cc131d6232e46f3860b242238d46e95211a4223ee49268ab523a92cd659a8f9c9b87370c72a4f9d9bce3e748168e791796312c6ac8b9097972f2c6f38f9d079a39e26accd5921fa304a625cc4b1bce182c71a8dd3221637f49228eb10536418460983d518963da421691c31bc949169228b1b16ea3792885c1b51d622c6c6258de70c1638d46e9910b1b3e482c8e68de51b4a3a5c77a520b934a41828e6cc13239a482c9028fb89797379c7ce8e79036a379c7ce8e79179633fc5da860b1c6a374c63f8e0f134a4222885d10b04fe3a8400650fd96a243f2609cc13190631ca609cc131a5931ce6098c732292379c7ce8e791ab247aa8a4d1491896379c6098f9d1cf231cc6ac8cc11d622adc6f3860b1c6a374c592924d212e327c84a918f18523ee48d6801b1f5947ae6f3860b1c6a374c8f5865920c13eb60958faca293) (ReplayFast.packedGroup 1 0x5cc846716692e665cc8add1a5a379c30591591542330c5cb8e351eb6374c65b9210a2b3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000040080060000004000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000040080060000004000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  exact peel_all [8,34,47,58,66,103,106,114,134,161,162,175,186,225] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b81,b87,b93,b112]) rfl
