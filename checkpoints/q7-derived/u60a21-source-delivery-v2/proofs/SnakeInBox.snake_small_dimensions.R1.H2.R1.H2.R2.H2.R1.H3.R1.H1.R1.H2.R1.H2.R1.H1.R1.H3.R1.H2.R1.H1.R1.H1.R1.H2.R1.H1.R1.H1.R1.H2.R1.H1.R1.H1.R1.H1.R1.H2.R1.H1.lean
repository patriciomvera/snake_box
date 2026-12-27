import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56498907)) (.fork (leaf 473577759523) (leaf 4456849))) (.fork (.fork (leaf 55530505183301) (leaf 1049828770395719859609753681960)) (leaf 58383297))) (.fork (.fork (.fork (leaf 58384713) (leaf 1247918824308831417896466317432)) (leaf 4506061)) (.fork (.fork (leaf 136905641205941) (leaf 990414902064898750246649167888)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 732911281978507899821858521096)) (leaf 4342093)) (.fork (.fork (leaf 56548065) (leaf 4325753)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4309289)) (leaf 140202833862815)) (.fork (.fork (leaf 122609976598687) (leaf 4374849)) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 466194883345)) (leaf 70926084153425)) (.fork (.fork (leaf 56122029) (leaf 140204444672215)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 4522401) (leaf 1143923699357457876775989264462)) (leaf 35736342749201)) (.fork (.fork (leaf 14844279480323) (leaf 56302275)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 62127843418185)) (leaf 4309361)) (.fork (.fork (leaf 141304224751841) (leaf 445120127705)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 478275953455)) (leaf 131407277777123)) (.fork (.fork (leaf 68727597867061) (leaf 1105924)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4407751)) (leaf 4424105)) (.fork (.fork (leaf 55531042021381) (leaf 139103322218709)) (leaf 579))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 432904823479)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 5021876)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53328528777233)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 51407077454) (leaf 53328528744465)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 435992208065) (leaf 136904298930391)) (leaf 46843117578)) (.fork (.fork (leaf 29138736029701) (leaf 437468783299)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4571551)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 55614063) (leaf 438945358537)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 53598585) (leaf 53614971)) (leaf 136905775440087)) (.fork (.fork (leaf 113809185431687) (leaf 4456841)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (leaf 53331750395977)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 85221748859011)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 57809787)) (leaf 4342043)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 657)) (leaf 100615582834823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 931005867666333557036501631032)) (leaf 30238247673863)) (.fork (.fork (leaf 122) (leaf 124807791796355)) (leaf 653))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 50467438656)) (leaf 4587977)) (.fork (.fork (leaf 4530727) (leaf 97318390292525)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4440549)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4276601) (leaf 43435608825863)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 135805324288227)) (leaf 4456961)) (.fork (.fork (leaf 99509359501333) (leaf 1158785629363652716749034913876)) (leaf 54172095))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 139105066262651)) (leaf 4506055)) (.fork (.fork (leaf 44535523156041) (leaf 53286355050)) (leaf 4571537))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 693292364427837482149534138376)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 4374789) (leaf 4268551)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66527500509225)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4342041)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4260111)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 69826572574823) (leaf 105015105872015)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 442032743119)) (leaf 4473315)) (.fork (.fork (leaf 112706183635021) (leaf 66526963769429)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 70926084087873)) (leaf 44535388905541)) (.fork (.fork (leaf 140204578660475) (leaf 1064700371882249584611597336622)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 120406925860891)) (leaf 55401045)) (.fork (.fork (leaf 623) (leaf 4292891)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4374847)) (leaf 72022507970563)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 119311441666201)) (leaf 69827109511255))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 817101480593356630685620125706)) (leaf 635)) (.fork (.fork (leaf 57465681) (leaf 16516702610843853027)) (leaf 56138415))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 4424137)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4489725) (leaf 4465183)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 17044242358287)) (leaf 4407703)) (.fork (.fork (leaf 457201197817) (leaf 4563499)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 140203773255855)) (leaf 4358463)) (.fork (.fork (leaf 16079734143533146123) (leaf 585)) (leaf 757673105447744466510940487698))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 70922862583841)) (.fork (leaf 4522457) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 4374827) (leaf 139105067032699)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (leaf 68725718556749)) (.fork (.fork (leaf 68725718556701) (leaf 1247920940039705221737177874552)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 95119232573485)) (leaf 4342105)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4440571)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4374829) (leaf 4555259)) (leaf 4530727)) (.fork (.fork (leaf 69827109511271) (leaf 137997098901595)) (leaf 460288582399))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 55530236715013)) (leaf 48934106505241)) (.fork (.fork (leaf 35738356211743) (leaf 4489645)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4538837) (leaf 4571565)) (leaf 4309253)) (.fork (.fork (leaf 53330676293663) (leaf 113810124972175)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 96218744414351)) (leaf 141304358772929)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 58219437)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4587983) (leaf 85214097530899)) (leaf 110512261111943)) (.fork (.fork (leaf 4506031) (leaf 732911281978543932467369508872)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 106115288703145)) (leaf 140204713140347)) (.fork (.fork (leaf 134702591025205) (leaf 911196409186092210183895384112)) (leaf 4571547))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 467671458581)) (leaf 95111849811981)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4260209)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 12645390409731)) (leaf 4227373)) (.fork (.fork (leaf 453979579121) (leaf 21442020302851)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4522393)) (leaf 114912724066449)) (.fork (.fork (leaf 123709085556881) (leaf 4292941)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 136904298930389)) (leaf 52883652708)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 1267728283084220674327277469824)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 68725987057749)) (leaf 4555181)) (.fork (.fork (leaf 124805644050563) (leaf 57629541)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 51132995575837)) (leaf 141304358985975)) (.fork (.fork (leaf 141304358985951) (leaf 4571571)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 78624276406403)) (leaf 461765157637)) (.fork (.fork (leaf 53332287348809) (leaf 4309327)) (leaf 130305886822477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 478410187567)) (leaf 123709085196433)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 85222151577731)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 452637237995)) (leaf 129208120270947)) (.fork (.fork (leaf 99515801968661) (leaf 125908377215173)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 41743278143)) (leaf 80814775779332)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 625)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 53385567)) (leaf 136904835801289)) (.fork (.fork (leaf 4456905) (leaf 118207768879239)) (leaf 66528440164439))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 437737251523)) (leaf 123710025212113)) (.fork (.fork (leaf 4440533) (leaf 1084509830141125496230477217846)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 42817151055) (leaf 455858856691)) (leaf 69823350956063)) (.fork (.fork (leaf 68727060930605) (leaf 119311441272983)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 43354087511)) (leaf 787387293610801321311109234718)) (.fork (.fork (leaf 113811198697607) (leaf 457335431929)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 441898509007)) (leaf 851768033450251791294591041608)) (.fork (.fork (leaf 56482521) (leaf 85218258296859)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 134702322573365)) (leaf 593)) (.fork (.fork (leaf 131403384938639) (leaf 136904835670185)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 54139323) (leaf 4292961)) (leaf 53332690001951)) (.fork (.fork (leaf 117111747322053) (leaf 16516641038191779955)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 56335047)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4358513) (leaf 461630923525)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 931005867666333557035696324664)) (leaf 4358525)) (.fork (.fork (leaf 631) (leaf 4309321)) (leaf 99513654485043))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 734096635537178628)) (leaf 437603017411)) (.fork (.fork (leaf 107211712913411) (leaf 46574649350)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 4227393) (leaf 4292929)) (leaf 43432789811215)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 464584073995)) (leaf 1064700371882245078263190896686)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 47782756376)) (leaf 645)) (.fork (.fork (leaf 53795217) (leaf 4522395)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4538779) (leaf 55531042054213)) (leaf 114912858317001)) (.fork (.fork (leaf 53959077) (leaf 56924943)) (leaf 62129856897103))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 140200551833775)) (.fork (leaf 583) (leaf 95115071037483))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 26)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 226)) (leaf 57645927)) (.fork (.fork (leaf 57662313) (leaf 4358443)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1044890913106860332580175134758)) (leaf 57449295)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 72019286745091)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4456871)) (leaf 439079592649)) (.fork (.fork (leaf 439213826761) (leaf 54843921)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4456897)) (leaf 57039645)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 57990033)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4506029) (leaf 4571553)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53332689936415) (leaf 4366867)) (leaf 57731139264581)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 125906229502117)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 123709622509781) (leaf 1242968575382764907675556167798)) (leaf 141303956300009))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 140204578824415)) (leaf 454248047345)) (.fork (.fork (leaf 4407711) (leaf 4407695)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 136904835899593)) (leaf 130)) (.fork (.fork (leaf 4538769) (leaf 52642485)) (leaf 4596271))) (.fork (.fork (.fork (leaf 467537224469) (leaf 911196409186092210184164016176)) (leaf 58384717)) (.fork (.fork (leaf 4292907) (leaf 53025075)) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 87421577519247)) (leaf 72019286728707)) (.fork (.fork (leaf 4473317) (leaf 67627817787491)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4227401)) (leaf 4588001)) (.fork (.fork (leaf 129207986053219) (leaf 112713163448397)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 97318524526737)) (leaf 69827243729007)) (.fork (.fork (leaf 31339772813353) (leaf 97318390276241)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 470893077275) (leaf 123708011454623)) (leaf 58006419)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4440525)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 139104933028021)) (leaf 58186665)) (.fork (.fork (leaf 58203051) (leaf 139104664461493)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 762606125262424593148619816980)) (leaf 138004616012003)) (.fork (.fork (leaf 100617059360903) (leaf 53975463)) (leaf 110512261177481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4522487)) (leaf 48856629288)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 50064736314)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 452503003883) (leaf 128108474425541)) (leaf 464718308107)) (.fork (.fork (leaf 4440475) (leaf 4587987)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 24740957921293)) (leaf 56531679)) (.fork (.fork (leaf 72022507954179) (leaf 454113813233)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4588005) (leaf 42280214599)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4432411) (leaf 62129454243913)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4456873)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4424097) (leaf 55630449)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66527500738633)) (leaf 4260193)) (.fork (.fork (leaf 141304358969569) (leaf 693292363247137775041065943048)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 55810695)) (leaf 124801482793059)) (.fork (.fork (leaf 124802288099427) (leaf 136904835915945)) (leaf 4522389))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70925010280481)) (leaf 39035280089091)) (.fork (.fork (leaf 138004481728715) (leaf 1262776220732490710621275799678)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 1030033819615609698666218192928)) (leaf 55204413)) (.fork (.fork (leaf 57056031) (leaf 70926621089889)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 62129722662957)) (leaf 98416693764227)) (.fork (.fork (leaf 4522451) (leaf 4473303)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4456937)) (leaf 4522421)) (.fork (.fork (leaf 53205321) (leaf 53332287299657)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 54368727)) (leaf 4522491)) (.fork (.fork (leaf 118208171548823) (leaf 51129505521691)) (leaf 68725987057741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 463107498759)) (leaf 123710025162959)) (.fork (.fork (leaf 4325683) (leaf 14844950634499)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 56695539)) (leaf 62129454227497)) (.fork (.fork (leaf 127007083520135) (leaf 4506057)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4407707)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 647) (leaf 70926084202601)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4440523) (leaf 1109252612881106658073752371264)) (leaf 985462536780692576485103419406)) (.fork (.fork (leaf 655) (leaf 109410601984131)) (leaf 80823165411331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 14 3 (by decide))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 54483429)) (.fork (leaf 70926084202545) (leaf 4473257))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4358523)) (leaf 4210959))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (leaf 4497955)) (.fork (.fork (leaf 99509896388629) (leaf 58384737)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4227453)) (leaf 123709622493385)) (.fork (.fork (leaf 54663675) (leaf 4292989)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4325757) (leaf 4391293)) (leaf 106114751766673)) (.fork (.fork (leaf 53332555767837) (leaf 130304812884013)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4424081)) (leaf 70926889525345)) (.fork (.fork (leaf 442301211343) (leaf 4522453)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4465183)) (leaf 4588031)) (.fork (.fork (leaf 112707257344069) (leaf 124806046703747)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4260121)) (leaf 68726792233005)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 53332287348821)) (leaf 4309293))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 16084238292916330507)) (leaf 53330676293649)) (.fork (.fork (leaf 76425118900227) (leaf 127005338427527)) (leaf 4374825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 44025258081)) (leaf 4555201)) (.fork (.fork (leaf 138003407790235) (leaf 57072417)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 48933972287513)) (leaf 124808194449539)) (.fork (.fork (leaf 58384725) (leaf 88521357615247)) (leaf 69826975162423)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 26941055115281)) (leaf 4210967)) (.fork (.fork (leaf 4571573) (leaf 62126769446957)) (leaf 4227357))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 140200686117023)) (leaf 141303956283625)) (.fork (.fork (leaf 58384693) (leaf 4276569)) (leaf 53746059))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 51129237069837)) (leaf 455456154355)) (.fork (.fork (leaf 4227361) (leaf 107212249784323)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4407683)) (leaf 4587989)) (.fork (.fork (leaf 4235779) (leaf 4588033)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 99513654517813)) (leaf 62129453998121)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 99509359386645)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 70926084202577)) (leaf 140200686117039)) (.fork (.fork (leaf 85214097530891) (leaf 473711993635)) (leaf 470356140827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204578693311)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 4391269) (leaf 134702859460661)) (leaf 1030033819615609697566438064160))) (.fork (.fork (.fork (leaf 52828443) (leaf 69825498701903)) (leaf 4210987)) (.fork (.fork (leaf 54430859288579) (leaf 23641312026627)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 84122371432583)) (leaf 4424161)) (.fork (.fork (leaf 4243837) (leaf 92919001325703)) (leaf 53582199))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53332555735117)) (leaf 464315605771)) (.fork (.fork (leaf 120406926319643) (leaf 633)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 64328208916533)) (leaf 141302345244833)) (.fork (.fork (leaf 135805190037703) (leaf 140202833862863)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 42951385169)) (leaf 443509318355)) (.fork (.fork (leaf 4325729) (leaf 66524279119897)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 29140078338053)) (leaf 54303183)) (.fork (.fork (leaf 4489679) (leaf 4571575)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 55941783) (leaf 62129856716879)) (leaf 123709622509769)) (.fork (.fork (leaf 105015642808479) (leaf 106115288703129)) (leaf 66528037642343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 134702322065461)) (leaf 138003407855771)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 443375084243)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 96216999387271)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 50601672770) (leaf 1208304440598833875863278780520)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 54319569)) (leaf 35736342732817)) (.fork (.fork (leaf 21441483431939) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4456857) (leaf 4456951)) (leaf 51944013910)) (.fork (.fork (leaf 437334549187) (leaf 4260113)) (leaf 4440451))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4456929)) (leaf 121509793341517)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4227369)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 54696447) (leaf 88520417992841)) (leaf 639)) (.fork (.fork (leaf 641) (leaf 4571583)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 54893079)) (leaf 53778831)) (.fork (.fork (leaf 4587981) (leaf 1109271653573455062323789299776)) (leaf 4506089))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 451026428647)) (leaf 62128917192777)) (.fork (.fork (leaf 4211023) (leaf 4489665)) (leaf 138004481728683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4227345)) (.fork (leaf 99517816021045) (leaf 55089711))) (.fork (.fork (leaf 129207851573347) (leaf 58384753)) (leaf 4399639))) (.fork (.fork (.fork (leaf 154) (leaf 58384719)) (leaf 66528440279095)) (.fork (.fork (leaf 106113677861009) (leaf 55040553)) (leaf 673482905652448238364382052360)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4260217)) (leaf 4538783)) (.fork (.fork (leaf 4374801) (leaf 141303956299993)) (leaf 4456865))) (.fork (.fork (.fork (leaf 58384681) (leaf 137997233135739)) (leaf 114912455172233)) (.fork (.fork (leaf 128106594902153) (leaf 125909316690019)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 47830433718279)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 136901614280873) (leaf 4489633)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 475054334761) (leaf 136905775440055)) (leaf 121509793849421)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 106115557138605)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1242968575345848894931856703606)) (leaf 122606352326811)) (.fork (.fork (leaf 62125695672361) (leaf 53331750395921)) (leaf 4301323))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 48934106603545)) (leaf 87421443301511)) (.fork (.fork (leaf 4227405) (leaf 1188490447982663666200514658400)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 57730333745223)) (leaf 58384761)) (.fork (.fork (leaf 4506083) (leaf 109411541508227)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 4506095) (leaf 53328528793617)) (leaf 128104447402121)) (.fork (.fork (leaf 54909465) (leaf 34638307581975)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4334095)) (leaf 4227449)) (.fork (.fork (leaf 47834058006599) (leaf 130306155323469)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4374811)) (leaf 4260161)) (.fork (.fork (leaf 4325697) (leaf 713101823203226734181224775704)) (leaf 1005262323854377006304043515926))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 470624609051)) (leaf 4424149)) (.fork (.fork (leaf 17043571204103) (leaf 123705863954585)) (leaf 4456943))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1138976170883411369896697168012)) (leaf 4538785)) (.fork (.fork (leaf 443643552467) (leaf 53762445)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 827006209981051255601953849358)) (leaf 99517413531813)) (.fork (.fork (leaf 100617059377319) (leaf 827006209981051255601953849414)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 43756789853) (leaf 39058595863)) (leaf 66527500640329)) (.fork (.fork (leaf 62127843385361) (leaf 33538661785629)) (leaf 42414448713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62128917192721)) (leaf 4424129)) (.fork (.fork (leaf 4571561) (leaf 65427989127267)) (leaf 4456927))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 48933972287557)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 34636696870935) (leaf 97318389293101)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 55417431)) (leaf 4391241)) (.fork (.fork (leaf 58384665) (leaf 4555237)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 100615985504407)) (leaf 136904298930377)) (.fork (.fork (leaf 136904298930329) (leaf 70927023824991)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4522489)) (leaf 101716973658265)) (.fork (.fork (leaf 4588021) (leaf 127008828350631)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 118210990497927)) (leaf 56171187)) (.fork (.fork (leaf 66526426865689) (leaf 4555261)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54628696190)) (leaf 139100905971885)) (.fork (.fork (leaf 106115691372719) (leaf 15971647750865510403)) (leaf 4506085))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 101717107974297)) (leaf 122608365592731)) (.fork (.fork (leaf 4260169) (leaf 53332287348761)) (leaf 72022508003331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 56627600613383)) (leaf 4506001)) (.fork (.fork (leaf 4407791) (leaf 1163730740281207899548793618518)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 460020114175) (leaf 85218258280459)) (leaf 134705812644067)) (.fork (.fork (leaf 95115071037453) (leaf 53332287234073)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899473287231209766920)) (leaf 24740152582149)) (.fork (.fork (leaf 92918464454791) (leaf 16084304263614980227)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1188499817268455151218130681952)) (leaf 130304007577645)) (.fork (.fork (leaf 52212482138) (leaf 89619258433539)) (leaf 61028197523471))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 139104127590573)) (leaf 35737953558581)) (.fork (.fork (leaf 67626206978075) (leaf 87421577420827)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 56679153) (leaf 4309323)) (leaf 127008023060679)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 18144022454287)) (leaf 112705109794829)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 1134023806189564056888371396682)) (leaf 457066963705)) (.fork (.fork (leaf 4522423) (leaf 34636696870927)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4571523) (leaf 466060649233)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 136901614297269) (leaf 138003542139035)) (leaf 136903762043081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1188499817268455153417690808416)) (.fork (leaf 83022322917507) (leaf 4555257))) (.fork (.fork (leaf 4424185) (leaf 119311441764563)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4391291) (leaf 688339999733882083300511727622)) (leaf 99509627953173)) (.fork (.fork (leaf 575) (leaf 1049843277800703140339202981928)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4243757)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 4489697) (leaf 4358445)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)) (leaf 123705863954577)) (.fork (.fork (leaf 57613155) (leaf 58384705)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1193447346517305449837751713954)) (leaf 4432411)) (.fork (.fork (leaf 141302345490653) (leaf 1257824460501553204927940493436)) (leaf 4596271))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 846815668756404478836625522758)) (leaf 66526426865737)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 443777786579)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 141304358985967)) (leaf 35737416605737)) (.fork (.fork (leaf 4473321) (leaf 105015105904783)) (leaf 4407803))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 119311441666247)) (leaf 436126442177)) (.fork (.fork (leaf 123709622509721) (leaf 931005867666333557036501762104)) (leaf 54729219))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 871577492225609515379708264480)) (leaf 95111849844781)) (.fork (.fork (leaf 40132468775) (leaf 112705378295821)) (leaf 56892171))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4342021)) (leaf 4440531)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 112707257475149)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 1064700371882249584611865968686)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 42334217707533) (leaf 851768033450251791294591041560)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 57285435) (leaf 673482904471784551806394269704)) (leaf 4391289)) (.fork (.fork (leaf 137997098901619) (leaf 57432909)) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 89619526868995)) (leaf 100615985488007)) (.fork (.fork (leaf 53565813) (leaf 119311307448473)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709622395033)) (leaf 4440573)) (.fork (.fork (leaf 58022805) (leaf 53332555702301)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 38521659407)) (leaf 4325759)) (.fork (.fork (leaf 4276505) (leaf 577)) (leaf 57269049))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4506059)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 70927023611969) (leaf 1030033818471898054197563752480)) (leaf 66528306044981))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 66526963769431)) (leaf 55073325)) (.fork (.fork (leaf 4571585) (leaf 55237185)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 601) (leaf 134702322327605)) (leaf 54876693)) (.fork (.fork (leaf 48051224604) (leaf 65427854876743)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 767577834835439091427274178582)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4292909) (leaf 767577834835439091427274276902)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 42145980485) (leaf 67627683438643)) (leaf 120407194820635)) (.fork (.fork (leaf 4342091) (leaf 455321920243)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 70925010083873)) (leaf 122609439662223)) (.fork (.fork (leaf 66527500754985) (leaf 66524279136309)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1084492905179650891422031331382)) (leaf 87420906365063)) (.fork (.fork (leaf 56187573) (leaf 643)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440556167885)) (leaf 96217938911367)) (.fork (.fork (leaf 444985893593) (leaf 44535522664463)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4571543) (leaf 30239321546759)) (leaf 141304224555201)) (.fork (.fork (leaf 53331750035473) (leaf 136904835899561)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 39192829977)) (leaf 4276533)) (.fork (.fork (leaf 66526426882073) (leaf 56154801)) (leaf 4456953))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 679)) (leaf 139103322218701)) (.fork (.fork (leaf 61029808365639) (leaf 812149115899509319876720754696)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 5014111)) (leaf 434515632827)) (.fork (.fork (leaf 105014032031895) (leaf 673482905652448238364382052364)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4588009) (leaf 53331750363153)) (leaf 121510330736837)) (.fork (.fork (leaf 110511187435657) (leaf 56515293)) (leaf 136903761928345))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 792339658304644129070137147424)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4538849)) (leaf 54122937))) (.fork (.fork (.fork (leaf 4563499) (leaf 127008962797667)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 55761537) (leaf 29139004465157)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 114909770817673)) (leaf 4505993)) (.fork (.fork (leaf 55528894341157) (leaf 56875785)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 990405230067978467210733617168)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 56628540153895) (leaf 47832447000599)) (leaf 4276553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 133)) (.fork (leaf 101716972740661) (leaf 140204577906811))) (.fork (.fork (leaf 450892194535) (leaf 841863304062557166928214507588)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 140204578791547)) (leaf 4407731)) (.fork (.fork (leaf 4473267) (leaf 137996964618331)) (leaf 4211007)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 58384657)) (leaf 106114751783085)) (.fork (.fork (leaf 7194383321030331514884) (leaf 103915728511021)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 4489723) (leaf 72019286777859)) (leaf 4342049)) (.fork (.fork (leaf 123709890896077) (leaf 737863646672391243276268879882)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4243813)) (leaf 37934560485379)) (.fork (.fork (leaf 44964896879) (leaf 76424849481731)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4424189) (leaf 475188568873)) (leaf 57088803)) (.fork (.fork (leaf 53008689) (leaf 46173003905)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 476665144109)) (leaf 66526426767385)) (.fork (.fork (leaf 4210971) (leaf 127005338443943)) (leaf 58384669))) (.fork (.fork (.fork (leaf 54352341) (leaf 70927023743041)) (leaf 629)) (.fork (.fork (leaf 57416523) (leaf 54499815)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 55990941)) (leaf 4555177)) (.fork (.fork (leaf 55220799) (leaf 35736342749209)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4276485) (leaf 112706183602245)) (leaf 98)) (.fork (.fork (leaf 137997233119323) (leaf 35736342732825)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 57252663)) (leaf 138004481663099)) (.fork (.fork (leaf 4473237) (leaf 105014032031887)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 138004750229731)) (leaf 4276521)) (.fork (.fork (leaf 4358441) (leaf 66528305913909)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4276531)) (leaf 66527500755017)) (.fork (.fork (leaf 140202833862871) (leaf 67626072694811)) (leaf 4227333))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 57596769)) (leaf 107211175518211)) (.fork (.fork (leaf 136905775308983) (leaf 69827109511223)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4440499)) (leaf 4301323)) (.fork (.fork (leaf 131403384971431) (leaf 123708011454617)) (leaf 4391281))) (.fork (.fork (.fork (leaf 53926305) (leaf 4473305)) (leaf 4473241)) (.fork (.fork (leaf 58399683) (leaf 122609439694991)) (leaf 53401953))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 127005875364007)) (leaf 46734143692805)) (.fork (.fork (leaf 95111044505613) (leaf 4588003)) (leaf 53942691))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 116008879808643)) (leaf 46732801122309)) (.fork (.fork (leaf 464852542219) (leaf 48934106112023)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4555189)) (leaf 4309265)) (.fork (.fork (leaf 130303739125805) (leaf 42334217674757)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 55450203) (leaf 92919001391241)) (leaf 4325661)) (.fork (.fork (leaf 4374813) (leaf 135805726941411)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 58384765)) (leaf 665)) (.fork (.fork (leaf 4424109) (leaf 43431850270727)) (leaf 599))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 48934106505287)) (leaf 45501833335)) (.fork (.fork (leaf 4407767) (leaf 66528037642313)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4473271)) (leaf 5014110)) (.fork (.fork (leaf 70927023349823) (leaf 4538775)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 43891023967)) (leaf 4456879)) (.fork (.fork (leaf 4538777) (leaf 70926889590881)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57826173)) (leaf 101716973494325)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 16408554645524209763)) (leaf 55056939))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 460154348287)) (leaf 55253571)) (.fork (.fork (leaf 70926889607261) (leaf 128107668906183)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1010224359954776731096469012504)) (leaf 615)) (.fork (.fork (leaf 53330676293661) (leaf 4424089)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4325659) (leaf 123709085573325)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 95117218521101) (leaf 1129071441495734758279226654792)) (leaf 4555265))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4342033)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 123709622493337) (leaf 127008827564131)) (leaf 671))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 29139004497941)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 53823291506) (leaf 120406926254107)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 141300197744801)) (leaf 4456887)) (.fork (.fork (leaf 4571529) (leaf 112706183602251)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 881482221023039860632889884708)) (leaf 445254361817)) (.fork (.fork (leaf 112711552868493) (leaf 112705378295877)) (leaf 18143888236557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 114912858316945)) (leaf 56908557)) (.fork (.fork (leaf 58384741) (leaf 688339999733990172990103502854)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (leaf 52229017165851)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 72018481422339)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 1119166712108022117865006071876)) (leaf 80823433846787)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 114912724066501)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 56629748359175)) (leaf 53332555767885)) (.fork (.fork (leaf 4522497) (leaf 141304224768237)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 451160662759)) (leaf 85214231748619)) (.fork (.fork (leaf 56628540137479) (leaf 66528037642341)) (leaf 4555235))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 945862961526514563876414799934)) (leaf 123710025179351)) (.fork (.fork (leaf 57105189) (leaf 58039191)) (leaf 4309291)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1124119076801887445271303995462)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 461496689413) (leaf 70927023808609)) (leaf 4268551))) (.fork (.fork (.fork (leaf 476933612333) (leaf 55974555)) (leaf 67627683438675)) (.fork (.fork (leaf 18143888236565) (leaf 7129)) (leaf 141303956185305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 35738221977645)) (leaf 55530505150469)) (.fork (.fork (leaf 109411004637315) (leaf 4243717)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 136905775325399)) (leaf 57731273482279)) (.fork (.fork (leaf 44) (leaf 57219891)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4587991)) (leaf 56631493189671)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 136903762043093)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4407727) (leaf 124801482776643)) (leaf 58384685)) (.fork (.fork (leaf 4588027) (leaf 99517815234611)) (leaf 4424141))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1129071441200555326253214793800)) (leaf 4391263)) (.fork (.fork (leaf 88521357598865) (leaf 4243741)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4292893) (leaf 4342045)) (leaf 69827243532351)) (.fork (.fork (leaf 53332690018391) (leaf 99509896421429)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4505987)) (leaf 54494462076)) (.fork (.fork (leaf 4473239) (leaf 141303956119769)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 38790127635) (leaf 51132727140421)) (leaf 124802288115811)) (.fork (.fork (leaf 70926621089897) (leaf 103916265447477)) (leaf 141303956119745))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 70926889590897)) (leaf 4497955)) (.fork (.fork (leaf 49796268086) (leaf 40266702889)) (leaf 473443525411))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4407687)) (leaf 137997233119347)) (.fork (.fork (leaf 127008828317795) (leaf 4440501)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53188935)) (leaf 54532587)) (.fork (.fork (leaf 4276503) (leaf 53221707)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1025081454921766890906921844766)) (leaf 4407743)) (.fork (.fork (leaf 464449839883) (leaf 110512261243017)) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4391245)) (leaf 473846227747)) (.fork (.fork (leaf 118208171532423) (leaf 970595771292620742025836265480)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 66524816023605)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 45636067449) (leaf 140202699514015)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (leaf 4407759)) (.fork (.fork (leaf 44535388905489) (leaf 649)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 1238016210762704572061983604852)) (leaf 4358529)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 871577492225609516479219892256)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 91818415939715)) (leaf 91818818592899)) (.fork (.fork (leaf 70926889525313) (leaf 62127843434573)) (leaf 250))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 54155709)) (leaf 52822711)) (.fork (.fork (leaf 55269957) (leaf 1010224360840251973481320742936)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4456911)) (leaf 114912724033613)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4260159)) (leaf 54680061))) (.fork (.fork (.fork (leaf 56367819) (leaf 127004935774343)) (leaf 47833655336967)) (.fork (.fork (leaf 121509793800269) (leaf 140200551833759)) (leaf 18144022454295))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 54548973)) (leaf 68727329169461)) (.fork (.fork (leaf 130307497500845) (leaf 123709085556937)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4260137) (leaf 54712833)) (leaf 35737953542169)) (.fork (.fork (leaf 31339638497305) (leaf 47380054034)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4243755)) (leaf 29140078370853)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 46734412161093)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4473337)) (leaf 4407799)) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 55531042086981)) (leaf 4571545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x389c30b80dd1c1a314418d4e0d8f5a185c5b1869d01ba27647064e279c3e185c06e8c55063538963d68e1f84d6388e4cc82b5164a38847118c11182e387a711ce23068e227c4cc83bd056a2dfc04c8d130b41388e08e853f144a37cc6078a791a1634342d08b7f0eda0ef444f4e219826306470fcbc11be629e470ec9211449386e1b5845f0a09386660a8c1b10f207fa70bc4fd07f204e445e8bc70d7e03e458181151429385627e8d4517ca00dc3958e138e8e314418d4e11982a306c5e08df314f201c451289211c1f12ec2d04e0d8e8e38146a18ba10b420ad404c4e0b856e01ca703cb211c0d38263b48e079176135a702ce0518a20c6a702c7471a820c6c6298b7e9c0713bc67588d29c0333b46788dff89de37444694dfd86ee33b45288dd309dd37ee65d83769bf32d3c6fbcac91beb2f3c1f34df3900e1ae26f8c81d0c7d37be4e2863e9bdb074c31f4deb8e2a18fa6f4c2e90c7d379e465863e9bcb13a431f4de3808218fa6f0cb8f0c7d377e3eb863e9bbb0a6431f4ddb8c7e129c1084dd98c7e0cc41084dd78c7e241c1084dd58c7e28241084dd38c7e190c1084dd18c7e10a41084dcf8d621d526e6c27f0ea9372e43987549b9324143fe863e9b8f24141ea863e9b8b24144d3863e9b8724142f2863e9b83294c4824dbf84ba24126dec04b120936ee5cb89049b731f7c4824db7932224126dac5c1120936ce48a89049b6314cc4824daf822224126d6c84b120936ae48286330a4d36a648282030a4d369e48287490a4d3696482831f0a4d368e48285190a4d368648280f70a4d367e4828b830a4d367648283a50a4d366e482897b0a4d366631f822d0205365e31f843d0205365631f801b0205364e31f8bf302053646482890d0849363e482852d08493636482810d0849362e4828a11084936265a187549b0f16343aa4d8594ca1d526c1c6a30ea9360643287549aff121c3aa4d7d80ba1d526bdc4610ea935e63aa803f065d35de3aa8b8d065d35d63aa87d5065d35ce3aa85b3065d35c63aa8185065d35be3aa8a87065d35b63aa8297065d35ae3aa8889065d35a63aa8b11065d359e21280c5120935962128b4d1209358e21287951209358621283691209357e2e981029abb06a40814d5b954e040a6acc6e90205355e15d81029aab22940814d538986040a6a8c0a10205353e59681029a9b1dd40814d4b8a26040a6a4c10316ee28126a3c103073a28126a2c1030b3628126a1c10314e628126a0c1030d66281269fc103122e109269ec1030a6a109269dc1030226109269cc1031432109269bc3f70ea934d62128615020534ce21281e5020534c62128ae1020534be2128729020534b651184249a57196c2124d29845e1092693c43f084934965fa84249a4720fc2124d218816109268fc9e908493476212816d0001346e2128a6d0001346621286ab0001345e212827900013456212886b0001344e212848f0001344621280630001343e2128bb30001343621287f50001342e21283cd000134262b782109a0f052c1084d058d1e0842681c465042134065c9821099ff1f6c1084cfd866e084267dc211180e18fa67cc21110a218fa67bc41d042133d61088b070c7d33ce10883270c7d33c6108851f0c7d33be1088b890c7d33b610883ab0c7d33ae10889830c7d33a6108899b0a4d339e10885cf0a4d339610881a70a4d338e1088aa50a4d3386266832e99bf02bc1974cdd8f060cba66dc359065d336649a832e99af12bc2934cd5810e149a669cb1b0a4d33463af8526999f0cec2934ccd921e149a665c52f0a4d33260878526998f284c2934cc58c9a149a661c7450a4d33062938a77120932fe29386b7120932f629389af120932ee29385ef120932e629382d5120932de29384d5120932d61088167140932ce1088a67140932c610886a5140932be1088273140932b6293831d000132ae5f1832e995306cc1974ca7955a0cba652c6f5065d328e161832e994322b41974c9f89960cba64ec32f01061d5264dc32f16261d5264cc757065d325e19783330ea9325619785290ea9324e19781070ea9324619786450ea9323e19782170ea93236197842b0ea9322e19780090ea932261978c050ea9321e19786390ea9321619780fb0ea9320e27f832e9903189c5024c7f95e6281263ec73d140931ee1898a0498f323c45024c778a1e281263ac0eb140931ce5b98a0498e31efc5024c6f90da2812636cbb5140931ae3fb8a0498d30f3c5024c67940a22c40814c65940a02b40814c638f022812630ca051266040a62fca05025e040a62eca050cde040a62dca05089e040a62cca05004a040a62bca0517b2040a62aca0507da040a629ca051392040a628ca050c12040a627ca0502ea0002626ca0514ea0002625c32f076e1d52624c199065d311e54b832e988b1b641974c4385560cba620c895065d30fe259832e987b00040488a049877000458e8a04987300043b28a04986f00041a08a04986b17540004c33835a0002618caa9000130be3768000985b0af40004c2b91520002614c4470001309e0008567084930960008a470849308e000868708493086000803d0849307e00087d30849307600089870849306e00085b1084930660008a850849305e00086c90849305600082950849304e00084a508493046000807f0849303e0008b0f0849) (q (ReplayFast.packedGroup 6 0x3eb631e8d2306553eae61f8f0107c631ce0e08c7305a13ea66f98a25023a389c2ae88bd178e1afc07c8b03022a28527d3ce2516fd3e965b186170aba3e8e45e8a15178e3e8608a86bf160603e27cfcd0b0b413e765d08e351f371a7446d831a9f330b6c7cbcbc70d7e03e45818f95822a28527accf5918193e4e791833914d63af40c54f91884e3dfc1024f8f994a3c0425e82d09f1b10b40bd8a7a9f173ba45004f8992222c9c47c4e0f983a383c7104f879d4a0d24498849a9c0b0fe43f384790d3a2d8c46d88311c093db67898d8102c63db27c2c71114013e0e6888d171c193e06137858b11f23df40244f7f95e208927b2cd3707523ddc7b28b009efb39846248cab16d6026c13d4f7b9e4e21a40a68ea3019d3de67368e6903223bec3b585b69eef34dc6e7853b0752258a7bace671916312465586c700fa04d413d89271cbd3dce20f8c0c9ee325345b24f6f92223b947b6c1c313e93dae6c08f1f06422c041dd80bf011209441504f698896137a7b3caf108593d965b2894d18013d8e31286509ec3204c1684f5f87323d764a682589eb71f047acc41f00253d5e219858900193d566068f53883e2ff2718cd1b1a2e2dfc60e8c591c42168471884bb1c0a2a7c4188f510fcd38d66288c530e8e2dfc4188e349ea32d8c34e4f4f82720fe470f88db0c2e20c434e855d0e8e07fc62c8d0f16fe3834712cba105693d2e33d8f4b147a079c7124f4b9c9a07fc15a8f4d9a1e34547064e499c923d346fe850504e239247a58f3d14a236746d48ddb076633bc7a18e3f0c561f0c24a87010aa6209c46a8155197a0cf27a6ca511bb60ddc67a83b29c7f1bac71f4f4b94a2375c6ed88d319e60eca6feca511ba6375c6fe8f3d11a633ac6788f489bfb20dc2b282e50e260dac22f8dfc9e9313bc1bb8df51e8f0dac22f4f459e7a234a724ca51035636746d48cbd067a055446a88270aa61c0424a85151c92103a7a1c2e506d6117c28284850d422da45288bed1ba63d062b2871309dd3cfe13080d3139e28ec45c8bbb16f218ac3758e470a8e103c28a84950e02154c41388d502aa32f419e4f3d979e20626facdf5039d37de6fb80c69e7727647124e1f81ba387a711ca611c453ce64038abc9e6f02ec5a34f358f1a0d7a799c93b0aad3cc633b82469e5f115c0184f2d97c220b2795c3f513ad3ca630881e29e4f2b7c3934f2585ea2362791c4f901b13c865ad87a69e3f0df44ae4f1d8afa056278dc471009d3c665ce87e29e2f0ee44ca4f158b8e066a789ca990db53c4615888989e1f12dc04a4f0d8236287a785c65704553c2621c80169e0f2fc441d4f05880a278a781c62103dd3c0657587369dff0c2c4754efd8c36381a77dc1eb1c0d3be65728e069def1cc47034ef58602381a779c8e51c0d3bc6403888e9ddf381c26987549b1336247034eed8ce6381a775c2431c0d3ba62298e069dcf00b47034ee597ba381a771c8291c0d3b861f98e069dbf274c7034edd8c1e381a76dc1df1c0d3b661a18e069daf381c48d8e089dab381c08b8e089da7381c50e8e089da3381c32a8e089d9f381c1148e089d9b381c21b8e089d97381c00a8e089d93381c5f78e089d8f381c41c8e089d8b381c2018e089d87381c46287549d83381c27187549d7f201c0464ebd8ec2381a75dc80714bd3ae6403869a9d6f201c23b4eb5900e16542124eb390ba3822758c47f1c113abe02a8e089d5b2e9c7044eab8fd63822754c3c11c113a9e7048033065d32ae6558e089d4b3824417832e9d472d747044ea18f52382274fc37f1c113a764af8e089d3715fc7044e9982b6382274bca5b1c113a5634b8e089d2709947044e9188e63822747ce07107a3822746ce07080e3822745c9e51c113a2670486231c0d3a1e70481f11c0d3a167048aed1c0d3a0e70487391c0d3a06704830d1c0d39fe70488ed1c0d39f6703850b1c1139ee70480e71c0d39e67048b6f1c0d39de70487b91c0d39d670483911c0d39ce7048baf1c0d39c670482fb065d39be70488dd065d320e6418e089cdb382418c8e069cd7145c7044e6981e23822733cb7b1c1139963e28e089cc70e847044e6192ee382272fc807046d39767038e090f1a142c311835f11c2204272dc7a50c1619c445c82cf147606444e78a6b09e6022272cce1702c1395e4ac8cbd0679395625584ee9ca7381c4cb845313f61e1c728c0131c9f107c2f34df99bf237d45e7803b0d0a0dac1bb82e5039e20647004e0b926238246558ca71c1538c61fc8d1b1a2e344471688db16fe1a7460e8e210fce38c42d04e4d9c4a387c30b89d916c6037434e8ba11c09392e6d48a510f8618ac72386a10a0a392c6fa8bcf1bf2367c17281cf1c7220641d98e010a2a0ddc2078685060a05940d58e489c970dac22f8cbb06ed39263bb8e3c9c8f367c3758e3e9c8b0bd446c8d8d1b2228ca721cda1114e049471e4e418dd6368471fc9291c7b32dc2344e3b982a306c60f8c2110f138e66fa8bcf19e633bc17281cf103237fa71bce1f18be317462b8e3718ba315c716831a9c6f2dfc6a0831b0e8e20c406e4e3596c638ce34e8ba09c632a7c25d4e2f97ca315c395831a9c5b387c1fc80dd11b620c434e87471742350c715c2b51c1938a65758737064138365928e0d181e304453c85a1013214fa706cdf3144a0474490809914f2305c2d04e279c3e) (ReplayFast.packedGroup 6 0x3c1c0a650e39afa3c043f285a91a6e1e3c78c90d11eb60812870cf231b22362c7fa8bc32047408c12c50df952a244286ed0a70321436e79b8cdb1f6543661728796a1af3aa406750d583b226fc58550d39b121d0c0bb89f4a1a3362c6c6827ca19f29fc84150cd85e22b6441381550aa60cf43808e4b0929432e777853b1b9e292a673cf27072609dc6738190a193362426489ad03f9431e0e38b4aa18b3c4c6c489f508ba18ba802c41f13fd395e1d9900f050206fc1ad802b0e46295472b88d51c964012861cdd11bae386e2778e1b06ed430660a8c11205d42fe45183a2a17b112c1e250bb99760dda71ecdf91b3e38f285ccd7f0386425a85bc55d1e761d1a7ddcfbb1db142d67278bfca167180465d907519d640aa858c0270eba2eda82bccb720ad420e7898d890bb614ec84150afa0ea33ac7a150ad9b0635046a181c3212e104c5fe83950a1a25b46068eb50e223e2a7eec1d91fb93fa66ed8a510d423fa428250118a36404420a50999e1e4262855c44b01a93fa66ec8fe8a1533af453587869fd33fa46758ced11a60ddc79e901d88be0b941b5504b92ea412c57d4fe9a03a3fa282aca6b1ff1339e6738c0920aa3ab406750a79d623022852c56509ca1c4c4e08e02a147298c4b58b3e9fe332ec65b8ff0a14322e4099509f86da002c67b509d945a18aa84bcd89212d426e6e28dc90ddd42664c9895aa12f3c4c34f89f4a12b362c6c6886ea0eb41bc28284850d422da4528907506ed38061728df51e7a380283dc75d20f5424e6d08df91c7942467918c08a11f2fb43cb80cea11b189410d508b8b8a2442844ce470c5541e63ee9078a013402419e50879e66230a842c701126e0a8282acdf70f2e37d427783771ba6415280cd01914a1420e2f98f8d0e85420650a89190c6d41fe06784ef1bea1e5a6fdc48516d22fb46fd507d80ea11745e1507b9dea20947e150798e2e3ec27eec37500c94126346841f01bd412e6d58e4314a2412c6758ced20de412428283b30d423f7283bce410c55412e4ba8afb1c86180465d904b1e860ecc7eece411fb941266ec8ddb11a60ddc52889c110c61394824507597da375c839c56511a641c64e084e4a0df1804172836b08be0dda82bc5471bf21bac2348d9d20ad37f67a186eb0a8e103c3e185150c560ecc516904b114d339e7918ce69fa3194c7e84fcf840e3f3a806d00d00393d2e16d8f4aa01f403c18b4df99bf21dda724cdfd1c9141b63e0841f051537fe3008dfea0834104522506b96d22fb41bb4ff19b3e36a42348a5106ee04945f688a716d2218a7cbc2610dae14dc20d88fd12fe127c2fb8f971fe20d8c449869d0d260cf47c18e251c61413e8278bb6a0d30cf4833c693112541967778dcf1df6292c7c9837120c7107c34650619dd22b9c6c187871402417e4d4905d8b12000a7fec8270b263ff282dcf2d105634041225059990a314477f8c11181e13d45c389d10d9e23fa82bc37720ab2944829c45f2031414681c8ff8a09f14447e38b0aa09b3cdc353504b9baa376c277837714a21c4c43190498aca2fb45b45009892a4022823c9cf09e5411620788410a2a012424a827715720642821c5e9126d400680080d2a083234c81fc9c1118d339e6718ce7000940f6076903b82f6109a81ccf211fcd3e5e7cb8f4aa06f107c3e0501d99e237546ec8ddb09de234c80e8a50a06b1804272871313823802819c5651bff139438989c11bfd40c6188879a9f873b0c7e1502f9e3621c2816c41f16693d0e7a18376a0573d0c1bb502986c620c2813c191011217a41788553104d3fa67f48376a04b17a42a95023929a21f27ccc8271ff93e967a58fa51c463e6447c50219582105280fc31116e9407679e86a10e2614142b28836a037218c45350198a0a1a827cacf951605405e7778a4a9f333e2c7cc84149f173b047c5501588960d5a809c36302fa01e4385501182fa01e45604e099e1e3822703cb791775382625c889b1c1205a4703500f97f240361a78df9835637f66fe8df90609402e2c288f89ff3034c4e78ff91475402638081550aa6401e41388d49fdf3fbc3855005904e1254801c7010aa540064e7862b14761f0c45c849517761c0455c89750aa606444f9882700920bc424680889fff38fc4f980489ffb0bc40444ffb88be37dc0674ff98e022ae42a98191104e3fd4178833901113fde31287fe9feb2e4476b87d89fe723f44bf4ff196c6185c2ae8ac11fdf01e450a817d123218dc28d4fed8a3605f403c4feb889606ba7f4cdd51bb613bc70dca511bea386c3504f979f2e0b6a7f3cd3f1b22365c10c4fe5824a2bea7f1ce4f05153f865818fdf917a03e435f8bc69fbb18ac5bc4fdb925218aa6fec27102ca37f42824fd98896104a7ebc2571af53f0e0458bb71f8622427eacdc508853f4e04784351fa31d347e7cb85051a203426e8f4a9f9b2f0453c4fcb8322022455c84f31f9328ec4e74fc78c4a084a7e2ce6f1e1a3a64665cbc919961b027e1c94d07313f0678c86310da222ca7dfcec104193ef669c8d3d1a7e3b644c58fbb912e3ee60bd81489f6f0b4c7daca15043e24644fe4fa99f52303c53c853f1c4e157445e8bc70d7e03e4581811514293ece67c84aa9f6328a4648834a9f5f3b0c6d08d9f082621141ca8b7112da1a2475a8d2f1a6635ea716ce1f1c5a20c45bf8d410e8d))) (q (q (ReplayFast.packedGroup 6 0xecc8aa8dd714a238ec6b38d6319362854897811501a63f3c4e78a3b11722eec89c86a11bf6141466591531d1a3a847498e9f019e087c47c8805027e0e4c2bd80d509ee0e545b88ab704160c541948ed7229a352a847ccbb1c86423c1bb83b320962eec45c8a3b139e034c71d8d0f220644bc2588911221a218c5b48bed0aca08fc6ff514d94c6264c26851519afa326c89884151d32332a8adcd0f0306456c36b8d7f1afa326c6ec8a951222285448c86370a3605f403c91511a3a38ec19e88930d26034c4e78a3b11722eec6bf915b152a24445bc862b1f4208fc68e8e3b067a224c34980d3139e28ec45c8bbb16f218ac7d08cdb2126103c28a84950e0224dc64d8d7d1afe2e2c6c08d191a2a343c7068f2d229245043e3914d22b61b5c68e8e3b067a224c34980d3139e28ec45c8bbb142a246431b851b02fa01e4385893f17ca2a544888ea51bb213f4717872b07f20ecc09c90751582105474c8073097a0c6a8a6d15b0dae285448c86370a3605f403c8a9512223a9442b8a030306455415a8d671ac6453479a915f1d32332a8afc4151e962b045e381390d7e381407c8a9f13fa383c5bf8ba10d3a16148a7849b00e63c4473f8e8d1d363a447d988f9043e3ca41c9813f0af603541ca849d041643cc797865f1e3e030c03a8a5d054145461d98e3702722b0420a8e9919953e867d08e40a293058427e83f90272456c36b8d7f1afa285470b8919152a18dc488851b02fa01e456084151d32326c0c18ccaa0eb456c5bc8e170c562a547208911047e3e8665d90c2a2ab375c528915b0dae347471d833d1a1e34547068d191afe35f46c08c9b1bb23cdc1aa908f1716108c42b914d0f8e28548a0891902c218dc27e8e170a360fe44498a9502fa04e4349891100f2034c752870b1582273c49f841514762f947178e9911721cac1d9807317762de43158e411bf60c6c3508c6d0a0a454c06787dd22aa3aa486d508f9a3a38ec19e8d0f1a2a383468c8e432096423c6ec8cfb1f42390465d90749f4318ac1d9904b1f422eec4bc88b909ce28ec2d389cf01a6347471d833d0d26224c687912f2262244420a8e991995423e5dd87c71172450451d8161139e034c34988931c2d390e65d83771a3a38ec19e8d0f1bae45748a388930aca1a4c5f680d316d2273c7218a3b15f622e4810c975177545368ad86d71afe35f464d8dd903062e2c50181cb142a246431b851b02fa01e48a68d0f1c6e457409c90211bae347471d833d11261a4c06989cf147622e45dd897515f6390c5b4908f1d32332a847c911152a38fc67a8e3919960ddc750908ea29b0ecc7d0862b197639048618cdb22993e8668e8e3b067a45247d0515b9a3a38ec19e8e3f02aa33bc67a88d52186209c720913a9f43343c68a8e0d056a346468e8e3b067a3e845bf8ba10d3a376450a915b1a3a38ec19e8d0f22a1457671b8a1522b73f8409c51519c6e0ecc5bc8bbb117228ec4e780d30d2644bc44989112262454420a5159917228ea8abcc83051d45568618ce319ca2f2c7508e9d082a244454a9130a2a737dc3cb845f1c020dda8a8cea51d3201cc8a7c4bd224145360908cc50cbd3fee7fd8376a297201c134514991262de43498bbb1f93034c45c8fc89f4337646298c5f1c1e28541d98a9f16f21f9c5dd869d1172448451d8139139e22f40698fa09c87390c4318a50a24f1f0c24a87010aa6209c46a8dd91836308c19e815503fe1b5c7d488930d26034c4e78a3b11722eec5bc83b31c6e449c50a514799de33cc6ff51458ae239f43cf50f79e1a43da8a1cc55224204e445e8bc70d7e03e458181151429450602885cb0342383c89fc47916fd44f63758547081e03bc14081bf06b600ac3918a5512b2235419e88271c8e44ee2a9862b0e021f0c24a513996f23cfc3158a951c823ea40ff5137823a14fc5128a79181e37ca89acf4320df430c7a24e3f9a3a368471d9093067a103c0aa88d5104e154c38084950f86145431583b31fd238fa81ad03520dd44ce4518496a2633d2c5e386bf01f22c0c08a8a14a25f098454a8fa903fe3474881833d225b1a4c154512b997e3c347378bc902fe2d4451788471cbe3a244fb51298aca32bc6598cef19e638e46ff8797065a033c7568214a24f24641b191258c6e3fb67f6870aa2473c645db8d250d5d44861fc88db06353e863498bc711263e82665cf0d1906332a88fcf0d1906096c750828ea0a73b0c3ae808aa17742ec8298e46a23b336c2268120a237350c3c784db0f8e068470651199b123c4c4fa51179e62029288acd8f1b16373c3b589629e8f33d471c8f4706ed444e13086d6a2230ea42c5865921c1443e6888fa903fd443668e8e3b1c860cf457d846d073e1e94400860b016e19c2885cd891e26058c57e510995fa2442719cd491a8e35141fc8e051c6a2a7c18d8e0f11b638cc5bf510780f639fc4dc51059bb23754701c2e51bea3cf47014fe1822a3f82881cfd114293d8665489231ec144067f5884ca1ff162421950fd9c3e185c09c855d1c0a07fc54f8d0f1a2a34647078f4f18ca38b287dc06f0f1e0afa87ccf59140143de4cb8f8aa1eb01bc4f886eea1e714847678b08a1db3c4c75290eca1e323042a250ef92a21d6c0a650ed944e3a6c35d50eb9d822804874cf591c513f667ec84dea1cf43447ad8e289eff10b47bf8e28a1cb) (ReplayFast.packedGroup 6 0x3de447c856d1dca423484b4f6b9fa628548b48ac100f205f428d86371232171468e81ff06c6309c6a286d7219a392c24a870104c2034c4e7893714762ae471e88b91776344482583b316f221048b6862b21760dac79f90b30d8e2e2c58688571caa24446c48df51fe237dc707869d224232ac1fc84fd0b0a380c27789ad01ca3dac68e81ff06c6383c34e8c4922413dae13d8e891cda39a4730819111f21a7c7728ce109563cdc5eb81fd019e10b47dc8e169cab0b9479e8df51c1e1a748908e551c1e1a7489082b71e263cb465583f909fa16146888e211f3a36446c58dd111a60fac6248f7d16d609ec47c8e7d1ef201cc43d8259194a34244a687c7005e300469b8f811ed5395627780e5056e32ac6248ce104f63a24277866d1ca94416707869d1a3a44841b181fe9c033c3c4ad4e399e1e15ea6fbcdf70f2e38e47009105142a0ecc48c8e490dad3fc67f88afb12ea2eec45c8a3b139e034c13086d7123228528b7cfe11126285413086930dae45bc7128e1512320ad40b086371c66146c80981fe9f0b3b0478682b31f093d4e7a989fe9c2b285470a8919224a24fa849d093081e1f0c28a862b07663fa472050cda3024334130518797fa461620f88d6a30716f451d887511713e7e08f812902993f3675a844b12d9305e78e813aa26f1db41a3853f226e305c6088fcca26f3e7c89b50c791fa25fc24f90c6a30300ac1ad8e27837e415e140900fa01e03bc207905706d644142a38e270dd545fe89e876314293f467e88a149c5b103c28a4fe1942a3f847154e4d996e39346ce83c7014638b433284689c9b39343f68a509c9b2cbc7264e579cae03043c881c7093e25fc47e841b0a6e1b5c71f81fea2fb20048bdc0b720cf19c4881c60b0f4a45d68ba84b12205395e4da887f0f960c8c601833f227b065c7e9cfd3227a44d472b4e27a26a0eca7e9cfe9227939362228e2d8e8238b40b98801016e19c430587a51c9a343c8ba84b1044e2c0c07c86bf178e22f409c8e369c5b05cc40080b70ce2182c3d291750962089c58180f90d7e2f1c45e8e2b076605cc40080b70ce2182c3d2804d112638b47e9837b03ba09045a0859d07b13f4e5cd8fd29c9b07fc8ba84b1044e2c0c07c86bf178e22f42ae8e4d056a389450a8fd108da12c28bac04d112611b47164fa99f52224c3498d1b22ea0cf270cce191a1a389a7d4ce191a1a3ea270ccd1903fd38b67168e19182a2f047d44e2da21e0cf281ac837206a1592712cf83067a30545e08e251c1945e68bc90671c5945e668b8e25067937ce6f98d0b1c4f44dc2ae8e269c5b37cc6858fa89be734540ff4e1d9c3a37ca710ce211c5a304c60c8070a2ef44fc0b084fd07f20d8c70c513fa27e45d660a8c1b183e1262712cc15183601c28a1d17322861a728b9d1731c4a30946089170a2e730747088b7ea2e32f04706516f9c76347419e516d9b522942887cd1d221d3846708916d02062acc212516da2da28144e68102a2db000456984249c2338448b680010e3a10928b6ca0507e2040a708c1030372109289fcc1f184244fc7084e19983e308470c516b9e6a0ca2707cf83056a346c68b87e717422a7c7078b7ea2d3344489b8e271a3a15740ff51679d5a0d4c2fd51659e5e2cf28b1cf130e8545866c78d8d22833c7433e4e179e4636446c5816b1dee262a815cf0d1d8243ac50090f910aa2b2c5b88689154635ea7d0c93d0e2243e282bccbb20ad43e67868ec11e0243e44fd504ba26a44f40cb8e370272412c71f86d7158201e40be851b0c6e246450a504ba09617dc24f897f11fa2854709c76308353d3e7318c97192239bc74f8e5f145e2d440bf8ccaa017325c648818300fa39bc6658e7d1cbd44d667a8cf319de44d271acf0f1535387e70f831a9e7734c469986ee9f4b3c1c1664dfb997e39bc73f8dfa998f3cd42fd8cc710213e5e6888bc1182a0cf434988931e0e343c0ff8f971f4a2a7420a50fd82720fe427e816121fa3cec18d8d151a1e383415a8d1918a62dfc5d083f91c6a13f434f900a9e7707fc2ae8f3b0e8e314418d4e2b82720fe427e81611a9238ac68781ff1a92351c6a2855d1e9e3cec7094e2b9c6638aa89dc24d0e8d42fe85f84c09c7f347471d833d1c7e05546778cf311aa44ec7208fa111a63cf465d902aa27744ec4134fcf822a3f3a897cd1d1c760cf468a8d0f1c1a3464349912f1126244470b8d8702c245043e3515f9e6a3a2473e8bca9fcf3c845058fe6a0eb32ac73488e904f537fe6558f290ed609ec73481909c93392479f86a10a0a117c1bb50f1972a43c2886cea719f2207c7548e549c0b22dc7668b3e9c5b0fe471684fd0b42058425d8e05153d3e761fc84fd02c2381489b83470dc206847068d131a863e745bf504b86c607fa89eccbd2279453665a8caf19ba18c42e8515397421b82829ca7f20a622444a6875d0732448a6fdc9f71cfa087472f860306a138b66088c1d1782315462d8e2d063544e65a8888b1931455653e85a706da139c1638979051201cc63a8c6b18c5454604e91318d86169a8adc5a70d8625e28a4cf0f0db944fe89f8a9ea11f35fc6be8d81193637646eb8cfb14a2423c68a8d7d2292456c50a8115160603e435f8bc7117a44c409c84151c0a454454f8e0ea2a3343c68a8e0d056a34645bf8ba122b6385c2c28d7f030645444888dd922ba)) (q (ReplayFast.packedGroup 6 0x33e46c78d8b1b9e432c7478ef3019e339c809808914fe433c6b88962a1bb3b947898e3d04c2034c4e78a3b11722eec6a283b316f221040248e4b10ea309c866884510fa07f43828d5f043e202c1c990dd1d2e033a8c6c911097a339c6888e211f3a1f1c1d48d8f1b163ddc29d8b65129a21f45e18d5d1b023d92884c8f9164e1dbc48887c70bb6361c0e19109085a05ec46f8f769c671e3c7b24f7b83222ae451d503199f2363c6c58f77219640c4280518b8b121c32712c0fd1e323c046c68d8b077625ac3a58f5b04f93e26783874b002610cc20f85890bce1af459f8d591365404e7918aff0a963022673c96b2026339a8a7cf091a8a392c24a8ab91c1e1a7489083f909fa16146888e211f3a06448a78e3d11722eec5bc8841009235147258495157206445108efb19f2383c34e912107f213f42c28d911b1e362c7bb80df0a02107c2c4868d0f3616dc8658ebd0bb63e228a7c7c7229e1dbc4888e2511f1436e13080d3139e28ec6a283b3224a3cfc85986c70526392c24a8ab91c1e1a7489090db231638f406989cf147622e45dd8b79108201240c88a211df636446c78d8b1eee1ebc06f844b083e04243468f7b03223bec7368f791fce062a7bdc5b71fea3af47bd50db9a2238847ce8e0f07f213f42c2869d224232ac6a283b31e7e098406989cf147622e45dd8b790c5642cc5c58e3d108201248b690bb06d60b9479e91251ba2234c86d86c70526221c725849515721f1c6208e331222463464d81c31bfe3e0483a819122223bec7dc88f8a31b38f413080d3139e28ec45c8bbb1a8a0ecc5bc884100923cfc31590b3110e1b1c5c5916d21760dac1728f3d1ba2234c719891118820a4c655918d1cc209ec79491892221463671e826101a6273c51d88b9177635141d98b79108201242ed8e4b092a2ae479f862b2166221c3638b8b22da42ec1b582e51e7a37444698e33188221d461390cd1b22362c47c918d1c7a28ec45c8bbb16f221040248c4121ae41d482250d79956310473e827b1e52176c77790d71dca1c140fe842d02f629ec72050d7843e3a5c06790d71c91463686e918903223bec5108ebd0b6e435c12c518b989241d27bdce0f07f213f42c288f91c7a034c4e78a3b11722eec5bc88411ef60122712ce3d11722eec5bc88410092288477d85db1b22362c77290451c4a3fd2888ce3d01a6273c51d88b917762de442080490bb633e47778d451c96125455c8d911b16064477d91111e0e034c4e78a3b11722eec5bc88411ef60122888cff504b21a344a6841f108a21f41b8880b1496357c6b98afc9c4b33e477782590d1a253420f884506e2458c6b98a4aa313310483a50dd9c7a098406989cf147622e45dd8b791082012479f90b308463c9c1e5896b208a0e4c2de8089019e1ec4756846707c1435e4a690d69c9315ac67c8ef3219538ce6208cf91956329470a8e7d1d3a3a6c13d80cf11f23ca477982c10726435c4a6856b2195435e43e8e419c8217ca70acf131c29436e2c58a6312ca1f1c47c89111d36329470ac07305ae1aea892ce3d04c2034c4e78a3b11722eec6a283b316f22104024916d0c5642ec1b58df51e7e42cc3638e0f0d3a448465583f909fa16146888e211f3a13bc8928e3d04c2034c4e78a3b11722eec6a283b316f22104024916d0c5642ec1b58e030b0237d42778f3f2166215c211832d1c96125455c8c27219a383c34e9121195638c41fc84fd02c211e42c28d111c423e747848c6d1c2a12f459387c711f2436c86b8eb1075238cc7938393019e3a740118cc69c6726cc35e8589086638ca70ace0f0d3a4484784916d21760dac7018e3107f213f40b084790b0a34447108f9d122226b42648e1522da42ec1b58e0309923c242c08ee5219210b40bd8a7b1c9209dc32c880a9c93383c34e912118da31a4784916d21760dac70185811bea13bc0c88e491e4e25ac86e8aff0111385647c876f0f8e361c885842d02f6089470a5125a24a162c53187c711f23104730873504f544966a28e4b092a28ec55c86c710ae38f445c8bbb16f22104024916d0c5642ec1b58e031bea13bc89281910b022e2c14988871c1e1a748908cab07f213f42c28d111c423e748c48d451c96125455c8e3d11722eec5bc8841009245b431590bb06d6380c6fa84ef224a06442c08e0f0d3a4484655873521b638946a28e4b092a2ae40c88e3d11722eec5bc8841009245b431590bb06d6380c2c08e0f0d3a44841fc84fd0b0a435c47c8e9b1cc2439479391109c4b24444d68d87221610b40bd8a7b1c4946263e38c4123123c4c652873521b609ec73e8e6100e623e40119045019e385c12c894d10fa39044d951899c1e1a748908d111c423e743e38c41147622e45dd8b7922da18ac85d836b1c0637d42779125195624448c48e3d11722eec5bc88410092383c34e91211a8a392c24a8ab903220fe427e85851b22362c7368e6111f23b9482290c9085a05ec0a486590fb1462639a827a9c833c7c16851259c1e1a748908cab1cd20c24624827aa0272bfc0444e339b02385286bce3d11722eec5bc8841009245b431590bb06d6380c2c08d451c96125455c90452222064286dc35521ae436a70ac3a91a6e446c5804e25a222010c1d483de9c9329ec40583871365385e75e8e169f7336446c58ee5212e3af42168fb90b6d3e066c88d8b1cc2) (ReplayFast.packedGroup 6 0x482e29b841aa413286c31b520782720fe2902c4fd02c13d2e5e38f4a9c3b172c70e4dfb953e387625d8e1c9f773c044b887c1072a143447a80130c6a162c6a54f239e463eec0c54fb99e463ee2873cf1921cd44ae6fd912aa19f3cb486750839e5a420a7b2cf011ec93e767868f9ca1c33cb487050b19e3242c2851cf0721453ef67918fbc9f8309447e050139d5a404a83dcf19197e373483d50ef9e0e43ba8b3cf3522cd31ce7808c72a0fb3cb483e50a99e0e42a2853cf23214d480e792894aa4033c9434551ff9e4600128fecf2d00e947ee79683de9e3b3c741b251f99e3a157a8fbcf1d128147d67838b54a3e73c9c18751f19e1220d28f7cf2f0aa147b67808634a3d73c0458051e99e021d2a8f3cf0113f547967978784a3c73c2423d51e19e122e8a8efcf270bb1477679386f0a3b73cdc05551d99e4e2aaa8ebcf2703613c3e7878156a3ab31944cf51d39e0226aa8e8cf090c39473e7848038a39b3c9401051cb9e1e29628e4cf0f0d29471e7838950a38b3cd42fd51c39e4616da8e0cf35120146fe791898aa37b3c8c0c551bb9e460ec28dccf2d101546de79689b2a36b3c1c26851b39e0e02d28d8cf2d0be546be7968bc2a35b3c9451951ab9e4a19aa8d4cf250255469e792823ca34b3c6424851a39e322eda8d0cf1904f9467e78c8064a33b3c1c3c3519b9e321aba611cc230a79466679a8bcaa32f359c07151959e1e06728c9cf350ea1464679a80fea31f3c245f54e499e120ffa720cf2d17bd4116783814ca1af3c1c1b951899e5a0912888cf2d0ce941d679684549f033c8c10a4dff9e6a0f82673cf351021432e78c80b2a1bb3c64267518d9e322cea8a7cf190591442674789dea1b73cdc2454f799e6e29a27becf2d10554436796802e9e7b3c041684f6f9e321bea88dcf19116538c665f89f69c073c0455d4f6b9e0217aa72acf010e0542ce78081c09beb33ec4a750bb9e3a1cba8b6cf1d15c5449678e82fea0973c744714df79d86022a71ecf1910dd40067808204a17b33ec5ea4e159d4a385285ccc650b863b9426d81c30d3e42e44cf90bd0825458e6c49162a217361c8854e259942332a723ccab04f544a67919128a2af3c348ab50979dca425a84acf192129434678c90d0a1a73c4c869507987a241e27e2cca11f893e2e7868f8a9c173c4c7054ff59e463fd2879cf3521e538ce7838e049d7f34e475f4e5f9cde397a7d9cea71f65441e79a9106a28b3c1c8a24f3f9e46281c74486409f5732a47d54f6d9b123db287bcd8521ed433677290b89bfb32ec6fe51479c2212627f8cff1228e2414538863ea28f451c1088b390c7d451e293813112093fc67f891470a4e28dc4825147842202c431f4ff1920a05c431f4e2f9e3217f45ca80b29c6f3c8c6578cb3082e39ac320517f9b123b948b15121a24234740ff917f083623f44bf849f038e2d2c6a28e0f184e344489a8e371c5e28541b185850e1601e40be851b0c6e3fc448c85650dae451c8668f3f030602247198c271a8a285468e81ff1a220ecc71b83630e1601e40be851b0c6e246436b90cd011209847f88e0f22fe106c47e897f093e071c5a58e2f0b0a44d4723858b1e5a3c046c68d8b1b0a1f943c78e250e9623e4009841f0f82425413e8a391e4e12348004e33882a38cc2c58d8d1b163c1c1dd896b04fa144432587ff1c0a35546c08e249c6723e47198c9b008e3e72719c58b1e02363c6c58e329f3b320c74f8bc8a003400473291289c43162c7808d8f1b161e3c7b25121a2fe106c47e897f093e17dc7e98e0f0d3a34740ff8363224235148bf8a1507f213f42c28d111c423e748b48e3d1b1e362c560807902fa146c31b884f1fe237dc48c86d70b8a098406989cf147622e45dd904b07662de442091251fa645b450a9169158201e40be851b0c6e246436b826101a6273c51d88b917763514688904b07662de431590bb06d637d479f90b310ae280c5868b8b0d8e38f44208e4b092a2ae43808937184e43342e28ff11bee383c34e8d1d03fe0d8c8908cab07f213f42c28e211f3a39544888f6b1e12026c63688a111f21f1c7728d871c0624446888e211f3a383c34e912111421f1c6c383f909fa161404d88f91dca31b47848d891c62058423c911b1ede10b45fe817b083e08944ff916d21760dac1728f3d1ba2234c6c38f2d1a6e2c0478f880f0542181c48e80670cea41e47d88f27019e3cbc77986f301fd380e70190d3085a05ec0a484ef089a336c255910d1d62033c70b81909ed734740ff83631c1e1a748908c491fa645b450a9169158201e40be851b0c6e246436b826101a6273c51d88b917763514688904b07662de431590bb06d63dac2e28d1d03fe0d8c61390cd1c9612543808937157238f44208f3f21661b1c5c58b0d10ae39544888e0f0d3a44841fc84fd0b0a32ac6c88d8b1efa2dac47c827b1dca3de412c894d108a42e2892c049224a3bbc86d8f0922123514725849504c2034c4e78a3b07663cfc45c8bbb16f242cc89290db229e383c34e912118da31a47848cf91c7a2104024832d1572309c866918d1c7a098406989cf147622e45dd8d4507662de442080490a7638f413080d3139e28ec45c8bbb1a8a0ecc5bc88410092176c8b6862b21760dac1728f3d1ba2234c7778f3f21660cb472584951572309c86690dd129a2d942b58ee50bb6)))) (q (q (ReplayFast.packedGroup 6 0x3c647ee4f8f98823e3a9c1cc8511461d3c5c353819ce61b0c43387f0a02f33e40bd8b53202d4dfe64280f504122e1a9becc85168a2c145c3537b8c962ba48cb53798896141c8cb5377990a1e7428e8b869c6339c436788471c614dd664286cf11fe2e1a9b9ccf9129a15ac80b5371929a239c8cb536f9ce2083c718536d9ce609d43f8536b990a0c945c3536999f2051c80b536799f20dc480b536599f2032480b536399f21e6c80b510984a64422702c26f1e0e22742e18e04a2cf3a8c8b3514d9182311c8a64f919b0a3c347758d371d823c043f285a914723e4419550d59d823c342e490d4a1933c4c4b290c8a0cb33e43b59064a6c334ec7828378a6bf34ec7828152a6bb34ec78287a2a6b73ccc17053599e2e363417653579e2e36340eb53559e2e3634467535399063c34250535199063c34440534f99063c345e44f87994e3c4c7c3534d9e56365406d534b98723bfc27a534998723bfc392502f996a40ba9a3cf1101794d1678884d8989b3c146268a0ea6873c14626890aa6833a94789887aa67f3a947898072a67b3a94789849aa677320c7868bc8a673320c78686c0a66f3a947898288a66b3a9478986baa6673ccc56253319a763c142bb532f9ac63c2c4424f219e42365c323532d9b1a3c5c38d532b9e26362431753299e26362457e53279e220a12992cf131b1207f27eacf311fa94c8e77f8d310be94c867608f0d14013efe7868fbea63f3b047868b0a9f5b3c347608faca63b3c34760832aa6373c34760863c9e37363c78d8d9911e53afe736841f054e3afa98cc0710b4229e43f38dfaa62f39b436a8ebe9de33c546c58ef0a18332d48604df7997e05ec5498df6a62b32fc2c486d31bed4c4e65f841f054a37da988ccbf129a22446fb530f997e06546fb513d942a087c89e8763109d3f3e50a8fcf043d384e50a913d1c253fce20a8ff3093e17da7a5c4151e9603e435f502983fe40a43a350b7a16e07fa863d0c703fd4c360ff836307f14c2e0ff855d0c2d4c2610f8a1b13f94c1e18d88f90e561612711c31b11f2236c7114e4d86361cac0b0503f86ee13bc06788d3207e39340a1861e9c9b259c726501da03a0dda982c37708020e2a6fcc469009224a44f94e2d88d20ecc6fc8e2ca60711a40248df910813f6e7ed84689fcb3f94234517b876616f48bd8b7900d540361d98049201a14527e8c3b30a8e38b2703ce07076545f68be839f0765410e0c882a120ae410a881c1910542440c55c8132a0cf419c1678190a04b064482b90249c4f389c3c482a0a1430a848509102a3030cf4044918115b20552896c33d122244b47e85007867a401c0aa53018e8e04e4418513b806e1d1a72bce5722754bfe27780cf0e26251a820d04109dd41c606788d320e2251a86cd0d9019d403e80786b50b794bf643a85bca08f02248239174a037406c52852fb94a2016c05152f98092151c4204fd3809228b44f9508b9fa6422a64cc8a30d9a326272fc8a30a92397a97bc8a317d14bd64518972a5e7228c26052f19146015a977c8a317714bb645189809d171b0c21d8e8aa5d71b0c0938e5ea5d31b0c14852e78d862eb2972c6c30ff54b8e36182eaa5c31b0c14f4ddd82f626246ee4dad82f6193c6d64d7b82f615a46bd52df82f61eda96ec17b18154b6e2c482231b594b662c481451af53ad62c488ef1d694b5e2c48122a5ab162437e52d38b1227aa968c58908a14b3e2c48044a59b16241e452cb8b1213ea964c5890a014b1e20f84311b593b6620f80931db14b1620f80e91d694b0e20f82caa583107c4f352bf883e242295ec41f05dd4aee07a81891931318e07a89a318c5391e07a83971c8d4ae607a83511cbd4ade07a8b80a56b03d43e652b381ea0a0a67bcb45141a33da958cb45151632627d9cb450b723eca957cb450bbd4ab65a282b8a5572d143e452a9968a0e9a953c64b055a3b62952c64b129235ea8eac64b10c247526a5c64b0c52352a951c64b03e63ad2950c64b16f94a7e3258944a53b192c0ed529b8c960bda94cc64b15b94a5e22586cb1bb94a5622583c523a94a4e22588f51a95308e225891f18454a4622585fea51f112c119528d88960422945c44b10414a26225859ea50f112c278528588962f12941c79d058e318a940c79d07f949fe3ce8706a4fb1e74256527b8f3a183293cc6cf00323a2a93bc6cf0df2318a93ac6cf053a3eca939c6cf14de391a938c6cf145e397a937c8f905f20e12936c8f909fa1612935c8f916c6388a89bcb7f0f8e11e40d0515396fe1f1c8a99136a4d325345448ddca4cf25340088daca4cb253458f8ed8a4c725343448d7aa4c3253418a8d4aa4bf25343de8eb4a4bb2534295525b929a07d26fac4eb1be949664c68fb2a4af2a347d95255831a3eca929c88d1f65494642b8fb2a49f042c67b524d8c9233da925c3ad1d15492614d8c98a48f12a464c52458b5e3262921c16f1c8d49062cb8e46a47f25bc723523d8d5a391a91dc6c71c8d48e65588c62a46f06dc63152358bc2318a919c92b1cbd48c63338e5ea45f01f472f50bd8a9a42f2916c1871bb948ae1d78ddca45316d46ee5227942e36b2912c4b51db1488e5248d7aa443120c8ea521f80b2475290ec1f91a95486e39f8d4aa4332be46a55217812e308a90ac73b1d69484e4f08b68a4232eac453520f846a2bea906c9cf01a5) (q (ReplayFast.packedGroup 6 0x3d1464894551e8152ee072923b192e4942a5cd4b7161a2e2c886876719023d1499e93411e82324473f9250a96f19b41f594b59e8a3d02a59c9311f0e320488654b199ba197a9cfd39f24d952be613910f278245bc7938d911b1604a45e9947722f652b67fa94ab9c8a52a680a8462a94f48348018f271b22362c81b90631fea3dec3348a311f32528c7fd54899b5237e480c90351716329ca44933ea94b36346c591a50b06466aa51cd8d1b161f9451c91a4a943060c898949712f24cfa7afcf5f2341527e6218c72a93b2cac886549b996232bc8865499a07a4c72827ca39209d525e300866d07d640caa4ad3730c764642a49cda92112406433683eb197641bc80e5491a06a4062a47c6d71c0e3f267e48260a91b3fb4986548b988631caa44ccbb286e4072a43cd1b1f0634449c2d1371826306460e9384a90b003c9f354839cc651baa40ca7f28f551fe98690811fd93d4e6bf8ee714821df48b58f53289d51f66cf93daa8f7407c9658d8d1b1634448689479a3360e0c75d51139fda48348899080a8ef392c24a910f184e419c7bd93cfa79e381a6fcc6eb28e6367c6fc5475994613b432f5473a21e309c810917d22b24f3aa38cd911b163bec8e1546f8c6248ba9bcce7326f14f2e6d48d9f279551b665b8fdaa8d70b8c98d54699b9a021498a51a99b2236348d454679d3e4d4aa32c659136e47f2a31cd431a82497aa30d3a517ca317c62e8c571c4644ec6a18d4122e24c1c7d3545f9cca471aa2eccbb21861baaa2dd1350dd551666518ca728924042a2bc3bf097e47f2a2ac7b50cda4942a29ceeb263551463c791e6a89f17b4995544d958e4c6aa25cc5718ba40a470f5449a1164202a23cde71bde47eaa22cd45252d465e739841f060e465a70ccdd5243137ce8b48df31c32497aa21ceef1a6e0ea46e78d810f1e47aca20cd7b044950fe7568ce6a87b481ca1e915324da2c9c7cd543da61649ac5938e1ea8771f0c65b8e2d1fb63fa4375543987123d12a1bc9c7047e41baa1ac2b3153a49b46895433a08e45643e18e07092a45bc8018f98a86330fc5fb8c72a85f40a470f542d9c523d6498e4fcb8cb229fc19c91a11fea254c81c5027a616387a82bd057044221248135175a2ea003c3188fca9cb7396c8ba54298fc2073454e8ee91afa509c1ee9428a8570f7470054299f163b1421090ab1c01509e6be87111dd22a749909425a0be3e92a11d30d1c455086835901aa83f3dec823541d8ece41d2a0dce9b2089506674c9338a82f298c4b58d7d1dd22e7c9908fc720ba16944d491af1ab2428aa0ad377013e44e2a09cd631a1e2d8442a932126360e0c75c5411a4123fb4a07d30d1f35503666e9244a817481c25e8f9aa813150425e9407a2763e6a9ffd30d27fd50166be94039dd63eb2a00d0b72616314470f53ff9c464fd493553fd9b023bac7c253fba40a2f9489d8c511c994fe66098c1927ef2f0498c53f598a240a28bed02122fa45649f9d20d22dd4fc6527936ea7df2e2c67087b50b9a494473f933ea7db1cd47d953eb9f2a3d2a9f4ceb326dd4f9e6238e6b245d424e3e19093226a41da9f2c0bf23d54f8e6b38d63027e38e29f0c44d24a1429630090a4a7bf4f449ea93dd226a381a9eecda127b732dc98153d9a40e4f5e7ca8fdea2a7343c8b991531826306498c53d59b421bac6fcccb71bf14f4e6d58da127954f4671d8d0f204245f48ac915d279f48349e04e439b5636845c58e43197645f49e7906b2797406c9e553cf9716180495b8f4121b2008c7549258a79b368490893cb996e3f928d6c95323594f268038e0f274a2f9462b9306a4234e2c67a8cf319de484480d93051ba6375c820538ba71633d483553c7a74a2f9462f8c57278e4c1c8a953c7a61a315c71153c59dfa021432c91bca73332bc658918910b644429e1ccb5195e33742e8539798be31749cb93c318ae387c6a08c5f26164e5c9cc53c3a2a642da9e0c26120d21b5c9dfcfef22094ef6707915324cd4eee9d68f48a773315c70f93a518be317489d8f9b1c1e454c8039029276f1b5c7f753b5a74a317489d926b24da40a470793a19fda401c9d053b39a7234ec7d253b199e633bc9d7d0d920fe4eb66e88f44a2a734649cc53aba11642047f68c57272e3f7c7ca90df1c7e4e329d4d3a518be317462b93a92756317c62b8d4104de1a7c8a9939d21164e7c7cd53ab860644ec7cd8d12a7534e9462e8c57274e4e945f28c5f18ae35040b1930722a5344e8a98d130f8e1f9c0d04d139a1a344c70653a7a276388a9d2ce13127e431c7f693a39c7e4e8636b9080a73f3fbc986539d98be315c71f8f4d0dae44dc8408e4d1fda24fc5f2539b8ab6170c8f38e511f494e667d38f4ca72f315c9038f9aa72b3b8c990539396b24d7a9c8cee31afa0b8c169938fa6423d5488c510598ae44129c6d30d1f353ce66308c5f228e21e41438f38a71733cc677860120654e269c48c5f18ba315c98690291a8635048b88f9b1f4d4e2662b8e1ea70f34dc4078e289f133cb45318f88a09f3c64760904e9c3b01c42d08a7916fe1f1c17c896110b23872830cf0d1d8241827e1ccbf1e323f0a79ccbc100e23ce2729cd851e0e394a875cd851e1a43aa829cdcd197e414a856cf0d1dc642b26fdc0710b4229e45bf84791bf54e1603885a114f21f1c0288e1ca1e333748784fdd8b92) (ReplayFast.packedGroup 6 0x35fc7a988af0efe42347ae92692656378c7fa54fb8c0e113451a93aea73f36346c594992349395672a8c8f1ed546a68d4935ea9f351cc9e58da9206a4e2c80c908121121b5c130920d22b2381ca77cdd51bb24292a57d4e7221e383c68e8da9220a4c34a0793bf240a35146a68d53290e3104a5794e71a3a4c3490294871c1e503c4438ca929d952be81a90192112381c8ac920d04c2437c34f896524da37e473094af1e5249cc5de8ca929db310479e54e799763474a738da92032384c8638fe91c96125489a8e0f203a53b48618f491e8a53bc7f690810dae098490691591c0e53e4a7391351fd236a480c94ed203a430c7a294ef1fda420436b8261241a45647038d1d1c26431c70794f3273e539c89a8fe91b524064a768f49203a430c7a294ef1fda420436b8261241a456470394931c96125481a8b0d171653d47bd8105221a3424653933ca9f351240b1830303da5324a3e812929ea3deaa7bccdd0a8953d669b920d22b2392c24a90031e4e346c6c88d171b161dac7fa8a4d0ada118c9648d4b202a44546a68d530b5239147cc83e925f953ce6d49019203a430c7a2903517163a6c6538e14a9e3346c68b8d8f1b16162c7bb92c9243153be6d49019206a2e2c7078d1d281e4efca6a858b02c653bc74d8ca71c2953be730910f2116437c130920d22b25344a60947ca9db36a4a739019203a40d47f4913519d63d149e494bb1fda383c68e940f29465352a5dcd1d1c26431c72584951e4e383c68d8d172102512436b8163060607b4130921d2992483496e91591c0e51f40948bd3014e3dec97e8ffb1dee2904773877d22d553ae72292fca793329c6d49019206a2e2c9e48f29294a4cfc73f8ce124a14f266d49019203a40d45c58fe9226a4f2420c94eb1a3a384c8638be5206a2e2c72584951c1e346c68b920d22b2381ca3e866d267e39fc73e8e991d3653547f994a7243609bca5d9306a9d7098436b90811fda535474d9437267d4f266d49019203a33ac7a28d1d1c26431c81a8b8b1fd2392c24a8f271c1e346c6c88d171b164f24a758d1d1c26431c5f28e4b092a40d45c58e0f1a36345c336933f1cfa3a6474d94d51fda3fcc84086d704c2529c90d826f29824c1aa75d47d0e66162c9df929329923fb4231849d1d3642047fa933f0dae3cdc13091fd241a099c8ac8f7b13864bf29e4cda9203240d45c58fe9226a383c68e8e0722b2483413086d721023fb4986940f277e09bc9368e9b1cc24cfc67e8c492475528e39a94dea94b36a480c943720394e7ea3e94e98e66162ca6454d59c1e347498693bf04de49b2a73d4732796383c6138d1d211232ec3e1906b092a400ca7390890f8612548018c2729aa364ca7494d51e52364c8878e0f1a3a35341378d5302c64e7c844947327965344703908b19624e2c586893122194e7e8ac920d04c21b5c86f939f241a098436b8c27221e4f04a3993cb197641ac8448f2722d23a6c5998bd3014e50cc8bd8e450152407ca528f2f2946483413086d728e64f2c835916917164f24a7587e529b219b41f593aea9d736346c585a92341528e30090d92102528c9e490110746327c9768f9ca9d34ee49df8e071fda456490682610dae4202a73cdf90e6607b42c593b9277e3fb47099449218e53248408e9b0dae098490691591c0e37546ec90a51716329c94e54e58a12538e7589250a9c33a6c6538e14a53b51cc9e5929d20d5537e7308c4924754a7699f8e151e8a08fc7a054dd99c24942a5ece63050d52e65c594b7297244ec7cd94bd267a4d0464794ad9cfa48ea9e4d169294624c4a6cd33f193e420480854d5a1121f0c24a90031e4e309c6c88d8b29aa0984906915929b235146a6826f1aa6381c9e4812917a651dca5692fca9b35354130920d22b242243e18495200651cc9e58cbb20d6309c9dc8e071baa37648528d1d29aa0984906915921121f0c24a9003184e4ee47038e13218e37646ea8d9529a251cc9e58cbb20d63c9c7078d911b163444a6c8f9b2276537468e94d504c2483470990c71c1e53647cd913b17164efc7f68ceb29b60c0ca2485591f0d53767a28f4129ba422c18194c902522f4c0538f7b25fa4a7486c54dd9bb237543da94b8a9b734748ac90890f8612548018c272772381c70990c71baa3654a3993cb197641ac7938e0f1b22362c68894c902522f4c0538f7b25fa41fc94ecff50ada118c94e9015235239141b3935ca9b33474a6a8261241a456484487c3092a400c61393b91c0e384c86394d128e64f2c65d906b1c1e52fc845830329923984a6054bf971637646ea94b7297d535e6ec8dd529a64072a6ad0890dae53448ac920d1a3a1b5c90590c721123c9c7078d1b1b22345c6c5916f29aa058c18194c9025251dc7fa8d4b0ad9535636b8d1d2112383ca6a8d4d04de354ca57939ea9ab45bc8448c27221e4f047968f271b1a346c6c88d171b164864949901f04aa118c8f88ff502be51dc33494330b524682a69d4cb1e914efe7078f511a3a533aa68d4d11a8a4efc70354d19c1e3d4468e90811fda533e8148c51281d533683f90d9299733ac7a254c997ca4c1c93694c798a244eaa62d4a51e5e363c6c58d370b5243444b187e5193a3fcca61cca30cbd53066248b6b247552fea5e933d2682323c73e8b6b247552f6a5b8b0d171631245b5923b221a3a2473e8d09267e))) (q (q (ReplayFast.packedGroup 6 0x466c5cf8f2f29d54a76a8e94e71a3a36a48448fe92032392c81a849520064a74a3e8ab503c2035ca569487240a4c347f690810dae549c68e951d1b52422480c903529ce4a74a3e81e101ae52b4a439205261a384c7898f1f1e4e543c8e8947b0281549e7cc8260a95b2e2c6528c41295a4cfa94ed0892a3a347494e90891fd2392c24a90032a3a3144a738f1f1e4e53f45f28d911b1648348ac95271fd2392c24a90031b52406481a81831c2654746288c5329ce3c7c79394fd1b1a346c68b8d8b1f06298c9df913b2432481480f9137194a0f8c7cc91a123362e7c7979508aa4f547c89d8d4d1aa6549c6a98d4d241a45648448fe91c96125479394fd17ca36446c5950b21123fa4725849529ce3c9ca89550ba90e49bc49684491ef64bf4722877f1eba19647fa55279f3251ec52680a91c8a4bf4a93948724de270ca858f7aa53b098436b90811fda4c349df8a632a3d549e8448fe91c961254a738f272a2554967948659247639a47bd551f9b52406481a8b8b203a314c7078d1b1f06481493691371cc23a6c6528c4124764cfc70a8cfd20dd5426a848ff2aa3b539ca7e8be51c9a547465d951f2a4a549ca7e8be51c9a547465d951f03da422c94e55278e1e37e2871c163277154967078d1d281e3fb465d94fd17ca36a489a8fe920324204725901d2976512436b84951e8a0c0c0f6826119d64c1c9068f4922b2381ca3e81292a4353d47bd551fa9fa2f94726951d1c1e3474a078fed29ce51cc9e5910f184e41aca7c8b8b2a3e42243e1849520065484a9293c1277209bc2c58e13260e37e474d8129014e2ad40f0933f28ee4ec47cc8c9f1fe61aa48715525aa42547c8448e0f1a3a503c7f68e0722b2483413086d72101548e05f9000a53b383c68e940f21023fb2a90d51f29ce5484a7e8e0f1bb2375468e940f1fda51cc9e5906b29f22e2c5f28e4d2a3a1ccc9838e9b194e4a72a90c70f1bf1547ea7e8be51c9a54747078d1d281e3fb4a738f1f1e4e363468d8d171b1644d47f490812792392c36b94f3092a09849839003241a1ccc0af826f22b24864703901f28fa468455a8f98a09341247fa551da9ce072ca43551ba41a45643e1849520063c7c613896515ce11749dc8e071b2636548fe86bd28f60b7ca1955199c9612548018f1f1e4e346c68b896515ce4864a3d82df1f31545e4e39515847e52d2a3ccd4f1aa6483484487c3092a400c78f8d8d1b1e362c68882df158604f47cc94791bf1544e6a78d53241a400c78f8d8d1b1e362c68882df158604f47cc947d28f3421494dca6323ee072416e929b206e51e48d054aba90e53f4a80913aa9d74044a84ce99267554065c58887194a310c8e98c7f2a024cd4a18948b9cfa48baa73d4e729165424a888e132a123144a7e8d1d240a4c3489d8fed1a8a420472586d7092a0984801920d22b253ac6d48cbb29fa542462892052276351462b920d22b2381c84490191c9612546a98d4d17ca3c9ca55920d22b253f4a848c51240a44ec6a28e4b092a354c6a68be51e4e36446c58a6324de24b42248f7b25fa39143bf8f5d2a1552aea3e8b330cd20fa43bd926f1ef64bf47fd94ab1c2d53ae7cc94eb29ce32eca7e950918a2481489d8d4528e64f2c8358d1d261a3fb4a7c82931c96354c6a68be529163c9c531926f1cc23a6c8fa8b1725fa3914a4080a8a9d7539c65d94fd2a123144902913b1a8a315c70390891c96354c6a68d1d261a2f94a458f131e4e51f4a8791d124de290c5e9902d29d55446a3993cb197641ac7078d1d1b52521c6528c4129da221c43b8bbd206a53e495590191fda4c349df8cf724da298c6fc9497267e39f45b5927299ef4aac62b8e611d3649cc99f8e1519fa33daa87cda9203251cc9e5906b1fda53e45c58e0b1d1a3a7474c8ffb1fe628e46be8b9f273d5436a1b933eaa1719647fa5509a9ce32eca7e8be5291651cc9e5906b1c9a521c6528e0f1a3a503c7f694f9110e310c79e5507a366541676b9190aa0744d47f48e06a9ff32946218f3ca9fb347470990c6a95f48347039158a917522ca578fed04c21b5c840548ba8e64f2c65d906b295e3fb4a7c8b0d1e4e383c613920d22b2522ca578fed2892539ca3993cb197641ac7f694f9241a53f4a43888729fe32a4a7654ffa9ce51cc9e58cbb20d63fb4a7c920d29fa521c68e90891c26431c5f28fe91b5240644438e0f1f3653fca3e95032a09522e3e194d1291612548458cb118ae32bc89a93a520062f949dc8d511a9a354c34f8965260e37e45e980a7221a4bf49d88f371c8a3b9c457908d1afe4caaa45d20d22b251cc9e594e7197641aca578fed29f2383c68e8e071a8a384c8638be52916347470990c728e64f2ca738cbb20d63fb4a7c888718a244ec9029487195253b2a45cf9b1c9a44eca4388871952522aa81c69f2a064c1c77380a71ff5541668e8e13218e44ec654949eaa07347470990c717ca392c24a91591e4e383c6c88d8b1aa235346a9869f260e04a45e980a71ef64bf47fd8e451dee22bc3bf908d1eba3fd4a818de31afe4caaa81cda91ea649a2a80cc391a36344462c82631bf553fe68e8e13218e259489d8ca9293d53f668e8cbb2112384c8638be51fd2392c24a8da9203245647938d911b1648147268c51227635446a68d530d3e2594937947d02522f4c0538f7b25fa3fec7228ee71dee) (ReplayFast.packedGroup 6 0x547ca5595310396521aa98cc511b52422480c903529fa2f94902948d2276422c4b2869f28fa49bca95ce61298131bea8f8c6f2a3e3144a5590891b52406481a829319765474a7e8be5290e4814a46913b0dae422c6a8826112ca1a7c906947d24de3984a95904498df42246d49019206a221c65494ecaa5736a480c90351cc235fc7f48e4b092a407473f8e8d1d463feca958b0d192e31bc82d93e120dd54ae91d8f29071a03947bd8f491dee373c3799365211a4caaa97d32b1eaa51aaa8fd4fd17ca547ca3e8e4d290e2b0c8448da9203240d4621888719523cf2a4cd4992129546e98e903d1c79461e8c391c8aa33398ca90cc4728dd544e0fd91449ffb395463c9144aa3f52ac6d49089203240d414988872a3a53f45f28e0f1a363444a7f93bf1f3639347f6913b290e512462c8c5b15ce53248a28c7903f637ec61f8ca923a5543e0fd8286a95b0a4c73290e4a9ff383c68e8965281e536ea248feca95742247f48e4b092a36a480c9035161a547468e8d8d1b1e3c4ca558d531a9e536ca3e949329fe2dac7be9075295a3c7c30c9487240a523498686d704c2483484291f703924a7ca8791d0a9ff536ca3e94fd17ca3934a438813211236a480c9035110e53faa87d20d21123fa47258495200632ec7098da9203240d4a6084e11cd23e647bd8a6b2a1d536ea5590891b52406481a8b8b19764074a8e94fd17ca347453194db2a3e4c347f690810dae09847fe926f2a22521c65293c91ff642247f48e4b092a400ca8954dba95642247f48e4b092a400c6d49019206a2e2c4438cbb203a53f45f28e0f1a3a503c7268fed290e420465286d7279209847fd951329fd3ff68448da9203240d41498e612835544ea8982df1ff952ae8448fe91c9612546d49019206a2e2c65d901d29fa383c7a88d1d1a36345ca558c51227640a494992052a3e3fb423194872102329462086d7279209847fd920d1c2e3dec73488e9247552ee7a287b5218552ae8448da9203240d4a7e8be51c1e3e6c72694aaa9cf3994a0d53c99d3a385499f8f450046430aa79cca72a195476887951d18ae53cc9e494e71f9232eca5d93c929e65382a5dd473279641ac9df8fed29f252eca7393c929e6547462b94fd1c1e48348ac94d11c0e540c8458d931bf20c0ca6d94a3299152ee13086d721013f266a281631f91539e9e494f32a3a315ca7e8e0f1b52422465d8fe92032392c80e849529c251f4a738fed210252eca2486d71e8a058c181826119d653249068f4902525482a73d4e72a3a53cc9e4908929c251f406b8da9203240d4a6f94d4a9c307b42c594491fda4efa9e4ccbb2a3a315ca7393c929c254647f695291fda314462994fd1a363e0c89d9205226e546c13086d721015466a8e94e71a3a4c349029518aa533514a84ce072102444e8ac929da53a1b5aa8dd20d22b2540c5618df8aa33314c7c18d1b039644daa70d3c928e64f2c83594f32a3a31446298c5729ce3c7c79394fd221e383c68d8d911b163e0ca7093bf22763fb490294f9226e3104a8c920d2a36456484594d0aa3309848b790df1c0e2b9ca648e6124763ca416f943328f629347fa88e920cd53866a289651f93381c7e490dea53b483413053c9a9e654746288c5329ce3c7c79394fd17ca346c6d48d911b163e0c8448fe92032392c81a849520064f248448fe929e6547462894e729fa4a747f6908128921b5c4b2826122765464a70529da1123fa4725849529e6547462994e71e4e443c68e8d1b1f064c349df920512ca44dc86f951304c14f26a3e8ab501ae4f247f6908128921b5c130920d1f32456494e8d4d1aa61a7ca3d8a4d0152391497e881b159a2f4c7fd8f7b24de3bdc89b91bf188239b491d529da9fa346c7c1913b240a2b0c89b53c9a9ce54746298d1d1a363e0c9869205158644daa70d205290d53ce65d94f2a9eb04f485054f3a9e6098436b951d18ae53d48b78e0729ce53849e48df9253a3c7c33f90a1222642047f651139e4e36346c793bf29aa35346a98d4f17a647dc8bd82dd205a3912a79d51d18ae53d4a7394e1279237e40f09473279641ac90691591c0e37546ec90a51716530473e8ca7267d4f26a7a929d2792540ca79915922265352a70d4f5253a51cc9e5906b2a3a315c2c594e9277e3fb4a7c908117161b5c130920d22b2381c6ea8dd929c23d14a518f40a9eb4a74a8e8da921123fa480c93c9206a53cc7a494d51fda420436b826129d251f4a60920d1c96125473494f51ef553a6a7e94e91c1d4a76a8e8c5329ce346c7c1929d2a1254a413086d7291a44dca97951d18ae4a74a8494e72a5245bc70382610dae5234a95943318a63e0c68d91371e3e3c9c09e90a125364efc8408fecaa5f204c6fc552d9e52196491d8e6920cd4a6e6c68d8f1b1634446a98d4f253554aea8e8c5329ce346c7c182df226d523668e920521025232a94c7c3092a51cc9e5906b18a2314c62b8f2729fa346c7c1920d22b2381c6a28d931b2a37546ec913b214a481489b82df2a1637e40f080d72959542e6208f1f1b2208c4a56923b1e6e39a48fe90231ff1542694e951d18a6315ca738f1f1e4e34746c68d1b1b52363c7c190192a0640d48ac88870306483413086d721023fb498693bf240a547c6a98d4f226e329462082df286653ac4b88f6923ee428456d91d2a9d745a46c68d8b2342)) (q (ReplayFast.packedGroup 6 0x41aca988c6f2a3a53440f68df929f23ff473094c0a53f1ec48835511a1021b5c130920d22b2381c6ea8dd929693dd678f880f1c82247484254e9a1021b5c130920d22b2381c6ea8dd929495476a3993cb1aa653547f68cbb20d653e4149951d29d23984a0d54e998f653547f6953118de53a47ba8df8a9ff039466d92509eeb354ca6a8fed28e64f2c65d906b29f22e2ca608e7d1c153f266e88f48a9ab31ec6a98c5718de547488793bf29aa162c7e48e9b291241d64989074a9c316a480054f18c0e1134837550d9d36543263dcda92112406481a8cbb1fd2354c6378c7b1cc2528ca608f4929e251f263dcc7b1fda36a48449019206a2e2c6a98c6f29d23ff4a3e9449298239f47054c7b9b52422480c90351aa631bc9df94d50b163984a60947ca0eb3a6c7308c5116d6312491f8e4724e64aac83a8b450be141d605c846f119a4d047be907521ae342433f8c7b17f64d1a63dcf2b19620aba9f9d3cf210a4fcaa87cb8b29823a2473e933f268232446848c81a8aa41ba7fed4fd1c1e058c18194c89aa7383c68e940f1fda354c90694732796383c68e940f1fda32ec7fe87c3092a400c6138c6f190253440b193b922b2381c6ec8dd52a3a41aca7c829329fa3e6c89d8be506064c1ca878e131fe63b8c6c3953118f637e4586870f1f0e50cc3f285a9293228e4a7d94e09aa7098436b9080a977529438794e0a94b181c22694b4a9c339047be87670f6a52d2a87cc5b18b2547c8a28e632a1d3e1e62d8c590526544ca8c828699033ff47078d1d281e3fb465d953118f637e4a3993cb20d653e45c58f9b18de5474a7e8be5190209bc9838e9b1262329c99f4c81a8e64f2c65d906b29f22c345c587c3092a400ca7e8c27277244ec6409473279641ac6ea8dd9296e3e1a640ce0722b2483413086d721013e1e7c38c810e1e390263dcffd18de07b4a688ca71ffa31bc2c5951d1c1e3474a078fed28e64f2c65d906b29f20a4ca7481ed29a253f47cd913b171643b463d9144a9af535ca8454f3a61a49b29e7c7c3092a443c61390a1210a4f3a7fed4fd17ca383c7fe94f3260e1c3c6d49089203240d45c58cbb18de51f4a708e9b294a329c99f54f39ffa36a48449019206a2c345c58cbb203a31bca8e94fd17ca383c68e94f302c6162ca07930728fa3fb4a248e9b292639047be93410f6a342483754f39ffa36a48449019206a2c341498cbb203a31bca8e94fd17ca383ca7981ed1f364c1ca3e913b2976354c8c48c7d228953ce7fe8da92112406481a8b8b19764074a7e8be51c1e3474a0793071fda512474d94f29aa7422465d8da9203240743da90c30c0e3d127fecda92112406481a8b0d1fd2392c24a8cbb203a31bca8e94fd1c1e346c68b8f070e660c0c0af826f29aa51f47cd92191fda44ec87f908128921b5ca498261241a34dc6c094bb1e3e19fc80080bf210952ee7208f7d0ece52eaa9ad0c5231d31be637953518ae3ff46a28e0722b2483413086d7291a521c0e5953518ae31bc7fe8d451c0e456490682610dae5234a438e0f1a3a42047f6930d1aa61a7c9368e6112ca3124a8e8da91eea40d480c8df916d649cc5de8ca929d93dd662a8c53110e0a4ca768e55228a3dd4a7f4d539a3a3ff4a9a8c5718de35147039159241a098436b90811fda4c34a4694871a9e354c624951d1c1e36346c794d12a22329478f8ac3027a0b7c850943323ee072416e929f206e47448ac920d04c21b5c8408c491b52298c6fc9019206a060ca7594791cb547468e8926d2536398474d848d208a419c46688e924e551e673488e924753ff6a9a8c5118de53f4a3993cb1c1e3d4468e913b205248147f69487197641aca9894f91ffa54d46288d1d1c1e3d448148fed28e64f2c65d906b29f20a4ca7e913b240a521c637951d2a2251e416f8fed197654c45618df928e64f2c83594f90dfe542c13086d7210151e6a648e6128353ff6a688ffd158637e457394c90462537a7fecc511a3a383c7a890291fda51cc9e58cbb20d653e44438ca929d953fe6158286aa17315c3e18495241a45647038d931b2a542aa9acc6f2a3a51cc9e58e0f1a3a52aca4395351a8a503c7f68cbb20d654c4a7c8b0d29fe383c68e9535281e3fb4a3993cb197641aca7c8c6f2a6252aca4387c3092a400ca8e94fd17ca3ff456182df1bf2298c9838e9b21021b5c130920d1f3251e424694ad1ef53ff66528e0f1a3a503c7f69473279632ec83594f9110e310c79e54ffa9fe37e45618ffd1c0e456490682610dae4202a9bc58f212154d663794ab290e310ca8e94fd28e64f2c7078d1d2a6a2b0ca9b94ab290e53f4a3993cb1c1e54cc65d906b29f23e6ca80913aaa67383c68e8fed281d54dea68940f1f363fb489d8cbb18b2316c835953129f237e41498ae7299245140fd82871cc62fdc917553598de52aca4395352a6e310ca7e94732796383ca998cbb1fda41aca7c88871f363d8489d4ffd996232bc8c45537aa6e5474a7e94732796383ca819533197637e47f6906b15ce53e4a648f9b110e0a4c7fe913aaa6f456490682610dae383c68e90811fda503aa9acc6f29a252aca438c432956521c6529473279654d47f68cbb20d653e44438f3caa6b383c68e940eaa67383c68e940ea9a3443c84590df04c24834a689158aa63540c8899080a95753f45f28e4caa3f3a7c8224c6f98de) (ReplayFast.packedGroup 6 0x363c6c58c811a6e55d46c390651ff6556483790c31e923d146e791031fda4204a9986d705fa15b4130920d2aae559c7ba8f2912c5440e65d8da92112406480e90351ec241947fd955921863d147a4906f190255d46c38d371aa6383c68e930d281e4efc5b594df24da45fc006884521fe3d743c79103101e47aa832cc812aea361c69b8f6121123fa47258495200636a480c90351406040465d8e13203a354c68d8d171dce458c006884517fa43fc7ae926120ca3fb4840878f0dae47ac13086e5101e16a49068f99210a53c466e94751fe6529c71750659a6e3d846d49089203240d45018fe91c96125465d901d1aa6383c8b48d1d261a503c5b5947929be49b470b8f7b241a098436b90810f1e47ac8f385a9132e411c80894f119ba51d2717c6d11c5d55d67b08da92112406481a8b0d17163fa4725849519764074aba8ffb2ab241bc8618f491e8a41947f6908128921b5c74e950f04c24d04a928d091c8141968448cbb1b52406480e8f612aea3fec8379035221e383c68e940f20ca543c63d55759ec242247f48e4b092a32ec6d49019203a40d48878e0f1a3a53c4a4990df289209847f6920d261a503ca608b6b28f2537c7448f7b24da53fc77b8e171e9205246e7876b202d32067b08da92112406481a8b0d110e3fa47258495197640746a994f129263204aaa8fed210235fca9986d70ada09849069575211236a480c9035110e55547f690810dae09849068d53292632046bf95330ada3d847f48e4b092a53f45f29569211236a480c9035110e310c6548f3caad3521c7268b6b28f2537cab455759ff65564aab8f492ace373c794858f2ae955567078d1d261a503c9029554990336a48449019206a221c7078d1d21165124a468fed2aaa503aa49ccdd211232ec7b08da920324074a78903514062e2c6539493267e048473f8d07190155d69b28efb1ef5440e7b090891fd2392c24a8da9203240d4a6091031cda51c63b59470a2072c345b59479221a247488155739c9a521a832cda92112406465d90351ec255647a4920d1fd2392c24a9003161a40747078d1d261a503ca608b6b28f23984ab38f7b24da1dec8328f98aa1f2c345b5950f22193f668fc8fd922c555c64f891f8aadf43fc8f3556d9ece45faaabd20d206a3644793877b14623dec7fc8f290ed63d2466d9556aad7383c59986692a9a49b2837cbd7159e41baab4d54d24dd559e82d8f7d1e8a2f5c86155659df644543b592c926c5558e7799372aac34a54209554d9c2e3deaaa5cf6121123fa47258495200636a480c9035161a32ec80e8d911b16385c7fd955921863d247a28efb237e3c9c535905b09c23e62a92d20d200653f45f28e0f014e1dec51893071f3241947bd54939ec236a48449019206a2e2ca49933ca95b44ec90255598f6a33845eb95569ec336a48449019206a2e2c4438cbb203a354c6c78d8b28fa3d84aac929b2aa23fec9e4955f2892422c7a48fed291a4efcaaa878f1b023d92aa8d5512039555e7549250aab33d84a3e90891fd2392c24a8da9203240d465d8e0f1a3a5564a3c9557295a36a48449019206a32ec4348ffb2abe3d2477d9030a95b3dec90682610dae42047f6930d277e36047108f492946557ca565557a11236a47b09019206a221caab8da92112406481a8f6128f23124aac947d17163fa47258495197640746a995251ef621a47fd93c92a9635fca99955f1e92373caa6555f99ba1cd4aa1cea92a8555267f694f2aab351f48448fe91aa636a4aac8d370752552490682610dae42047f693bf1b021e3caae8e2123d643fc914555d9b021e3c2c091eb236e556e7b185a4aab342246d48f61203240d444395492aaf483413086d7291a5556a438ca9039653b2aa4cda92112406481a8f6128f23124a3e8fe91c9612546a98d1b1b22345c6c595492a4a3dec5518ff50ada05247ae8d4b10fa46e42c08ddd2aa73bec80b54eb9c1e49b473094eaaa9336a480c903528f231247f48e4b092a354c6c88d8b2a4a55247bd555186aa0b04a6954ada95a49b2aa7ce171ff5553677d9364aa973c9c7b0947d21123fa472584951b52406481a82931976443c7078d1d2892437c7f68261261a48347bd886904ee3fec9368ea31cc24112aa4d1b12047408c7fa550da362405c53d55479b1a36946c58d9f28f646848cd8e17173e4792a3ccc4928f13d86a3e8cbb211236a480c8e0f1a3a3d84a078fed2a8e4a6ca248d3707525432aa3c3a91a6e42246d48e0f1a3a503c7f68fe91aa6346c68b8d8f1b163604a8694492a660bf47bb922b0bda4ca4006884521fe49843c791eaaa1b383c68e940f1fda36a48449019206a2e2c65d8e13203a354ca7e8be5286e5434653933f260e3a347488e99227a3fcc4cb82e321d531be4608c6eaa8b3ab466e85092a87207c928554195fe429aa9fcaff231954f6066865eaa7737b48db553992d60eec8734f61a9fa2f947269487188642246d49019206a221c65481cb1e794a6e94d901caa0314ec9155533a1123fa468d8d17211a352c0e19328a95b0e4c7fd550b9afe458a94dc4c90bb6534aa75cea32089474662182df1e793ff6a4086bd23615436653950caa3b1c5c40f906e98df36a48449019206a280c0908cc50cbd5416a82919ca793329c9e454d59dc6458a63dc26121bd354e6a98c7b29aa3fb4a3993cb1976))))) (q (q (q (ReplayFast.packedGroup 6 0x53e47f6930d281e2dacab4927328ee3a247368e6124da56542b6908d2199565e640958f1a8a523ca438c4319523cf2acace1728e243647a08bd7279d564e73386312b1b397c920558fa98e521c9e49473279641ac7078f511a3a563ca63958d290d563e9c594f91fda40a46548cdd2b1e200c43b92ad2b22197c6628120ab23181c226909eab1f32a4a4f53f38f8612549f9558d910e310c6548f3caaa71dec5678e40a79332049e495531a8a523c0e59486aaa74f24a6381cb290d562e6c68da51b16367c80f92d5233643441c191e4aaab176c93453c9a79251cc9e5906b2b0636a4aaa958b2791555681a90191bf25554a75c4c90bb642929e4d473279641ac9e494f91fda4efaab8cd8d1b1e1c24ab8549b98ae54a2aaacc811a8a523ca438e0f1a3a53e47f6940f18824c343008d531b22362caaa8bbd00da526cab492e328ee53ac7fa81491eba21f48d891b915461604aa990a4aaab53e47f69554a9d73c9c434827729d64362ac5cc811a8a523ca438c43110e32a479e55899aae428aac3cc612a51561640f8f48a793221ca6394871952310c79e54c7a9fa4814a6394aaaa1f543c7bd55259cf639e49224f658b260d54aae4e459d6249d2a71d03529c63d22a4dcc811e5219649398e6928ed529e4cb90f8aacf364c6ca91faab0732ec64094d128e64f2c7078d1d20d6560cab39583190253447078d1d17162c3465389310e1e4cfca538e7d2982503c7f6949b2a51559ea7c8fed281e4efc3878b6b1892315468e9473279641aca7c8fed261a525c9c586011d4a559c6a28b6b189232047078d911b16168c95592b724e61e2c7448e6d1cd239848868f7d28ee49b4795836f1e4e45ec1da93cf1c8a3d043bf8efb1eba46faab3ccdd194e3dd473d8e7d2af748fc890d37d256131ee72380b8aaef15547be53cf99c24962a44d4fd17ca383c5998669260e385ca3b4c5f98be54a2ac1d473279641ac64094d11c1e34746c68da91b1e560c78f9489206a53e480c8fed1bf24c34a0793bf240a351451f81cb279e521c5a4815d23ee072445f8f631ee23204460910f1a3a53e47f6930d240a072ca43903319ba31243008f1f1aa6383c6c78d8b046234dc7bb91ed1e820eecac0926d1eea3984a96d2ab247d5226ac18f1f28e64f2c8358c8129a22e2c66e8ca703962304a44823114563fb4a988df92a5a315c91d957718f554b67f68b8b05263204a7e8be51c1e3e6c72694871a6e54b4a948cef19e644847a0957b1e8954b664094d1194e2e2c3e18495200653f461393b9227655dc99f933d1cfe1564928951098f739f499f5489ab0628ac1188c8129a2383c68e940f247639f4a448e0f1a3a503ca3c8c81277e3514a3b930d0462537c9369509240a44145158f1f1aa631eca968277290e438409e815d279d53b679b933eab0751cc9e5906b190253446a98e0f1a3a36a46c78d8b19ba560ca3993cb20d63204a688d531b52363c6c58293171653b4a988df92ace3514a478f65110e329c6218f3c9ecb521c1d48d371b021e3c8f58f6518023d8c93485a50b0255ec62b8c492a5a54948fd556794063204a688ca719ba1f0c24a9003184e4ee4abb8121198a197aa76c887190253446538d531c1e45a468e8fed281e4efcaaa878f28f253b46a28c7b1a6e51dc6fc956729123af49e48e9902d6394c80855838c0240d4a7c903320323fb46fc940f277e31546249583194e3a94401887726ee4aacabe5583aaaa36043c78f651e821cd4ac08f750b4649d47449272ab031cd46248e7f1cfa55fe9f6923eaafb4ac473d8f74aaf716046a9878f1b0247ac426806f252a3c146408d4529a2329ca7e8be51c1e420436b8261241a4564703957b0b021e3c6c091eb109a01bc94a8ca7132644f4748933f1e6e04b4aae8393276155ee9838e9b267e3cdcaae8f27228955e674d9334aa133514a845577847e271ca88556991d239a49395509a20a542263dc3a91a6e32046a98e0f1a3a36a46c78d8b1fda4414a078d810f1e3124a968f6523d621346008f631fd651147b885a500de34264b194471ada0292abacd8d1b1655d27accf592641523ea7e8be51c9a523462b948ea69b153c9a6552d9b26381ca9650338c0208fc4e39032a8ab3384a2a5525994e337479b8a030242331432f550f891a43829e4cda9203240d480e8ffb17164f22717c5a92931529e3878931194e3374a3993cb20d632045c58b0d14064cfc99e81211cfe341ca2a94a71fda526ca8854a799ba329c4988b8b267e39fca2a870f1406048499e8d071cf62c347528e0f1ea234748829029249e316ca59937f013e4912ab3cc811c1e3474ab34f758c02329c99f8e15047e40caab3cdf9291254c474d9548aaaf1f948735103847e271c84f50659b1a362c53f957592d6468282fd05f1f15443e3e184952006443c6138f99278250caaa5d01d07d619b49dd4f61993e3a6470a549385a64462640cda92112406465d8c812926534c7fd8f61206a280c80e870f2ab2430c83c8f44a9a740743be86f329a5524e7b0870f2926320479b8f611b52422480c9035161a3fa47258495221e383c68e90df289209847f6920d261a503c9df915929822daca3c8e6d1cc23df48868f7b24da3c9c795836f2a964bf423183b5202a3912640cf610e1e3d846d49089203240d45868fe91c96125465d901d1aa6) (q (ReplayFast.packedGroup 6 0x404486b915128e9567eaa78c272b064f246a98d372913361c3c790cd1eae47aaacdcec51c01553e9e48c812a9e16a488755979dca433485a90a8aa9f3c7c61393c928e64f2c8358c8129fa2f94707954f2a6253e462f9587172a04041d48df92b2e203c9f98e5d260e315cacd4e5d96663972acbcc812a9e54c49e49473279641aca7c8a03075237e40808b95184e561c62f950919ba3c7c7098d452b06361c6a98d370f1e4334006884521fe3d748f389972b2e39747f994fb2912328cacf554f9e3e383c68e8fed220a4c34a078c492a9e49b473094bd16d62ccc939923d0aaa56447be54bd9c1e34747f6930d2a9e49b49e48da9075252f4a488df8a0573c1494a54bd984e560c0e18e0f1a3a3fb4a078e6118a631546a28c81220a381c8ac920d04c21b5c6248f192792361c8b48fdf1b4a36446c58d9f0526060ca3c923b21ae51dc79490111dc63db4006884517fa417496a8f5d230a3fd47939145297a3c147da82e328d647240c09164aa9f383c6138d1d1fda503c6248c5518a6337478f8d452b064f246c39473279641ac6408d5322d236446c5954f16d634dc40786e503861e3c86693f3001a211487f8f5d23ce265cac99011050e13b46518a912b3e180481594771d7a3ee4a388e171fea3a3c7a094fb21b23c9c92b958125d24712815cc4915fe19a4ab483d31edd567e0c194c11cfa4ceaaa7ce0f184e34747f6940f2b064f246c38d5322d236a469b83a90f1e43346fc800d108a406487f8f5d23ce265c8088ca32a9d54464cb931ca98b42349b253e999be4fa2aa7cc271a8a320481a818328f2563caa79476984f320461393bf1fda54c4a62870f1bf14d767fb90a8a98b51cc9e5906b277e3fb4a7c81831902384c6138f1f2b064f246c38d5329fa383c4608a3f221e4fcc86894c9298a32046138a3f27e623048878f1f2b064f246c38d530fca4d7400690ff2a214d766408c27277e3fb4a3993cb1182443cac193c91b0e3b8c78f87e5293228e46a98a3f27e6434483594f922c644648698f370bb653349ae80bf2b3d53167c38ff2ab3f43fc8f44f879d3e328c66550d1877625ac86885111ec6544605f91e89eff361c8bf83bb1efd309ea3993cb20d6309ca7c8fed277d56763da8ea917ae49d272ed18d219618c44c78286aa77562ca9d916a984f560c9e48d8728e64f2c8358c810f8612548018d5329fa383c6138183140639749dc93bf1c263fb4ace8cdd29d234dca8893c9190251cc9e5906b1cba383ca7e87c3092a400c61393b9277e3fb469b8e1329d23374ace8a03161a560c6c38d5316d65304acd94df1efa39b49f994c91e4e02fc7729597233a39448f555119f3644eca88800d21fe38a4acb94c91f0e567c8875511a7923204a3993cb20d6397470794fd0f8612548018c2727724efc7f68d3729d256747098b0d0306560c6c38d532a224f246409473279641ac72e87c3092a400c61393b9277e3fb469b8e1329d23374ace8a03161a560c6c38d531a36345c77295972232434c7148c01002643fc9308f71206e38646c9916f2976483479394c52b06280c66e94751fe63b8c58693c91b0e3c04a3993cb20d6362464087c3092a354ca7e8be51c1e31447c394bb260e3c9c33495971ef640ac75e8bd11ca55316a62910eaa2353247c3910f2b3e439c7938f7d1c821ed43b39510ab3f1f947f98ca31d3e332aacecc81277e3fb43e184952006309c9dc8e0f29fa39745018b0d12064f24a3993cb20d6203c2d493f3221e53a4acd8f9b22760d14720910d0f6a2bdca8880671f62208c8b6559ba9d233745868b6b29824434744891d27c25442accc7a12255531e7bd920ca9873a9c92250d79d3e328c276933aa9273b6ca4954bda28a3a5420894bd20893e1e5998f869cbb32049df8fed2a6237e47098a032b064f246c39473279641ac6a994fd1c1e363c6c58d370752337472e800d108a423487f92c90b4a38a47bb90d71e6e1fbc2649597299a53248e6910f0fca530a86bc3a91aa6346c68b956724c1397664093bf28e64f2c9e483a91a6e1f0c24a9003184e4ee47098e0f29fa280c0c195831b0e41ac6a98e5d1e6e1fbc26485db299a435c7f68c811c26108c50195831b0e354c772911905a6420489e86d71d2e098490691591c0e364c6ca95971c5230040098f631eba40dc2d294c72aea41f4756910f1e4e2d5c8e250d7a9923a8c86b95831b0e354c87f905d25aa47ac71495992b06361c6a98da51b3e3b8c3f2911922ca2f4498d5599ab2a3fca86bd35d22323b8ca614e5d9fda320470995832792361ca3993cb20d6354c99491630bda3b3c7718ee720623fcca668ca3019a197c38b881f2a214736751842305262d5c26391c51d1241129a6d1b1269a47eaa61d4c31fe54d7640a86bd01521c8470794fd29923a8c9df8fed08460a4cac18c810f86363468d8da51b22345c68882d3243244f49ae93331b2636548b791cd20fa4834793915925fa2fec72e90d6ab2b328c066933aab2f0eec4cb910f28ea3fca84ac7e52129531e3e184951b22362c8ac8f7b1c0e09dc6c98ff49e1f3c3c74a913ca9870334a61558f9d42234499d53c999024f24ac794ab1586521aa55cd1d240a52aca63930d18ae54a47f6548f814e4112ac7cc812b1e3514a479487279251cc9e5906b2b06383c68e8c432b2e221c5de92b30c02) (ReplayFast.packedGroup 6 0x512c6a18d4127f23832b16c7112c0d40fe2e490b11fba4ef2b14cee31afe350c6a081c327f24464706800d0e224174b034e37882e38dc8ead2b9010157069069159092a400c7cc95c1092a400c7cc920d22b23c9c8ea92fd2c5208ec42293290992176c81f55c1a38e2fec97e85dd23ab097c34c8d4112ca58ac8ea849d162a22bc8d791ad0cb23c82b13c4db1afe44645fe9185001a4b342098845272e3f7c9069159204248447e9962b25fa58a48e38f0517f63ed4b1395c11b9e176c29d8ec726e558ae12f8699252958a67938f5d24ba48348ac849525fa40e44e18f7b0cb23fe2b13c4db08d60f9494a909b0b0249a2ab0c9652ac24312b12d5731c0e3e8c7155623856624f469b8d811f0a3e847b98013148640041d491f0ac43290c5fe9534a09f3c9c59981292866419c19c85a90fca413aa9ad5352231587e4078fd4abcf23ec40795e7242d5876777961b9b9e4b62b0cd61911993d6669b85a90fca3d648005619964e2b4465d8cf6ac2f3a5420891f4ac2b358c687905d25963ae49ca56079dc6581aad9cbcd2b65584e69b85a90dbe254c8f592139eb646827a1d0350c02121480c8f432426374c6eb8cf1208158465ed960f9f5a58367e3930ea15f1804857560b93da2bd48655607ac0e4e52a15cd671ac650aab04d3212c0f0e0c98d56058b523b8c3f290eaac0738e470080d126c158068338fcb891a3f2aaffc2b31dc63e82afec7111d8234dc6c085a90dbe40046008013044a3dcc7c28fbf1d9257340ec80271b5957ee8de8a0b238557e674a862d23e957de0c1933aabdf0c0caf791e6abeb3144ae98f9522a63f7c9808f50abe734dc1d487331c5157c669b83032bd257be87f8ee52bdb003488c55eb9e82008c86c55e98b5238a2ab7d56f0019579e6de8fd4a7b337343ae8df6abb7576c8a993d924d9576eaed926aaba7314413086d721023fb48bb90692ba557963f095c0abc735fc77282d30fc24464739d0b51f494dc67399370abc3053c16c8c22a7af4f5cad355df9f46569aaeecf512bb74f5c98555d99afa575e54e87111f15575654e8f8aaba73e8c85b55d19cd6573e20b922eab9b37246e19262ab972f046fd55c99d7a09dc8ce55c7a26201b2ae2c3dd2131570e0ea9072ab830f9470050999ace358c84c55bf8fde4592aded2b50b5542b66878a9d215956ee0c1922f26763c5479791a2ab733734988505f953a417aadbc53b26c9417e6be85c30e22417c71955019cd65402adad1b7070e46e285dc2a3217556ce1ba8c22ab63338c674924aab5f07547a255ad9b564f5480c903503061a4499d55ab9bce49a2a80c41724e205fc665555d8f1e34dc6c083a923d63d8c2d2955d2a0246c2ad4d30722a6508aad3ce1f240e4c2c7cd9152a94f3ba4a5355a5a66a216c99b55a3913a36047748fa0ab4336047468e991f0a40429fcd3f91f4d3946137889d1c0a39448f34e539c9a526c72c8fed22ee41a2ac0cfa922f244fc834914328e656047a88c531f2a44dc7ef8e0d1a1e4c2aac0d13f20d2450ca398f9b240e3f647ef5473a7f2344aab9cfa3272d3f667ca8e4d227e41a2a7ed3a517ca315c983551faa3e3204a7e8e0f1fb23204a7e8be518a21974ab94fd9a27648147cd92578ede521aa9fc92d2a7d547e64094fd1c1e3d4468e951f2956521c92b951f2956521c64094fd1c1e3d4468e8fd92a3e52aca438c4328e64f2c9df8fed197641aca7c8ca90396221c6394fd9a27640a49368cdd03963e6c6298c5518d212f4a688ee51fb2443c53f8fed28e64f2c65d906b29f2280c6548d7f2b023cdc0908cc50cbd56067728c811e12346c68b9163108a42342d2956724c1495e92b8c43190236a44918df9203240d44438ca9039631ca92bd13b20523fb4a988df911423e6a9f3c00f27cd3ee642288551dca3fb4a3993cb197641aca7c8a0319023c248bf8f370cbe3cbc5ca8047221e3fcc5cf931c9fb33fb4a3993cb197641aca7c8a03110e072c6548cdd188632047848d8d1b1e2e54859946f0a8a197c77f82871e623cdc52b93f31afe26dc7ec551f990236a48448cbb2032407481a8a032a3e3ee4a8f8da9211240647f48cbb19023c24a7e8e0f1ea2347468d8d1724ae547c8448da9039632a46219019206a221c6395257a27640a49368fed1f36487425e8f6728924a6c6bf917e9f7351f41ed8cdd195253c40908cc50cbd3e1e5cf87bb273d547ea7e8be5290e481489d8c511c99354e7508ffaab072e7ca4c53c995fe19a48c64c2792aa553e66f936eaa9b55347fd4c8199763202acfc38d247552f62d291fa99033204a5e910f2b3e553c6138e13279251cc9e5906b2b06354ca7e8be51c1e547ca7c95092936060c98394911f0e3fcaa8fcc2727921e3caa795831b0e354ca8f8d3723d552463c78d871dc61f947b68f5723d1547e6138c811fda383c68e940f2b3e4c349368e611892315465594bd221e3374aa793c92b0645a46c68da51b16367c0098225206e4b0c7b38f6d1dc63b9c80891e51906328c8cd8f272a3e2b449be92b0a97b560c6138e13190252f4a848e0f2b3e53f45f2949b260e51cc9e5906b29f2060c86b8ff31dc6553c9e48d871aa61e3c7b6800d21fe34dc8f554bd9c1e567c68e8fed261a49b44608cdd2a9e309cac193c91b0e354c8b481c30f1e34dc8f582251ece3db49948ee31e6e))) (q (q (ReplayFast.packedGroup 6 0x1b5c90590c72bba2f948348e4d227d5aae60a90692b4e3e547ef56a9988e39bc608834d286221dc9be92b0ad4f18c472f522d90aa3dccae6922cad4b321415f56a3a37a470c37b9038ad43328474f8e63188e1974b508e9f10ee4aa471256a1a3a65a1c63c8e5f0e3247d2b4fcc1520d25772b4ec34d24e15a6e9249131199556c613785c31b0201bc26d8ee92b461c447c28d6b08423fac94a8def0ddd5a4e0b19628ad33221c624923b13de3cf2b4acc4305be31ca671d1351fd2381c8ac920d04c21b5c7d4917919c65a548408fed22ee41a48a18f951fbe4c2c7a893f922e238347378c471e865a642e195a71956399cb4994731a6e22742ad826f1b02568c03791e71e9657bc426912d1fd64a5464f8e991bde56c405290c3190a33849225693a26a3fa47039159241a3f7cad391791c1a5a4c8b85699a26a3fa47039159241a098436b90811fda45dc8348f951fbe4c2cae98e1ead1b04f42bc8e02a15f3b7c85756979dca434ab4acf4319c644d47f48e0722b2483413086d71f5245e48408fed22ee41a48a18f951fbe4c2c7a893f922e23834b4a95a72d2651cc69b826f2d2e44d47f48e0722b2483413086d721023fb48bb90691f2a3604137889d1a6e136c8f382251ece43348968e511fbe569c7338cab1cde3d0c92595b1193e5a34b4c8ebd27ce419ab4ccf27180209bc44e8d371cce32ac6238e6f1e860cb49cd8ec91d963b3c7769699188e0d349175699a48a321493187e900a6373c7f394cd20ce3ab4474800f21215a5ead18f4aad2b44d47f48e0722b2483413086d721023fb48bb90691f2a3f7c98595d31c3d5a4e7338c47226a3fa47039159241a4f9c917946f124e50cc72d923b033e3c2425e9691a16a44b2b47d1d318fe4cd2b46d06b0909492e13086d721023fb48bb90691d263a647e7912d0e0a425ab40c023296942be3f08fa49e873d0c67690ae99c744d47f48e0722b2483413086d71f5245e46718dd721023fb48bb906922863e547ef930b1ea249ac9fc91711c1a311c7319019206a5464a19968109b6569cb4494731b0234dc36f85a92002213411290ff1fd63d9c9258d8100de136c7848b27225a442c6f48de72d0a487a925d23b124e48bab42cd2b16615a068ac920d2616574c70f4ce3a26a3fa47039159241a098436b8fa922f242047f6917720d2450c7ca8fdf26163d4493593f922e2383467196812b4e5a14a8c968928665a2ca395681a26a3fa47039159241a098436b90811fda45dc8348f951fbe4c2cae98e1e99c744d47f48e0722b248348bc8fa904c21b5c8408fed22ee41a47ca8fdf26163d449fc91711cc639bc70684852cfa37246e2906b19c633a46768f432a3250ccb4084db2b4e32ac9258e9b1d3e44b47a58d7f2c5a1c44b4184c4ad17136c36f8d810b5234dc80082251ece30044269159241a098436b90811fda45dc8348f951fbe569c7318c4727ce48bc8338f15124e537c593912d1b123db47658ecd1d9e57347f3876b252d3f9e6008f5d109a4a348e18fe723795a267318c470ede48bc493923aad0f3284a185685a14a33e47a156839fd61082b40d159241a4c2cae98e1eacff36140b18ee321a559f641b9018acf73b8c7d6549f937659dc79e949f1882501ab3ccee915ce597c8b1567792462284a0351db9f6e25ac8628f8d20f94abe13793b8a1eb0eec6c08fb72be147867848d7d279a280c9e98cbb20d638fc6d38dab1ac635946d08f07172a197c79b91e1025a4ec41c993b902ba1c248db86bd10fa29ec966965921ea37728f0cf371e1233cc6778c5d18ae437c8f091630b0e0034957905d25aa476c98d8f3522c959d629d9562ab5735f45cf960912d621542108fc720ba3fac2d289a9277238cca0b8d591aae355429d95b52b561bbab39cd2d234959c615b8349285d59be2a084bd285d59b649188a124ed418675e8f0704ee4182b35ce13218d349616c8d7f1c563f7c6cc8d951f6a578ca498d252cd30034b33d18b23ed578e6bf8e2b1fbe3ed47db94932bc62ff476291852bc959967409270acc7248c450942eacc34e945f29640a7734ee49d293fb227d580e7da8fb7250e42acb01565f9b4e358c6d0800d211a417496a85a5263656feadf9566acbb047c04d9406acb744ec5938f9aacb335846b28eef2caf373c931545f925a517a9cecd19273955567519654a8273c0471f8dab1e121b8c55090df27be3b8ca099615001a458c8699554ac2b358c82e96072c2959568228b1723e9594e6bf8ee51f6a3edca49965197fa393c8c291b51d8a5792b27cdd91baa4294b26d0211fa6376c80d8cbb20d547fe8ff8e8f1d663f946e6875d2c97009c98752ff99ea4bfc9825649ab1e234495480690326432a71bce6b1c6d591e7939159092a0fa433492fd1ef62e6475e91b2ac8b1c4499050b58b86433485a8e32ac871a7ca2554ada15a4ee2b1ace130f86125480196411c0e35146a38d4922e24fe4b1a8c512c7e1b5c803913f218e52b2b1ace4d2c6a44fc80386d6a7f34fe460e8fa6ac83315c9c48fed21021b5c8038e4d227d58fe7a8963918ae31448408e071fda3514814563da15647241b3928b2156308c8e48dbf26ad58ee65b8fe4a5ff18046798cef20e2374497f55ff9b0257fab1cd0812c6f3fb49c656359fde503ab19d0111dba588ab18cd37075258ac42691eaac5f) (ReplayFast.packedGroup 6 0x12548018c15200e1b5cb1f96ef1c0e38ac840893d1b02387c7f690291baa36546c98d372c664ffc7cf91591c0e1f0c24a9003182a401c65d9625023e5b9c08f86d71bb64564810920f25f64c146ea96d70dbe34dc08f8e63210238ac7ef95ff2ade40447da95f919465ba2b6bd0df1d36329cb6b56e7adce50ca7cfd64f075247ac1128f6325be16948d791fb1e4e2bbc8268e632bfe404474f8ca32dd243bab1ec89d12d603f48d7955b20c140b68168012a0e33b5c9b256a1a4e25a82b19cc112dc248348ac87c3092a400c60a90070dae58fcb7796252042483c6238e6f2d563c2469b9633113a0c0c957873321be569c70f8e072c9e3a947ef8dd51bb632ec8408fed25f640a46c0893d260a5b4ca4e84211ee6004c80085a9101e337465396b32dae4cf47468e991d223a74788855920223ed483887110fc258f2b19d6e1241a45643e184952006305480386d72c7e5bbc78496252042483cb5593b91c0e37546ed8e2b1976387c7ef90811fda4bec81493ff260a398cb199159204232ec6ed920f25f64c14b778e2b0dae420449e8d811baa429469b8f092c4a304c3e184950dbe16a4800884d1802004c87f928d1ee23d747b9903702823e7c0f68fcb21be3dec0078e5720221c447df81d92de53e7e6ed9159204232ec835901b1c5636646c987c3092a593c8f8962d20223a7c7cf8f7b0672258c651912aac6750cc31896a70e3257e47da96e72c9e07b486f8e572c6552766c095a12dae327c8088ee91f095b5eb6b949d20815b9e7318631188e48c459984e12b225b9ab79c0272779395e7528e63188e39bc6088e57193e48c4919904126ee338495856f19d36398c90792fb1826327cb74904523ea3c9c0538f0525fe56cc83d93bcaddf1f0c24a90032772381c6a38d492ddb4fe470656eba0025ade0098f631ee63efc0ec96b6ad4f398c62396a6ad733c9c5e996b912a64bf2b74ce9f15a24aa466556e79cc6397c38c835d228a31f4720563ba4223674b1d512b988e32746e68fe5085e15d489556e59b92371405256e39b92371426256e1982a41a49eb56df927a360469b8ec105661c4415f85d71fd6498c4268aa320015b7674d8c9f26713e7e7318f9f2d622332b6dcdc51b923b0438895cd0bae1312b6bcea5188e39bc60896d6a93b3a946238e6f182238543b383eb25565acc3c5866129395b5e670866d2dad5b666238e6f1822427c927924d24624dfc1a68c98adaf5acc99f56d5a8423f4a72bcc9f1d36395c7b056d387d619b4820564b99ba1c3c09052c79dc64b1ab5ec70f0cbd583e7b9801329db24f480054579b3a3ffa830c93d23d1395e1d192ed199555be6c3893d2ade524ab55d6ab18a2395c83096ab18aa1f0c24a9003182a401c36b9457241a4564b1f947329da399c7378c4918aa32acb07863125d648cc9b58cdd19524ac2b07cc57241a45647038ddb1a92351c62887c3092a400c60a90070dae58fc9fc8e0d21023fb46cb8d951b26589485b8e6718923e640cf960f1e1259bc45090df2c9e3b946bf95e312d629fcb6296bd0d7a16940bf901f21aa3fdc65490112d9e3a4c696933b1e5e467ab07cca92b1953b636b90812c7e3fb462a947327fe1dbc654958ca8af574cb555061aba64834b1a9158ad7b5ac4b5e8f7b26bb4d742b656bdad6249c47bd8f1514d63fd2b68c63123a24bac03656a182fe332ab67c19f12d638cab10cee32c0e3dccb10558d9cce3124ac68f3d177a49c44939272ab1b399c624823117ee5632b55d6ab241a4564b6787c3092a400c9dc96ab241a45643e184952006305480386d71c0e375465d8e1f214a42047f690292d4248348ac8e071a921f0c24a9003182a401c36b963f1a8e4fe47068c1128e65b4490691590dae42047158d971b2a364c62396250f86125443b8bbd00da5af495596b125ca40447bd8ee9153a1c446be95d510aa3f1c82e8f5d0b4a26a482a863125d639f48308ac32c8e4634664914ea0c3593c13b90612b923fd486f8f0928ae3294a7656d1988e072c6548c72ad4348348ac8e071c3e1b5c8408fed2052376c835901b1a9258fc6a393f91c1a38ac7ef8c1128e6311c73796250f8612549ff865d2d4240446be96d11cc6311c90691592042400c5de806d2d6249c49718f7b1e2a18c421795f91f323f947da8efd1b9a009c76e960eada343b486f96d11afa398c623915920423b8cb168fc71ee658847db95f90e32233472f96b11e2a10bc7bd964b1fc95b467d59432ad9f58d4b35d66b17c95b3643b8cdd25615b2eb58817f1c495aee6508c471822200c43b8bbd26ee4aa4b5d92711cfa3892b5dd2a9188e39bc1a696bb25615b2671b8f7aad8f311c60791d31e7a04f45fb934b24f648c2b62ca7f2d8725ac57391aead8325ac8d75055a41a3dec80190551f3143b632e8ea5194a31cc8e9866118fe5acc876564b9dfa3734b2556bf9d3e332ab55d1791f52482c9fc96ab22e15af66238877177a4aa4b5e887725523284b5d96a8ad7b49c473e8e24ad7739e466556b98a22467c7ee96b7804e489a86ad05d21aa3eb401392daa58f44640068bfd20ba43547d68027258d5ad66be87112baa3f1c288842110aa17e4af08029207d56663188c4719be5662890d12124655ace0bc83a326ee3262b58cc47001e39ac93856af80da4b948a756ad90aa595c916520b84c2)) (q (ReplayFast.packedGroup 6 0x35f47c58fc71ee641745b68bfd13525a5464c87c3092a400c60a90070dae591cb1290691b6a4ef48d6963f2dde59cc54e8d971b263ba49f3935cad2b3e64a3793e71cda399c7bd919d2c9e05ac13b9695194a437c7bc9162accf053c16c85f923ed59ce3e1849520064ee470351adac7e5bbc6238183110e1f0c24a9003235a125480193b8a35b381c6c98d971c5642048088ca127ce46b49068f7b1e32067c19c8a6b20aa4d74526856d1d1a407c7fb933b1c663cbcb3951ad9f3251bcb4a8e672c9d4ef662388870f8612548018f09277a46b4b338d7d1dd21b5cb1f96ef153a1c4499088551eba376c6cb8d931e1248346238c13110e1f0c24a8f192d6a415484294792c9e32a4b4651ad9f320b7c6548f3ca77b1f0c24a90032772381ab33cf09241a1b5cb1f96ef188e221c3e184952006599c80193b8accf381c6c98d951b2e36647159081202232849f3958d23a63cf4b278eff0af23c7c16f90851f3241540a79667149936d6b2387c3092a400c60a90070dae58fcb77962520d232646da8d37277a32643e184952006305480396472c4a41a46da8d370dae58fcb7791ad1b0a0acc9dc8e071bb642047f693ff127a1c44a8c96eb1f314ef69de8d8505664ed46ed90811fda4ffc49e87112a32479cb5b8f98a76b1f0c24a90032772381a9decd372c7e5bbc6238c1305261f0c24a9003277a400c9dc53bd9c0e364c6cb8d991bb638ac8408fed20224ffc6c0893d1d3e398ca8c93e7245e3e6478a86df0b5257a44268c011ee23d744b18ff91b9a3c9c9de91c71e0a56cab75c5a92dd546b678486d72c7e5bbcb1282930f86125480191ad1e1234dc36b8c47182a4e5c9da90e32102546486f90111f32360449e86df0b5240047ad96e0a35b381c6c98d951b2e38ac8408fed20224ffc74f8e632a324f9c8fa9655208a3e6478292fd1e4e46b4a548ff89b6b304436b963f2dde58946238293110e1f0c24a900328e636d436b963f182251ccb779625188e0a4c44387c3092a400c78491211c563f7c8408fed27fe398ca8c96891f3248bcb2794312d0e57e464d8ca520223ed4b6990dea2431f0c24a90032772381a6dacdb51c0e38ac7ef90811fda4ffc73195192d123e64917964f28621974b4395f9194a40447da90df0b924e426dad003277140b60c18ca12d7d5b4e38882d32c415a06a668e9d267e3854b40550197b62b54933564f9c3e3fbc814535d9e3248347bd935d20a9578eac6942eadbf15b47fb91b29f3f1aa4b55cef72375591e8ac920d2ba6305483493d6ad730b7c79e56e19d36398c1498c9f28363c9cadd4c9999321f0c24a9003182a401c36b96e12d7232ecb2396ab1a6e3e7c44e96e118a242dc7ef8c5722fa483c3e184952006305480386d71cce311cae990811f2a48348ac8d81127a568c70391e72022364c6ca8dd51bb63d8c97d85a5260a5b7c44e8d371b0224f48f380131c9e315c8ac8e071b2a364c3e184952006305480386d7188e3b94af18e932c9e58f4ae494331ef6328ca80564f9b02227469b893d23ce08947b3917f1e6e315c8ac8e072c9e5b5ca1984e11cad5b7e86f8c9f1d325b7c8408fed18a242dc5b596712da654b4a6c56dfac9e0ea4b1e91af286609dca808f7aad73574c90691592c7e5bba64cd66b2c6a456490695d322f23ea4905912ba7f245c2b23cf9f2d561ccc1818f09113a5b8462890b71fbe315c8be920f1cce1f0c24a9003182a401c36b8c472ba642047ca920d21be45646c0893d1c0e37546ed964f25f62dac98292732da6168ca6c90111dd21c447c28f5920ba50cc4d484e12c8e55daa6ccf0d1d325362abbd2732aed3e7eb708c5722fa1f0c24a9003182a401c36b8c51216e399c65596ab1f3e58fc70395d32c4a42046c98d951b2e36646ea8ddb1fda429483593ff203634dc6c0893d22561f0c24a9003182a401c36b9081127a360469b8c571c0e376c7338cab188e39bc608809b16d64904939923d27065a9c2aa8f990dbe16a48008f6319ba1c3cac88c991efa328cb5c9010a257593c1d4912b075224f46c08d3718263c240f690df2dbe3a6c69b8e67092a400c64f96e92caa47d482292fd1e0a3c9cb198f990dbe46b48169000adbf404415987112c4640047648edd109a30040098feb25123dc47b993271f7e5b7c5988db51ada4ef46d98962a25747ac1128f6325be1694ab391af15de413449e83a91b0234dc8f58c011ee2311c7378c112bfe404466e8ca32256258c78a91209f3f5b848ac920d2ba558ce7338cab188e39bc60886312b264bac595936b24914e3e6c082b30e223b8c9c756e18f86125480193b92d565b8490691591a6e58cc3e184952006305480386d72c7e5bbc7038d931b2a38ac8408d81127a3e7c44e95a323ce40447b185a52dea58f41d491af23f650cc13b8f371ef65ac459496f2adeb58ccb5596e1241a45643e184952006305480386d72c7e5bbc7038e2b1976420449e8d371b023e7c44e91e7044a3d9c0098f732b46404470f8fed2052376c810920f25f64c146ea96252c9e5bd47f6967129395bd686f8ee522fe578c79b8e932dae50cc2708e56ade7337446094749caf337465184ed28ea454499d56d7927a34dc6c0889d23ce089496f8013206e393c7b18ddb1baa16a47bc96e78f7641ec71992271a5a1c7c8cf4f9fad565b8490691590f86) (ReplayFast.packedGroup 6 0x39b473e8e6b1f4a46d47bd8d231e4e06d40b582bf25fa3214b24969b20164bfa7e0c631188e49c43488fc0a3ab43345fe8e4f1dca1a7c2e18c47033e565c85a8fa51ef63c9c736800f23a95a867318d45241a45647039021188e31943e1849520065aec74f96e92d8e3c2455096dd2d423a7c7318d45241a456470387c3092a400c60a90070dae40b4b1356a19f3218c4b50562794fe3c646bf81c309b64e5c7ef8cf519e633bc6a296271dce3b6cae08fb4adbb42bc9c5818319955a4673591d5a3aa3cfaac0cc15193235046a190692d3e4fe470695812d225b747ca938f19463d2ab6ecca722595a46ac08c992d3e30548348d372d223e547ef930b1a8635049fc8e0d2c4a4564b6e958119325a7c60a90691b0234dcb488f951fbe4c2c6a18d4127f238342ad95732c4a338c36f85a92002213400982251fd63dccb6a8d431a824fe4706855b1b021b7c69b85a9200208947b38013206e30047ae884d251a3fac7ca8e67195655cc8be9625188e30446a281c302c65a4cab790cd1eda5b947a58fcf24d63a34b09968b2c023f2cb188e5f20ce45ec38c89c32dad5a2e2ad8d810dbe34dc2d49001044a3d9c7b68ee71d1a3b2c6c48c01188e39bc6a2966724d25a2c6e7860124c643646428cdd019a5b9c92456d5a25a5b542ad8d810dbe34dc2d49001044a004c81b8e4f18023d744268f19195645f46238c651a8a3a64a9685c304de394472d8ed52d9e515c15b95690b46382aa2bcc471cde515c7ff92691b9a3be49ec8eef24c63cbc59b8c851846337489c8f0b02fe455aa96d28d1cce45f4623926b287a5b84a96915b2c023f2c975906711d2490a8adce992cce41cc665915b1ec15b567a587111f7e5b8c0ec80271b595b7682396dd1b0234dc2ad81c3271e3d2c97096d4adbb44b4b6e8f4b235a50f4b1956dd8c62399c6238e9924664aa466556d5adaa49aa970cc470c62399c91992a91d3e332aa96ce991cce311c6078b6b2bca54b497092e3226247d4b2a96dd16463132b6bcbfb238d584e7338c472bca026c97192eb208a595478a8f272c2645eab73d131267554b6a969334a737311c15b8b6b2b25599ea2b96669dab09bc7658ed5273558f64129190a71f070c0b1938eabcb026c5b59242a15f515c80d8fd2ad23305483495a71f2a3f7ab6ac89d2bdd46b613795a2ac0318c4007960128653e2678080fd12d63e22ac0cc991a863504b4f93f91c1a305483496252ae6384c8638be51ca6311cac091ad2daa399cb448f9528de4f9c9178fdf2866249c985923b24d63c2425e8e5b033e5a42b6acc1520d2569c7ca8fdea35b3264b4f8c1520d2350c6a093f91c1a384c8638be51ca6560430091ad1f2a5b549a58ca1194a42bc7a556d59932305483491ad1f2a3f7c70990c717ca394cac0920b195256329a5c5c3182a41a47ca8e6709b658948ac8c47181e3194ac68f09114212f48968ee5215a43340e18d7f1e9600345fe92cd1c9e5b946da817f07a62ef44e8934b219a2ff48c28e4f03863b942e1957322fa067cb678fa5216a32ec76287bb2daa5794665963d21b14d2e82382df0c6242cc9a586d10d22446ab33ccbb2da958f674b8fcea15f42b48964fc1981e0f4c4e88fc126955a560708dfea35b305483495a71f2a3f7a81fd01f207d4ef6731922e9b6b311cb58927120ce18c475e8e5b23695b4662396d0999333248a74cd799ae446ab77cee31b064464ab0800d1a5641749ca520ba616569c3b7926a99333264b35d66b2c6a456490691791f52574c8b8920b27f15ae662396b8ac8f361caf852c79b064b1a64cc7c3092a400c60a90070dae311c6088c990fa2591cb12963f20d25bbc6da93bd28e6227469b91ad1c563f7c8408d81127a5a54ad191e72022004c1128e4f1ece42bc6da8c112c8e1f0c24a9003182a401c36b963f2dde4ef4a39889d1932589483491ad1c56420449e8d371b025a548f382251ece004c81b8e4f18023d744268f691ec6568c8088fed1fbe376c6ea8d991b2e36546c9920d14063c642d4963d2cce4154b7396d7210a45fc86f8c9f1d3259ccb38964d299a337451f812d2a7959ce5c59479266a59ccb2750af9f3251bc7368e751cfa42bc7da95a1193e437c77291191f4a3c447828b99229207a497e55a1988e51bc73e818319955a563e184952006305480386d72c8e58fc60893bd28e65bbc64c962520d236d48d68e2b210224f46c08d971b2634dc44e920d0606437cb4a87c3092a400c60a90072c8e58946da86d72c7e30449de94730606437c78496ef193241a48d68e2b210224f46c08fdf1b32365c6ca8d931a6e22745c58f190b5240044268c0100263da47ae8f732cce4154ad094792c9e59cc99a8c9f20221c4487b5695ad2a404477487111f0a21542108f7320763d747f590ab25124a2c94780132002203c25f93571e1238ac7ef963f2dde311c73794792c9e36fc49e8d811e2209245988fb50fc2579a6dfcca71d4a3c24715893d1b023f7c5c593351d223ed43f095e7098a321466e9244a6af3dec75e8ff5238600a40da8ec71846579c9ab8b311b7e472c99356958306327c74c8ccaace74a3c7f58f1104923ed43f083e52b663f5459851ad8f86125480193b91c0d4ef66da8c152c8e5894834920d0f86125480190070dae58fcb778c471932221c9de91ad153a3ba4b398dd50e22)))) (q (q (ReplayFast.packedGroup 6 0x4fe470684db188e338cb488e67269635fc037920d22f23ea49fc8e0d09b655cc8be8c471ba25a243b786012b1a3284ac08ee31932411cac98b6b0e6a3d04b3385812ddd4d2eaed869f215a433485c9581001a37bc65092cd26962cc43008d2327ce51bc72d90b4ad2345649068e13218e2f94ad38fd91fbd5a6ea398d3702c64e3cac0968523ce227436f95db208e398c318927102fe435ab42c1631afe01bc26d884d044a3fac7b3910b1bd2379cb429294addf2594b778d212ac158fe25e958cab033e547a55187a9263b6c8c3566bacd6456490695d3182a41a49eb56358e225baa64ccd7d0e2217b4b168ee308423dcc7f58bfd1662379c9954ed59daa326490691592c6a4e945f24c99993235046a18ed522e24fe470990c717ca394c89f90692bb93f8e7198fe3235d3b5e76b8fa49dab3b5464c87c3092a400c60a90070dae560490691592c7e3044b4d94731a8a381c8408d431a824fe470693972c4a328c808938f194e437a76acc990f8612548018c15200e1b5cac0920d22b258fc608969b28e634dc6c08d431a824fe470684db1a8a381c8408fed272e315c810920f2c4a384c8638be5188e338c76a8c990f8612548018c15200e1b5cac0920d22b258fc608969b28e634dc6c08d431a824fe470684db1a8a381c8408fed195e315c6598e13218e2f94623969119321f0c24a9003182a401c36b9581241a4564b1f8c112d3651cc6a18d4127f2383426d8d810dbe34dc2d49001002640dc4268c011a8a381c6798f4521024e5cb12902119c647fc6a18d4127f2383426d8d810dbe34dc2d49001002640dc426928f1fd630046798f450dae42049cb8f090b1635346a881632b665b9486f8e9b260a5bc48088711166257847ea51ffa3fe57f473182251ece21347f58d8109b64e5c6238d4503864e3c7b696e520223b347678e8d2dc2089478a800f1ef63f9c3b58ddcadc348cc9548ccaabfb437cafe81a3188e5b84b1d96f0abfb57f480851ff9cc6136c6c086df1a6e16a48008013206e30047ae884d251a3d8c3e184952006305480386d71a8a48348ac8e0721024e5c6578cb32c4a40846238e6f182247fc73184db1b021b7c69b85a9200208947b38013206e30047ae884d251a1f0c24a9003182a401c36b8d45241a45647039081272e40849c78f6d20223a34b7496dd1f9652b4b1351ffa1be3a9474d93051f963dec00793e725724bac919921101024dac95891ff1e9e4042b48d5a91ca23c9c5358f7b001e5a4276acf991daa18c46238e632572217c8a64ed5ab52170c137889d1ca23b548d691e71e4e40446008013044a38dc7278f671ef6433475e81b502d609dc86f8fa525fa3a6476495cd25f6566427093992c922c3497f5599a15e4e2c0c18ccaa95b4f9c7bd56f1988e5b84b785305a72e33bc98296dd202139ce0e190971dca39cab4dcc990f8612548018c15200e1b5c6a29581241a456470390811fda33cc7a28d431a8258fc9fc8e0d272e33bc65a8caf18ae32c4b128e13218e2f946238c1119c65a6c6488c9b1942329480890df295a56a4731959903863b8c6a18d4127f2383438884db22b2408424a85c92c5a58a442a84211ee63c246a689651fd6308caf08bfd260a2cc478b8953210a4cac5618f3125fa3cdc8b68bd31c824bdc1ae5599a3de3e62b4dcc991a8a560490691591c0e4e5c3e184952006305480386d72102338c70990c717ca350c6a0963f27f238347f696252d36437cacc90111afa1c4475284db18ae319480595a90b862a7477495d50842417461189a91e2e410464c8d452b0248348ac8e072042338c70990c717ca1f0c24a9003182a401c36b963f272e42046a18d4127f238347f696252d36437cacc90111afa1c446328c57201656a4aea905d1352170c54e88551dd23a946798f4519de311c7378c1121464c14ae0880326ee5b32820cf9905be18c48208e6d284e46cc7848f272d5e5ae28f7c2df0c624ae442f85d0a08318c416f84db0b861c4454e8d7d2baa10846118f17188e5a7495c8f3d09263c248a78f2720bd4c16b338fff1e8237343ae80271fcb3be4988569d988e39bc608969ca0173a946238e6f1822398c805969d900621dc5de93772d3a4ac2acccc57241a45648108c4718ca12548018f0d2d763a6480595a9205a39b47358f7b2b8256648ac90211fca298cb654fe5a15e4e2c0c18ccaab333e64acc8fc504ee3f940c18cca9fcb196467a8cf319de483c908963b1fca4bec9828d9b1b9a4f1477e8085208229340a4901725aa4c5416091ee9f8b42bc9c581831f89570656185cd1e7940b674c96bb241a45648108c4718ca400cb638f090b9a5b74b658f9905be3f0485956cb8b86067cb6789a9037a407c92e8f5d1f965b2c7bd500b9cc61b8cb63569b9a8635049fc8e0d09b61f0c24a9003182a401c36b8d45241a456470390811fda4e5c6578c57196640849078c471cde31940e18d7f2d36350c6a093f91c1a1f0c24a9003182a401c36b8d45241a45647039081272e32d46588c471cc65a84808900b1a8635049fc8e0d0e2235fc0e184db182231942e4962d2c52108481d8f091a9a3fac90b96c72bc22cc478b8803210a3cc4940813d22d9402e7cc86312572217c8a6569bab52170c856869f1dca4334808800d17fa5aec9668e4f2dca4bec8ea8f9905be18c48598fc11d02) (q (ReplayFast.packedGroup 6 0x311c8a987c3092a400c0e5912727a632ec8358dd51bb242944438ca918e5449e89d8f9b1cce48bca3789271f32415491d8f5d2cee21f489356a9a1be5a647cd96a9227543b676a8ce31a2a343c70691531c7634648b790691c0e48247f6893f17ca43b47299385286258fc772869f188e358c6b28f951fbe569c0e18d7f219a399c0068bfd259a393c15f8eff1aaa1c246da90a1177a04f465490b2ac7f44b4652963f2b4e3e547ef5699994a311c73384bd2d31449eb6293d4ac433e348fd5431a4da3e8c90350ed99c638ec83495f52bbd5aa65c58887194a3a9462396a929165a3e65285412d1d5a66b4c922e9dab398c7838c471cde3044671917d27a638fc36b8d151a1e38348a98d191ac61f0c24a90031daa48348ac96251c0e32ec6a28dd51bb238ac8358fdf210242947f68887052651bc917893f1f324fec9c296891f3644ec32e968721da50c4afc901121be326cb104ed599c634546878e0d1c76346483492091fda24fc5f28ed51ca64e148938f951fbd449ead3876f1952563276acce31c7641a4afa95deac433edcb10500b9d4a398c6238e6f18223294b4e90ed2015338e3e184952006338c76a8dd9224e4084b128e0718ae31849d2939717ca590460a900720d21b5c906963921023fb4b17964f215e51cc2ad8d3700de3604b5392950f8612548018ed51bb2449c70393a517ca59047318c152c4a41a46238def0f8612548018ed51bb2449c70393a517ca5904b538c57182a401c36b963918c242bca398d3721024e5c7f6962f2c9e156cb129069241a40846eb8ce30dbe16a4b21927b109a3004009968520224a347ae903721be327c74c966b1ef63f2cb6e81a32de137be7cc863125d62ea48a65295a78e170c44e95b11ca257bc8f390111e4e437c4268feb252a16045af8def210a2cc47858e99193e5064acc92a90cfe1e2c9cc56a78f8612548018ed51bb2449c70393a517ca590460a90072c4a593c62b86d72c723184857947302c6437c8408fed04de4f1c2c58f09272e360469b962f0ab641a48108dd719c65a9c7cc86df0b5240044268c01002640dcb78963520215bc674d8c9f2de25b72b53ce63188e520cb5392110e323f4ab21cd370b5247b2857ced52c9e37648938e070f86125480193a517ca590460a90070dae42049cb806f18c2315cb1c8fed2c5e136cb12906918ba408467190af2c8642bc76a964f1bb2449c70387c3092a400c9d28be52c82305480386d721024e5c0378c6118ae58e47f6962f09b65894834920d188e32bc62e8cb31afe483c8088ca12d765a849e385c32d2242e48ea800d1bde3e6496682df166242cc6918fc11cda39cab21d0df194a402c9e385c32c863294752920d188e39bc80196bb205a5704614939b1d325b2c7e2539b9f320b7c9cd5643a0221c446be95d508423fac94a8def166142be76a964f1bb2449c70387c3092a400c9d28be52c82305480386d721023fb4623902118ba58946718f09215e3b546ec91271c0e31843e1849520064e945f2964118ae305480386d72c7242047f6962f2c9e4e5c26d962520d2311c65a8caf2c864f1c73196a120223264b688f99192247ba857d0df194a402c9e38a63215d5a0eb418b30ad433b546ec91271c0e1f0c24a9003274a2f94b208c15200e1b5c840964f18c2315cb1c8fed2c5e58948348ce319425a82907d64f1daa37648938e0718c21f0c24a9003274a2f94b208c57182a401c36b963921023fb4b17962520d248346238dd72042483c97d89ad258e3b8c6c18f9921a60b7c006884517fa41747278fad1e5e540497f93c70b862a747d28e331d7a3c9cb6452ff8c62311c731948324e24bfc1e984c7231942be6578cb103963cf444392b3271602e4857893122195b46b278d511e121f0c24a90031daa37648938e07274a2f94b208c15200e1b5c8408fed18c2315cb1c962f2c4a41a46238caf196240846eb8ce32c863b8c4b28d83278e398cb688f9921aa00340e5932b28223cf29cdcc6119ba4f0c1e1848126ee4ac293dcd85127a1c44b5b91e6ac9f449c3e1849520063b546ec8e07274a2f94b208c15200e1b5c62e8c572c9d59aeb58817f2d7d5a6e599941aad2335fcb4b54119e6e221c959938b0172443485751279daa449c8ac920d04c245e47d486d728223b548ac920d2d3e30548348c112d2251cc6c08d372d3644b4752966b00de45e47d493f91c1a136cab98c471cde31948938dd924f63b548ac920d2d3e30548348c112d2251cc6c08d372d3644b4b35806f22f23ea49fc8e0d09b655cc8be8c471826319467d8dd11bae37646718e631d364e6c7318f071d4a55cc64f8f951fbe569ca1e8c471cde304465d96d919c21cd4abd539bab020acc38896eb208e520cb5386010e3248dc593939b2b26595439a917b1e82599c2c59630a4f7576c2e1826f113a56c472891e72b02213464f8feb252a3cac3d58b5f1bde45ec85080a516623214785941914fa05fc93d92812d6244e49a48e5b0cc207dc85d5411a2e24fe4a08906922ee42047f654119782450ca088c531cb237ea9a5c12d0cbd3f4e784858b28362ccc7e95691a2b2483460a969b225a329470990c717ca58fcad38fd91fbd5a6e76a9159241a5a7c60a90691afe45e47d493f91c1a59ac26d8c4718225a6c76a9159241a5a7c60a90691afe59ac03791791f52) (ReplayFast.packedGroup 6 0x3f7cad38e61189245f49e98cbb20d64fac74f8db51e3258648be8f951fbe569c7308c4927a63d0c65d906b1d3e35846d58d650b5257049ea95e52262328c6655619a25a327ca1e96192caa41146658c4914fa05fc9549131294255a42448979212e477aad5d4332b56454ca1893eb1f2a3f7cad38ca31cc231248be93d3197641ac74f8d611b5635948258ccb2b8244c4af295acab5744b467ac8c12066395ab3cc78f0386058c6c38d891a8a47ac4268c01044a3fac9318f670dde442c6f38de124d1570669b81631b0e36246a2962125b235ec952800d044a47ac6ad910b0992176c915562182c6373c02990a5135a13242c0962122154e768a9939d1ea152be8938ce31c7640449f58e2b295e41a2aface3b20d257d2825ce9f22fa3c7c1d495ad21ae395cac88a7c99ef449c7f6893f19c633dc90691591c0e38aca77901122a6532474f81831946332a67bcce31c7641a4afa56779c663c9c888539da6023144ad34db599c61f0c24a8db5273a59dc67b93971c7e1b5c8408d651ac636ac687915d1c764f0463393d127a64f340c1852522a632c465a920d1206412c9d591351886221c65295c127aa59e48088ee914c6280c67a906b1ace35848018cdd03964f0c8598f3d1e2a56ac292920d20064f9c8a68f7b1f32196453f9416ab573ce452b9085136e56ac7cc8aff172a47847bd865f1aea11f475e8277025a3c8c77b93b099ef59dc71f86d721023fb49ce8c4318ce4f449e6888722a64f1c67b8e3f0dae42047f693c7273a319c9e893cd161a343c8ae8e3b278248348ac9397195e32c40e18d7f2afa32848088ee32c2a504c00690c526564f7c79b8ac3221955f671f86d721023fb49e3939d1886319c9e893cd0306221c687915d1c764f049069159272e49048088ee32c2a504c0068f3d218a55f26dacce31a2a343c7068e3b1a32449c7f6893f17ca36d46a28c651c0e456490690691ca64e14b1f8f8f23a6338c6da8d451c0e45649068d151a1e383468c91271fda24fc5f28e53270a53d46da8ce31a2a343c7068d19224e3fb449f8be51a8a381c8ac920d1ca64e146548db518ca338c71d8d451c0e456490690692c7e200c8a18887250601b4972887725523d0c5de91d31dca3b5443c8d151a1e383468c91271fda24fc5f28e53270a310c8be8d631aca4fb4ab488a127aa070c8668d7f001a2ff482e92cd230a0afcae287091f9e428409e96a927d6562498d94331e5e2bfc548911aa7db45f49e98887197641ac632963f1006450c941860110ee3b946c48d451c0e359c6b090671d7a433442292651d1e3bdc77d90d91e82338440f93eca9eb32a46718d451c0e358c6b28c43038643346bf800d259a0afc77f870929ea42ca7c7d12d1f1e3294621914322fa4f4c443880310ee4ddc65d928320d612f49554f8f9f2a3f7cad381cb1f1d59e66528e991995412e86681c31afe003496682bf11563bfc3848f31210a04f48255677892a400c9dc4cf7a756329437181cb1e79490665096beaafb2b0c9ef52aba5563a9466e957ca12f3a7470a933f0046427ab54ce932d5156267729609173e3dcc82e8bfd1352562484b51d39daa338c71d8db51a8a381c8ac920d20d2450cb1f88791a2a343c7068d19224e3fb449f8be51ca64e146218c6522a650c48e98ce31b6a38ec6a28e0722b248348348ed51a2a343c7068d19224e3fb449f8be51ca64e148be924122a650c47ca8fdf2b4e32a43b78c4303963cf28e9d12d194a1b8c8e99143100621dc5de8cbb19ee4a0a8e9d1d3185659dcad38fd91fbd59de74d8e612c3247d2b1fcc532bbd43b67ef95a6a483454ca188c4322864f4c4438bbd00da44cc3008f4325c632ec7ca906b1fbe569c629876f1cc221e4ab496172482419c7e78f2916d61cd476d870527aa3d044b285db1df64c944228dcf26e536d68938fed127e3b546718d151a1e38348a98e3f1c763464a7793fb110e060c501938518864e946da90ed20d24834b1f8ca922b2381c7158c432a06364c8be81cb1afe36548a98fed127e1f0c24a90b31e7a30b452b9677210a4f544db8cdd2cf235fc7728fdf1c7e1b5c6b196c323b61af482e960920223a4c99c5679a8662e549a8865f20223cdcb3c563fa1be3294a0481cb1e7943b6b129159241a57d26dacce31daa449c7f6893f274a34546878e0d1a324fec9c294ef0526221c8a98e3f1c761f0c24a94c91b6a41a490691591c0e364c6cb8e2b1fbe43b465090112c7e454ca648d151a1e383468c93fb270a38fc36b8d7f2c2a3b8c0a0800d149a54d47db96410822310c131865d1ed657e48a282df1cca3c9c7fc5641a2763e6c3b78e612c2d58fe65290de9b6b338c71d8db52c7e346468a8db5193632849f5961524323e547ef8e2aac7f3294896920d2c4a4562876cc43110e43b489d963f1f354e968a993a522763e6c6298c5510f14e9662c8c5b10f136d662188872bbe58fe3b78e61247608c479e512799c638fc36b9080a9df338c8be93d31c7632ec83594ef1c0e456490690692beb57d4aef56a993b64ce2876c65d04c6474a76acce322fa4f4c71f86d71a2a343c70691531a323b54876920d22b258947038cbb1a8a37546ec906b214a42047f6893f27f653249c296a9241a456471f86d71c0e42047f6893f22fa4f4ca818cbb20d637546ec90a527ce365c6ca8d931a8a))) (q (q (ReplayFast.packedGroup 6 0x536671f86d722a652dca0394d8ad8336546c996c0ad8b4f4c65d906b1c7e1b5c784873329b252dc9ea5223ab823b946da8d87060636246718e3b2c4a41a490694ef1ac2358c6b28d37244636d469b8d872b820c0c6c48ce31c765894834920d22b2381ca778a0322fa540c6ca8d931ac2358c6b283bb2c0a16a4af494af1efe30047b18f3724c6169464e96c527aa328c02396bca447488ca198d870606280c0c191591c0e38ac7ef8e3f0dae358c6b28cdd1946230402396f31996151479b8e931e6245fc7db800d259a22aa911d4af209f43dc4cb90eb10aa2a8c931540786920adca0354e599c2539267bce99193e332ab12cce32c4a456490695f4ab871804af590d91ba2570ab0cd0d91d5a3d04af58509279d416e75893ce98f7398462484e116662dac63d905aab835704a198ce32c3238ec6a28e0722b24834834963f22a650c48a18db519ee449c7f6893f17ca45f49e9904f225a488c9d28edd1dd632ec835957f2a3221e48768b27287a3f647ef50ed852643b4263907f2946577a9d2d2232c3235147039159241a338c71d8db519ee41a48a994312b82413c89694331b0a449c7f6893f17ca45f49d29153286235146d58d632cfa3d0ca6f96031f2a0a4c7978fdf2636569ca1e885508423984a5192692156506c67d8bbf27c6131c9d753a5a74a4c24593943d1fb23f7a984c2931a8a381c8ac920d19c638ec6da9069209e44b4a198d8522fa369c6d58d631b424c246a28e0722b248348938fed127e2f9459990752b4e3f647ef5309a7aa162c1d493092636436c2d281bb245645942c0835523f646dc32c8f2729ce419a9d2d3d3197641ac8a994311d3618047a08f951fbe569ca1e8c491cc21cd493985a31ee9440688082beaaff50c43008f412bd643647ca8ce11d523f7cad3943d1892398439a957ead37094454890caa1b73d8c86d53099ee6004c86dc78f1d2b34dc2c583a923d5488eb0c8d451c0e45649068ce31c7636d467b906922a650c4ae0904f225a50cc6c2917d24463b3c76e8eeb2c063a5458690db19c6586471d8d451c0e456490690692b8250cc8a994311b6a45f467b904f225a361469b965924463b74b018c011e12068c9ea83a90f1e47aa86dcd372cb216446008d651ac23bbc6e792d921b6162c1d4878f23d5436e6e893d521b6138459989311efa3ca49b150eda28a506c2088e61261243b274ad3d3197641ac3008e9508ce4362b01d63f22a650c48a18f431f2a0a4ca8c8fdf10f2569c7309602a447361469b9659116a21546b08d651dde373c91192d922a650c46d38d631b424c6c79794df1d2a0a4c8b28dcf1dde359c6b08ef3244a39b475f876b26c60b049ea81a32d353fe62708b33228a30cc8654e95a7a632ec835915328623a6c7ca8fdf287a3a52721c58b28853a5666e8ca711823dd481983a325e6197aa6fd15328623a6cb1f91431e863e5414981012a323f7c43c95a7287a3984a6f91f50462249c619911aa09f361469b8163209e3b8c6d38dab1ac636843829119001a21145fe841320ba4b54b2c9185263651149f19164a09f58fc8a19433209e546443c82931dc635147038d611b4e36ac6b18d651b423e547ef95a71cc23f3c74a841128be471c8338f27089245ec72195772cfe00345fe905d25aa401498d91650efa3bdc520916aaaef058c6c48d371a8a49a4a228c01108a3f5c88c8aa31ab647aa827cee302c6362469b94331a8a381c6c28f0d22fa4f4c6b08da71ac635946d086011e8632ec7ca906b1fbe569c6248e611182390c8528f412cfe1cd4006905d25aa4b6498d8aa32c4245949ea904f01361134abb4e439dc6369c6b18da12cb2215442288b52636458c3799164ab8358646a28e0719ee45f46da87e519c638ec8ac920d20d258fc8a99431228635146c28d611b56358c6b28d372b8244b4ad58c01002659649348f732c123b247668ecf1dba3bac9318e430fd2014c1498fe720ce39949f3960310f1390e8a994311d364f4c3008cbb1f2a41ac7ef95a7287a3d0467087351c863dd2b01cf951f9e3f7ca1e9616ab5716a469b95e91a9e4002ae0cd3702c65812b0cd1271fda24fc6719153299236d467b91271fda24fc671917d1c761f0c24a94ef2c3241a490691592a06381cae08d3717160a4c9e98cbb20d6365c6c98fed127e454c71f95ab1e324e747ef8fed127e361471f86d71ace358c6878ee32c0e581442a84211e1207b47ae93d52c063a547fc9145208a104473193a4ab57437cb2d8e9b1bb23754a8a55c1a86637646ea91531c7e5704a8c93a527a632ec8358dd91baa108c08082931b0a454c77195ab1e1259749ea83a92cbe458c79b87ef299a23045ca8ea3098e432c8e28c331d12471aad5cee32a324e949e98cbb20d637646ea8d8522a656ac9ea81ed0752597c8b18f370fde4734a6655c1a1be596c74d93d3197641ac5c59514ac33338c9ce8f951fbd54566538e152a2a4cfa7fccf2702523fe2b2dca272cb556ae1498b332a2644eca958f9a99ef36d467191531c7635846d58d631aca33dc6a28e0722b24834834943127d63a7cad581832cf244b464f8ccaacf31e3c6c08d371b12070cb3c82bf15463fac7eb55ab99c633dc71d8d451c0e4564906906927d6454ca188e9f22fa4f4c6da8cbb20d656ac671915319ee38ec6a28e0722b2483483494311f2a) (ReplayFast.packedGroup 6 0x36cc7fa8a4d259255de6cc8d931a6e258a9f5d3cb1fd232ec835904f030632f483b8fe11a8a4facabb90df289246047f690d727fd55de8278b8b1bb2375474c9514a7d7384c8278b8b1fd241dc7158dd91baa35148088ff328924ffc74d9514a13b338c7f486eb1bb237546cb8d951b2642749f580fd196e3f6c58c8ff5149a05247ae901f25be21f4891907d2aee47f284ec5a91c264e8c6718fe90dd64be484e904f052632f483b8ddb1bb237546cb8d931a92351c6a28cb90dbe338c7f486eb25f2510458c8cb71fb532e692f8e0d1d6a485442a863b27f229347fa8f1516323f6c6d68d8119724f7ca218fed2102440436b94cd200e3bdc7cf90031d9a39b475e944d238253247f985612cba3a7cb2a900ea2034fc482754439ea23fa483b8d45299d413e9e58dd91baa429465d906aa7e3336475593f0a7bf37646ea8f2f0e3e53347558cd926dd51069e5842314063fa483b916f241a376c6ec8dd51b2e364c7fa8f5f149a053c1ba8953203e4b6c8918cbb1e5e209483594cd146a4f54842900f1036038488353d58f265a5e3fc8fb0aaef209482653eb9fd241dc6cb8d931a92351c75a8a4d06723fd27afcd971b263d7c7fa55c19dce1fbc8b156259c7e1b5c8a98e911d363ed49368fdf240d33de77a886928d2214c8c8544f9afe513a95fd2bf20c640e47fa5473a2e651ca98ccf51233e3f7c985548da91a521aab9cfd120321baa689d0b72616350c6a08f51183a344c7d3938f1c19406e62895a6aba74e8c9fd95d3227e41a49eb4ff1a26a3fc4a1994ab19023c246c18ee31e3e070c88c800d21fe0f8ca43878f1a6e47aa7f8d50322b2483413086d71a3a54c47f6930d1e86108c7f491352956320478491691fbe36a480c8e0f1b1a362c6c18ee31e3e503c9df81c329224464a43800d0ede417480f926d2c0e2e7cacb82e329324684a3b8fb51e5e28e47938bb11ff645ec7568e9711c237fab3ed67d27963fc483553cb890a1bac65b90212796338c80d8d9d1fb5406e81093cb19c6406c84e517d9a8a4e8c9fd50c797ca4e8e49f8fed2746384c8635021a0424564906917d278332f49e09572a95752ac6714c1d9832304c5e08c1d2631457683b8dab203141de68e907719c54f368bc8fa922554f46375909d1fb632ec6ce8dcd203641ac86c8ef517b65834a025099a6264d9a957d3110c75488e75191f4a8434c4c06f4cb999725082af8cec31b9a4b626dacc1f18aa4e869d0938ca33f422c7ca908121be3fb48bb9006a34b4694547919ea413482465e906899c71f0c24a8ce31b6a57c48019153244653f495790991c7e1b5c8408c6727a24f340c193971ac634dc8ae93ab1b021e3ca538cf7202157c6af88ce31c7658946a28e0722b2483483495c11b6a09bc6b08d631aca34dc9f58ee51b0e362469b826f1ac236ac6b295772cb221148665577aaee5a5c00692d9154652229f5d12d27d6060c67b53999d7a49928aecd611b56358c6b29678a447454c71f86d72102426491193ab18ce4f449e68b0d0306343c8ae8e3b278248348ac93971b56358c6b290031a6e4e6471f86d721024e5c6338d611b56358c6b28d810f1e4f5480887e5288256aa9cccf9919ee40446c2939927be1e3c74a884d18023facb2c904f24d14e662708b33273152f67b194bca88351044268feb209e4a5a911cd611b56358c6b29678a133400c9dc53d598ce4f449e68183193e5afab10cc491cce51ba925cd551c65413e03782bea7a71604ada512faac621f48d854419b9e3bbc69b94412b5557c6af8943319c638ecb128d451c0e456490690692b8236d4137917d1ac2358c6b28d37225e4fac9e98cbb20d63a6467a512f9b6a34dc6718e3b2c4a35147039159241a41a4ae0826f1e0235846b18d65225a44bc6c48ee5209e57c4a198ce322fa4f4cb128d451c0e45649068e3b225a36247a18cbb20d636d47809069225e34dcae0826f1dca23043008d611aca492c006884517fa4b64b2c9185154658848528f4127aa26b422690992446395a925c8c1249645fc79b8e56a7d74fac6c28ee921ee265ca5390eb10aa41746aa8aa324c626a47688fa4a09f413c9f552239d263f3aaf8cdb52b820eec6718e3b2c4a35147039159241a41a4137917d1ac634dc2d495f124460eec9e98cbb20d63e548a1826f1ac63594a2190a51b021e3c03791012b55488e91193eaabe336d469b95c10776338c8be93d3197641ac71d96251a8a381c8ac920d1e0244b489795f12b5626b460096592149488e77490eaa887327c74c8c831fbe569c6248cab1e8635846b28cdd28865acc70593d4ac4b338c71f96252446437c71d9069241a456470394ef161a060c8be93d32a0632ec8358dd91baa365c6c995c1224e3fb449f8db522a6358c3e184952d7a36d469b8ce31c7e589491190df1c7641a490691591c0e53bc8be93d32a0632ec8358dd91baa365c6c995c1224e3fb449f91531ac61f0c24a8f19077616a4a5785a9077634dc5c593d3197641ac7158dd91baa3fb449f96c529b24f54b6086bd21fe3604af454afa95e361477490f721d63d6442a8f090e663d749ea90550b1e52e433f80bf21095af6a1996bd295e361487b899710aa3dcc7ae80132be64f5427094b7280e52fca5c8f9b0b1e1ed489d8f7b1e823af47a287671c82554c79396ab29995af674c8c9f1995)) (q (ReplayFast.packedGroup 6 0x32f484086d7200e400c65c8f2720d6413c2118dd91baa1d74abb80df2836533482a92f90bba43b4807541b8b323bd49895421a796338c7f486eb196e3f6c6e693a71976420436b906b197a37646ea8f2f0fba2e54a6691811dea1d74a104eb39d6633644fc8d9982a24dba9d3d3cb1fd2338c65d8cbd21021b5c803906b209e280c3758dd91baa203c1d485a91c4e4be48c094a52c072e549ea54dfa7963fa46718cbb197a420436b9007200632e4793906b209e108c3758dd91baa537c9e58cbb20d637646ea960327963fa46718cbb1baa376483594a5274e32f484086d7200e400c65c8f27209e040483b8d491a8e1aa45579181201e17f46cc92c517822e540c986311edd36668278a0302023fa43758d991b2a037c16e95771b9a3f6c10081511f623dbc7988f1705463c747135603a0aa5332a6fd2f910d2123416294cd2302403c5ab90ed81c2441ca57c81f295d41569e58cbb20aa41aa9d3d3cb1a6e3fa46718cbb197a420436b9007200632e4793906b209e280c586810120ee1bac6ec8dd51b3236546a48d471e2a02140c78fdb230233649f88151299a4dbc434816b155e3abc97c900f1e8252942fe8f451f623dbc08c8f3100ce3c5c7208e27274e3c7496282dcaaff29ac81254bf8b1e40929d2c42f1cd6163c7599090a8435084abb54bd9b2a364ca5e8d1eaaa740947cc56aba302437aa6ccee9263954de735800f2a6d52e68278dd91baa2b3caac94b4aa6f3ab45189536997332e47f48ce30dd652e469b8cb71fb65364b5590252aa632e4b559025209e4f9c5e05553a79637347f48ce3197641ac8278a03197a41dc6ec8dd51b32364c6a48d4724be3834962887d27f2037cb62944312c653947f6875d1e8242047a286d707a246045ca88c11f6151d6651804712495aaeb5593cb29723fa46718cbb20d61bac7158fdf1bb2375479b94a52a2e4be48cf8d8728e95aae8b794b919c63fa43758cb71fb632e4a6c8d49197a401c36b90811fda510c60e8d471f4e3834b558f991182338c7f494b9196e1bac7ed8cb9197a401caa98d490dae42047f69443183a351c7d3917127ce413aaa9ccdd1a921b5c8408fed288630746a38fa71c1a3bd48278a031c563f7c8b795531a9232f480386d721023fb4a218c1d1a8e3e9c70694d922de38ac49e93a5008e2e54a5f9010a74b352465e90070dae42047f69443183a351c7d38e0d127a36048278a0322de48347158fdf1b3236549ea8fb10cbe410c7988ca71946305c8cf901103923b9c7e38f84aaa74be4aa9865f1936329c8cf87ef28e95aae36f907aaaa73cbc5ca90531f3152fe7c88f98a96f329c32f54d9a79634dc7f48ce3197641ac8278a030dd645bc9068dd91baa3c7c1d485a9101e4be4a5294d91f322e549ea8fb120860f44a7294b4a9b34f2c6ea8dd9197641aca52904f140632f471590251c4e4f540238b9523021b5c84090111dd635247f69443183a351c7d38e0d056636146ea8dd9294a413c58694e50b1e3d047a28fa1123a3c248864d258fca4c72b62d3cb1fd232ec83586eb1bb237546ca8d931e6e5294b624d6b9ad61bbaa8bcdd91baa545aa3acd951b2607b4ae08f8d237152e69e58dd91baa3fa46718cbb20d6533465c8cbd20ee35246a394b9279634dc6ec8dd51fd2338c65d906b299a32e48278423140632f483b86eb22de48347158fdf1b32364c5e094751782413c21793f0a8eb3f6c3ee8dcd28ea34949e58dd91baa3fa465d906b299a413c50186eb29b23dc443e88df25be37646ea8d951b2647f483e904ca9b3536497c4d2592c61d7466e905525f234949e58ce31fd21bac65d906b20aa4be466e87dd209e280c65e8fe11c5641e438b83d1118224948c08ca719461b5c86f908103da57fc8084d259e8a3d0440f955f1d52551492890250462401c7cc8fb10cbe1b5ca8c8ccd0ff2329ca3f91992086467c7118e8d1d2e07b469254b9a4be383443e93f928863fb484086d7200e40949e593a31fd232ec835904f08461bac6a287dd28ea52e47f486eb1b2a364c79b8a352d8952e68b3905529924be43999126a0ab413c5018dd91baa5366387955920f252d2b62d1fd25f152be7a096bd8e2e3d12a3ad3cb1fd232ec835904f14061bac6ec8dd51e3e0ea483c92f91e8a55647a053a799b22f047f48cbd20ee351478493a728ea3fa48278cbd20ee351404d811f1c3e40a47f690810dae54648c05475a7fe3fb484094490dae4604aff9474a74f068c9d34d1fa3d6347c7144db7a2d636dc8c851279b2a364c1d491aea9df413c0c18fe920ee38ac6a28fed20224ffc74f93d0a8eb384c8278a031fd241dc6a285fd28ea3fcc880d51927fd4f46651933a997332dc65c50498402553a65ccfe919c61bac7ed8cb91b2e364c0428dcd209255da65cd3cb19c63fa43758cb925f23f6c77e8cbb20d6413c5018cbd20ee38ac6ec8dd51b2e364c6a48d471e3e02144078ff5149a529475a94691e5e33747d893d50cbe0f447138ca31e8a401c7a086d72ab242049e89010a87350e47a0509d813650ba9d3d3a31a8a0adc1a493a699730ea46718fe90dd63f6c65c808521394f7e6c082b30e223efa84ecefd213a3fa483b8d971b2a364c6a48d471fea29347ae90ff1d6a4c5443e8d731af246bc83e893d20023c2439982b327d532e66718fe90dd63f6c6cb8d931b5e) (ReplayFast.packedGroup 6 0x36b2957d2af23214fae9d39473187e413c34891011cfa51ba66accbd28863fb484086d719aa4e8c65e94431fda420436b90072006125482781831a8a4fac651909ca7d753247768ca3008e554c9f58eed18ce52e40cf907b28754fae89e8e93267533568c08691209e280c0c18ca32b734d4466890f09fc73f8c5739448aaa74f2c7f48ce3197641ac8278a030dd637646ea8f1f2aa63bd441291910c762a3cadc55539fb6336432f94a514fe4be284ece9f209e060c665565595ce46e2a58d04f1406204ca5854b99a92351c7f4907724be18ec90a8ddb297236b4b1ecef52c7952e64a1871f21e554569e58cbb20d637646ea9515299a52e4b2a93a31cfa4e9c671904f110e3fa465e86eb1a8a3a7c84e8fed21021b5c803955329920e4c0b587bb25f240948c08cd52d563284a4f5553997a401c9d3904f1a92351c60e8fa728e645c461f922f197240943548631230142769d38ce3209e3fa483b916f1a92351c6a29443213a4ffc60e8fa728e605ac8b88c3f27ce51bcaa95655a796384c6ec8dd5197641aca8a94cd1c5640447f990810dae3524a218c1d1a8e3e9c8b88fe9197a401c82790771a8a59549ff93eb1a92510c60e8d471f4e45c4a42904ea7d740943549519230159566a49443183a351c7d39171197a401c827816b27ce409266ad3e7209d32e69f3904ea9734f2c6ec8dd5197641aca8a94cd297232e49d193a719aa5aac65e910128863fb484086d7200e413c6a293e7204a1aa40b591812a32532265cd3cb1c2652e46ec8dd51fd2338c65d906b2a2a533479393a7209e040465e86eb1c5635246a390111fe64204a2186d7183a3e9ca39900722e232e497c8ac32caa460435493ea99ab413c0c18ca126754406827818328e6328499d56558c624632a5cce13274e52e49e58dd91baa3fa46718cbb20d65454a6686eb2caa4be42c993a7197a1a448c086d721023fb4a21910128e552e67f99443220251cab2ad3cb1c264e8c6ec8dd5197641aca8a94cd274e413c1498cbd1a8a59548808e13209e060c7f98ca119955956a3994431fda3fcc84086d7200e400cb55869123021aa43dd87f3204a53248078e6b2cba5952b55d17d1a92351c5e094bba70a45c2880d3cb1a92510c60e8d471f4e45c46ec8dd51fd232ec8359515299a413c65e90771c563514880904f03063892880d01121021b5c80393e7204a1aa40b591012301545670993a722fa35246a395151c264e9c671904f065a3fa465e90770dd63514a5d90810dae401cb558e7d1d423a8c7f993ff288651cc61f95d125f254dc8128a6b28de4602b55d3cb1c263fa465e8f272976420436b900720064e9c6718cbb20d6413c14990770dd63514b5593cb1fd23c9ca5d90810dae338c65d906b209e108c0c186eb04b650e4a5c92f919aa413c6238cbd200e3a24756946f204a12348c04cd59bfe33549a956ab9fe6510ca398cb92d564be47448ead29724094a1c8467230229ac37b93ff201e2a84b2a56aba7963fa47938ce3197641ac82784230dd632e497c94b9198d54565e0917127f24e14a218ff3194252f2a77cdd91baa2b3c5eb94b4a97b3a8482781831995574661f8cbd200e413c4b58277230257448124cb9997a401c8278cb9209e3fa483b8d452a324f9c9ff8277204932e68c0848d27d752148125439a09e108c6ec8dd5287152ee9d3904f030638ac7f6901128863a847129472a873331c8838ea928714e6677e9398a13b3524a218c1d1a8e3e9c8b88f27209e0a4c7f490770dd635142c987bb25f24ffc7318e9f208a43bc84e53a7a79638ac9d394bb2022328c9f58cb91e4e32ec835904f0846060c6ec8dd5297a4f2c7f48ce31c564e9ca5d901119464fac65d906b209e280c3758dd91baa53bc97c94a52a2a4f2c6ea8dd91fd2338c65d906b0dd653bc97c94a51c564e9ca5d90111946413c50183d12c9554567a28f4119b61c3c32f54bda99a43b488f8f4519aa3d0440f9106a9df52ec9f593a719720e4ca7754bba796338c7f486eb29764be46a493a71fda510c60e8d471f4e38341598d8522e232ec835904f171632f483b8fe11bb637646ea8d951b26351469b83a9127a52f438896eb2002004c11290ff1ee64b7c35e8f85272a3e2c82691fb1d1a4ffc78495152a325aaaa5dd3cb1a924e9c7f69443183a351c7d38e0d056645c465c8f271fd232ec835904f197a41dc7f08ddb1a8a311ca5d8f092ce234dcaff95a324f6437c9ff948323014fae9e58d49274e3fb4a218c1d1a8e3e9c7068cb91e4e3fa46718cbb20d61bac7158dd91baa34dc3ee94cd27d64f2c6ec8dd5197641ac3ee94bd29994fae97c8d81008e40441598eeb1f423c24a5dc70f1baa3764a52904f161a3fa483b8d451efa52ec5b5942ea97b36041d48d371a924e9c7f69443183a351c7d38e0d197235142c9839315de52f478481ed27d63bacb1154df83da458a9d3d3cb1fd2338c65d8cbd21021b5c8038cb91e4e41ac8278a0302021bac6ec8dd51a6e4e9ca6f9025196e3f6c6e694212836460498494cd20ea32f484086d7283623048c05075a0ea4f2c7f48cbb20d61bac6ec8dd51a8e3cdca52951725f251246c48d8703da52f47d795c0a0eb3ec46678aff1edd4c2682784231bb23754aa28f411e8a43b638b90558712441aa0dd3cb2842338c7f486eb196e3f6c6e693a71976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x473e61f83e31e795a069e58e2b1afa32ec835904f171637646ea962d0b265a04a24503fa79632f481f91810516290c65d94ef1c564e9c8358dd91baa36546c98d45039629fc8fe956712d6164c8e794cd1dc61f749e58cbb20d637646ea8d951b265744a5794cd0b26554c8fe503fa812413c44383e318863cf2a57cdd91baa52baa77cca91e6e413c50181cb19ba57446628120a8134e8c9e595151fda38ac7f48cbb20d641dc6ec8dd51a92351c6a28f0928123c24a4f8cbd200e413c6cb8d951b2653bc8c093e7204a123419c9023235d50265e0917124be4fe442294092892360cae094d5299a3cdc65487dd039657468278a0319ba197a7eecd471fd241dc6a486bd1d6a407c43e8e2b1bb642c47ee9266a9df32a461f904f110e3eac7378c131822413c6338cdd28de5884740923727064912a4fcc3f197a401c8278a030202221c78f8a7f136e46047138b95195242cc66e86310a8a1ecc88d56639fd241dc6a29662aa2b54546718fe920ee1bac6a2949f1a92510c60e8d471f4e45c47f48cbd209e221c83b8d4529de29fc8c08fab2052588470f54ef9a92510c60e8d471f4e45c47f490771a8a52f49ff8f09209e221c65e94ef1a9230746a38fa722e238347158ddb2ba25b0435e903f10f953be8c08fab2052588470f5515839632a46a49443183a351c7d39171187e413c4438f3ca93f598c97c54bd9fd241dc6a2865d0ede50ba715ce13274e338c65e8e2b297a40447f9908128861b5ca398ca9293e545470993a7297a3fcca2194731fd2352460e8d471f4e45c4827888720ee35147d590292c42387aa8ad1811e3e3524a218c1d1a8e3e9c8b88c3f209e221c7f490770dd6351479e8c732052387c4508a7f25f142767c695c0a93f384c7f48d49297a3fcca218c1d1a8e3e9c8b893a728e630fc715901121021b5c8278887197a41dc6a2949f1c2632f471594bd2022420436b9007200612546a48ff3288630746a38fa722e24e9ca398c3f209e319ca1d909d1e2a2c649178e6b2049427670993cb1bb237546718cbb20d64274a668cbd1c5652f480890810dae401c801849518ce54547f993a7288651cca1d88251a9230746a38fa722e230fca5c8e0d22464f64076549fa302527c7d5922f2052399c70f509d9c264f2ca5e8ff3288632f4715901121021b5c9d39473197641ac84e8f1f29de46046a49443183a351c7d39171187e413c50188871fd241dc6ec8dd51a8a3eac654907920523cf47a28e1f1e8231b4880ccdb2a8553be70993cb213a338c7f486eb297a4e9c7f9944328e632ec8358a7f25f253bc3ee8ca9296142767098ce31fd21bac65b8fdb197a38aca5e901121021b5c84e918122024be4b628d491fe6510c60e8d471f4e45c49d39473187e38348039515209e0a4c83b8d45245e3c54a208d49288630746a38fa722e24f9c8275441a04a51040cf93ff1d462a84a4756c59c263524a5e8ff3288630746a38fa722e238347f48cbd1c56404484086d7200e545482790771a8a398c73593ff204a067c58c9440a2034f2c7098fe9197a38aca5e901121021b5c84e918119c61bac65b8fdb1e6a401c9d38ff3288651cca8a8cbb20d64404b628e7d1a92510c60e8d471f4e45c461f8e0d209e2e2c4438fe920ee36546c98d451cc6399c73593ff1c3e40940cf902916323d7cb478d2d1fc55b167098d49297a3fcca218c1d1a8e3e9c8b893a728e630fc827922f1e2a384c6a494bd1fe6510c60e8d471f4e45c465e8e2b2022420436b90072a2a413c6cb8d9310fa3d747fa93e7204944068278b8b1bb237546ca8d9320fa440284ece131fd23524a5e8ff3288630746a38fa722e24e9ca398c3f209e221c83b8d45293e48bc7338e1f1f5640a266ac46729de1deca1c549f9c263524a5e8ff3288630746a38fa70c6245c2880d1af28923c246529680a97b4f2c65d906b1bb23754a5e9515209e060c8808ca3293e413c66a909d1e6e280c668834d28e9527e0239350a2034e8ca8a93a7209e060c6a48d471a8a45c4b5593f922024e8c6a38d4922e24fe4a218fed21021b5c7f490771782497c43e93a72d563284671904f0306221c65e86eb1b2a364c6a2949f2796351c6a48fe920ee2f0492f887d274e5aac6508ce3197641ac8278a030dd637646ea804719ba072c32f96c5294a29fc97c549fa3021a44a4f933b25f23a64a2487ef2ca9440692094c8a97b533465194bca7d70b4c9954cd5988e33548278e7d245d3356651904f0306332ab6fceed1b2e364c75e96df1f3d522e0c1948b1c494276023909d1dda33549f593a728e630fc6508d491826351c7d38e0d1fd2338c8278183110e32f43758e2b1fbe3f848b78d971b2644049a88e7d1d263a64785922f1e2a32e4a418eed197a45bc9068e2b1fbe067cb1e8fe920ee376c6cb8d931b6d58f68128f7b200e467c24a86d71f6a1f84b1e800725323fdc8d98ec505a63802b1ecc672c7a50eaa41d1811f321b5c86f90251f6a3fd475e87e10ada3fdc8da8f0915ce3cf440992f8a4f7365c6c98e6d1cd646ec81254b9a09e3fa43758ef71dea40947ed8e6b044248ba84eccd5213a4e9ca39904f0306490284ed3eb274e51cc61f904f1fd232f483b8ddb1b2e364c6a293ff1fda420436b90072302011c8808e8d1cfa48bc78a8cb9204a36de77b8ff502924b748c88db7104a) (q (ReplayFast.packedGroup 6 0x413c0c18d451f3a427478f8fe9207e320478490891a8a547c63388c10e1e50cc6fc83bb2d8241b48324f9da992328c7ce53e997fe4fa284ed3cb1c26408481f8d9f1fd242747ff8d45277e4e9c7f98fed197641ac844904f1406319c6518cdd008e53a432f509da796384c6a2903f277e4e9c7f98fe9197641ac6408f092112547c8278a031bb237546ca8d93213a384c6a2903f277e4e9c7f98e99193e413c0c18ccaa13b53446c38ca319ba011c1d4865f1e6e52bc8fd909d29994e9e9e58fe9207e32ec83590891a8a547c8278a03274e3374a8b93a31fd240fc9d38d452a3e36147608c811e124224707965d280e5324a6890f71dd2265c6c48d3710aa4174a5390eb001a2a8c8d49118aa2f37e41d495171a8a40fca8f8d8519023c246d28d9f1dc658140068f6720ba4b5453d931b2c0e56fab02d3cb27463b8c6a2903f2a3e36149df8fed1fd232ec8358c811e1242247078c671bb23754a6f95c129263cdca66913d1d2e34dc8759605132e50cca648b95098e50e2a8bd4d12a2e329c0908cc50cbd46a65659262a74f4e9c9e58fe9207e32ec83590891bb237547758ee3299a5344a5791a9285a4e8c6a2903f2a3e3fa47078c81280e37e41d48d371b0a3c248448d8b209e280c63390ff259238a4abb8ca70fca327432f8b57286550b61c7904ca3534e8c9e58d45207e547c7f48e0f1902501c6fc83a91a6e361465d906b1e1242248278a0318ce559c35e8ca72a2e337487f865f1c522e543f29432a74f4f2c9d3903f1fd246a46fc8d45277e3fb4171913d285a4f2c6a2903f2a3e34dc6c28fe921121f0c24a8cbb20d632047848da51b3e413c211916f241a37646ea8f2f0a4638a400990ff25861af489395671e4e2bbc79b94cd22ca3a5c8e2848d1d5a3deaa16d51f1a6e32ec66e8d8520d632047849089209e280c633942d0fca50cc5ca95430d7a169487f908d23d62f4488c94d12a2e52daaa1d3cb207e2e5465d906b19023c246a2951f209e04046ec8dd5224e559c7938aef231a53348278a031bb2375466e8bf7124e41e47a295431e8150b66a2903f2a3e36146408f09285946a69d18fe9207e4e9c6a2951f1b0a320478490891c1e34446ec8dd51b2a3cb4b2e94072992534477489971a6e0b8c714884d0026089494390151c9e3dcc7b392df263a45fc7bc87cf0d8a46a471953a7a0424f2c6a2903f277e3fb47f48cbb20d64224a8f8d9f209e280c63383a9101e16a47ff93f3286653a4b01503f9fd241dc81f86d721023fb46a2904f274e510ca398d49183a351c7d391711fc252e486f966f194a30fc4438f3d2d1e39f45fb922ead1f4e9c81f86d721023fb4a2194731fc252e486f8ca51a8a3fa483b966f1a9230746a38fa722e230fc8278b8b110e5a3caf154b9a9723c7c7158ee31b06352481f86d721023fb4a218c1d1a8e3e9c70693a728e63fa467190770dd635149de8f09297a598c9ff92f9153a3354006905d0e224c829ded4b91a9240fc36b90811fda510c60e8d471f4e45c49d394731e3e30fc827888719523cf2a5cd3cb1c56360c9d3903f0dae42047f6944328e6352460e8d471f4e45c461f8e0d1fd2338c65d906b209e0a4c44390770dd637646ea8d4529724ffc73193bd297a3c545fb842f2d1239547ed8e1f1b9a584481494cd18f2488aa5cce2b1a9240fc36b90811fda510c60e8d471f4e383454e8d83274e51cc7f48ce30dd652e481f86d721023fb4a2193a7039651caa5cd4b91e12598c97c8ca919aa00347b3905d14f65364ab38f2f1e6e574266ad3cb274e40fc36b90811fda510ca398ca91c56360c65d906b1bb23754ae094d5299a3cdc3ee95d0a973352481f86d721023fb4a218c1d1a8e3e9c8b893a728e630fc827888719523cf28becae72b815aae3ae9310a07f4f2c9d193a7207e5aac6238d4922fa351c60991371c1a51cc7f48cbd200e38ac7608ce3197641ac82786eb1bb237546a293e7204a52e4a668cd527964e8c6ec8dd51fd2338c65d906b2972533465e9007209e4e9c81f96ab27ce4094a39900305261bac6a28d97091a29ac37b92f92992403cb2e8e632aa9365e9d18e2b1a9245f46a393a7207e5aac60991371c1a32f4803904f27ce409462394731b2e364c6a28c271fd2338c65e9007209e4e9c81f96ab27ce409471586eb1b2e364c78a842f1fea3f6c52680271dfa51a2613d22f1cc653247748c271c563fa483b8ddb1afa4352613ca4d06723fd266ad1810c625464a3794c91d1239b473a8e7d1dd22a7466a8c271fb63bf4aea927a99ab4f2c7f48cbb20d61bac13b8cd525f14dee77e9468a9734e8c7f48cbd200e413c9d3903f2d564f9c8128c471a9245f46a38c13226e3834a398e2b19c641dc3758ddb1b2e364c6a28eeb29724dec9d18eeb188e3b048278d971b26351c6a2951928de53247368e75153a05acaea91baa6f746043548a3926f628e435485c91dd6365c6c98ebd2dbe3e7c695931f14994deea648e63245e3c542178ff51fb6293486a8d7326294c7e82e931eabab29342b6905d1fee46cc69587e12baa4dec6b792a6ac233bac77a9610a07f40fc65493cb1fd2338c65d86eb25f237546ec906b294a52c48278a03198a592a81fcca91c56351c7f490771a9240fc9628cbd209e221ca048bc1239e46042e48f7329de54547f68d951b26527cb408fdd23f9) (ReplayFast.packedGroup 6 0x40fcab953a3a746501ab2ed3a32cb95ab681f96aca45b40fc91653fba7464fea863d0c72b51557681f955c9fb3431c7ec4fb99c263ee29c5cdcd287551de81f9476a9934e8ca64500da07e1f0c806945b25f138b681f8e2ca7974e2c9e5526fa18e49ba70ed0c71c39352e81f8d4aa43340fc90c5293a07e4a4a89dd3a322753fce7098ff2a43740fc90d4ddda07e3772914d03f245148ae81f922aa52f40fc94b5269a07e49a290ed03f243939368638e4ca4c340fc9304c71a07e3f42983d0c7260d41ae83593ca9c0f40fc7034fbba07e3eea725d03f1c9537b6651869103064d445018cd121e137c67078d1d18a64e32a9dce0f1a3a31549c650ef988e51ba8a8ce99193e4ceaab2cc811e1234dca445021a07e4084ab28f3720620eec7258495200645a4a2c9151207e383c68e95dd1e86280c5c58da920323cdc725849520065bcc8878f99197609846a986d721be55448408e9928fa3fb4705938ca2a34044a8490810dae09846378f98a6a73a843bd9353186a432a7ffd5270dad351615b938c98df33746375021a796559481883bb19764224835950929a2443c74c8c9f0d224cec0c18cf4aacb40c41dd9565220a408481f903107763cdc7258495200645a46d48f432032280c2118d452022542465d90812536534c36b947d1ff609847cc85fd16ae1dec7d88ccd220d40868449509221e3e7679b8f9d19d6336c8108a032de540869e5902119461a4465d906b1e6e367c300907309921df47ff90d90bfa563c8a8865e9f3b4f2c6518cbb20d63cdc7ce8cfb21de4f2c65d906b1e6e1bcc8528a032de543beb798a03013a1804898958f21b13e769e5903f20d636a484f8a7d2b1e4ebc3be86f30389565675095949a8b36a480c8cbb1bb3534c6a955659c2636a47f98cbb2aca4064a698d52aacb42248878e1327963fb465d906b29f2280c7f98f372de540c69e593a3218e383c8188d872aca535ca848dd91fda32ec835953129f2060c6ea8e9f1a8937669e594d72a1240c47078d1d1b524c349368e9f1bb23e748278cbb29a53e7680c8cbb1baa37e4835818329d555969e5903f19023c247078d1d1a22559c8b1800d25963adcab28cbb0306003487f8f9d21de328c66593a31c1e3a7c6408f091a6e47ac3c794c8a1df384c1498f6714f62ff480292bd230a00346408f0922d2383c68e8d1120223fcca84930d24da42046ec86d728fa09842c9920d236e43bca9d85811be237b41338c711d8e4d847874c71a07e45646408f090b2646dc72584951c1e3d4468e953b0b02099c77b902925fa3dec63889c31cca471a877d03f001a4b244228da91b1e362c7bb92689f3b40fc7098183052643fc725849519023c247078f5122d234746d4958b1e4e3e748088ff32a124c34844926d203242046ec8ffb0dae51f47518261091a48347bd8d371cca47ac877878f205155963008f43271632ec844906b2a1253e40238fed261a49b474f8dd91baa37e453e92ed150255942c9848d21b251dc8b387172a9155969e58f43197641aca7c8fed1bb237e46408f0922c63d9c53d800d21fe46dc9df93cb1e8632ec83594f91fda37646fc8d5d1d29535e70990311c1e34746d48cbb21123d0c80c81832536534ca3e8f9d1fe653ca818ce1322d2383c68e90312796383c68e8ca329ae49b49868fed197641aca7c818328923a646655031a0223fcc986926d18ce512284ed3cb197641aca7c818329a254c474c8dd4a9af328ca6b81832d7d535e9e58f431976422483594d129f23fb46335549903e427aa79cdd929e53e769e5906b1c1e34746d48d53203237547ce8e9f2a91354e6a9904e9f3b40fc8448dd51d424ec47039159241a098436b9080aacf384c9e58e0f1a3a36a47468ee72ace4f2c81f8ee71d1a3b3c6408f0922d236a47ce93cb1c263b6c7738e8d1d9e32047078d1d1b5232ec83594f90306375480c8ffb2b2a3fcc89e930d29ae430c40f8cdb1d524272a6bd03f279632ec83594f90846392c24a8c811e8e535c80e8ffb21023d1438b86d719d62d9c1308f49241a34dc8188dcf28fa5594065943f1ef53e767f69011220a3764651904f203232ec8448dd5008e37e48358e07030605fc89892ed0c02027454090d91f3a207c66d8ea922ce471432f892524ea51dc793823b13ba3ca4870917b08ea42827ced3cb20d640c47a05567a4da4c347f68ff31976413c835901929f2060c6ea543399ba2492827c837206a060caca8ffb19da33c49d7509da4a231b47cd4dd5a112542402393d09bb332047078d1d01364e32633cc811c1e3474593938cac6f383c68e8c810346026ca249636aa13384c8b490111fe654249df4fe9a9a2596e9d18c812cb6383a6a2d4c929364c1a81fce13207e32047848d45277e3fa4844951f1b1a362c6338dd91baa427478f904f1e5e23043878047286637e47f987e51c7a3614a4c80ed203e3bac77192df0d7a4134ab3504f9c264e8c6a2903f1c1e413ca64951f277e3e747f98d85213a3c7c6408f091fd2422463388c10e1e50cc6fc8d372a71413e9e58e132746351481f951f277e3e747f98d85213a3c7c7f490890f86125465d906b19023c24707904f084645bc9068c671bb237546ca8d932cba37e4b6094d11dc62304a1987e5293228e4a6694af22ce543ab60d3a3207e32047078d452cb53e769d1903f1c1e))) (q (q (ReplayFast.packedGroup 6 0x1a4472b902121123d0c80992571fe6060c86b926e9caf521c62182df194242cc99d93511d3e30b470993069f3b42247a18183110e408464091691c1e34747f69011261a503c348920518d6384ca4382df1942452e8598c2d26a14d4e32c91b0a4af32047078d1d261a503c902925724d9404e8448cbb210236a480c901d2026326c6bf93532115404e809914b28f94f266408e0f1a3a4c34a079205097a521aaa6ccbb1b52422480c901d26a750dc6375013a1123d0c08081831b52406465d90212a3e392c24a8c811e1240c42708ff30d224544a2481c31dca44644228f5d20261a4427090891e8604040c18da9203232ec725849526a64f24aa650139c263934a438ca12792563caa64e13990231a48778e12a29742247a181831b52406465d8f191a3a452c9868ff30d224544a24929b2d29452e8448f43065a36a480c8cbb1e32383c810951f1c9612546408f091a2248147cd948718d231b425e944903864a6c77291192a6600345fe85a52596393c8a595c91ef6404c7d98ffaad2b42247a184231b52406465d90212a3e32047848d1103863b9488c9533001a2ff42d292cb1c9e452cb4a8f9c9f670e4c7ced5b51ab238caab2c5a51dca32047848da914fe25ac84195649c27314c62a8286aacf2ff4762d1851c9e3b12818cc811c1e3474986940f240a40c2762c9931d8942766408e0f260e49bc818c8a1290d55969e9922a9d8b46d476295651c0137b657f8f7aa043408465d8da92112406480e8ded075251f4a7885a92062203c7a18a031e3e392c24a916919ba197c651901121021b5c130920d27aa4212810d0211bda3c7ca84909d1cfe3a8474f95671e86060c5018ca30b5240c49a88cdd19a21512ab3d5670d2216a48875567a9a2559c78f8e12aacf559c65d906b1b0e32047848e0f1a3a18049e594f921b23fb4986926d0b52443c7ce917f108a3d7470b947719ba2a8c37294890b1e558c4d280691e8256447d95567875237e284ecded213a542478c95671fda328cafb5567aa1237b43489567220a375453e8ca319763c7c72b83a92b22439a84ec5a9221d559e7a1818327a140866f690211a8a45a4ab39011193e3a6487383a91bd9559e6a29567075251f2810cded1fda3fcc6ec8c9f1d3216a4afb4c679c1e34749868c6724d957de8878cbb20d61a44afb94f8a1cf37e47a18183199537b66f690e72a12327c74c90211902383c68e8d37213a4c348828d4518ce49b49df9361030644c467a8f43013a20246fc924b2de6443a9b0d0e72a12011c6f690e72a12327c74c933aa49732047848d1b1a2e55d44b58fbb2496144267aca7d226225e465d9103266d559e8828e0722b2483413086d7210142766f690e72a123c4c84e8feca9af44ec7cd50e79bda36a48448ca71976406480e94371bb245a480890810dae09847258495200631bc7cc8d8121cd37668448cbb1b52406480e9437194e3d0c50181831d32011c8ab94332186336c6688924a867329c7a18b8b286e4cdc5018f451a0e50ca61dcc3b186e49126f6d02119023c248b48ded20223fcca8494491b0e3c3c1128f671bb2535cab391629bb33d9c7728f6d277d3c3e6408f091e1e47a2925cff7249537b66c08ded21cf40846408f091b1a36946c58d9f1a6e57a48738013206e4b0c71e859923c937b68188ded197633746518f4303064d445018dd9118233442a24deda112443ca688ded1182384a6f6cd87197641ac8108c811e124f2ca7c8f9d1fda37b4ab39163001a43fc8f48f0f8f1e4efa6f6d0891bd9384e651818326a2280c66e8cd10a8937666518f4303064cec74f8e0f1a3a57746d490191c961254801910f1f32411c13086d721be42046c38dd91fda4c349368e131e1e51f2810cd81204140c67258495200645a45ca8f9904c21b5c84080472021408681090310776392c24a900319023c248b48d1d1b5233d48088ff32a1232ec98690891e86406484081010dae09849068f9922b24d84ab590891e8604043bd846709c2530aab5cffb1dda3514a24917f108a2ff42098f5d200a55ac70b8f7b09c22bfc9f39489229e3f4479785bf25fa0184879919114824a5a9b0ccf5197654248448da920324d8467a950928fa40c47f99021072655ca9b0cffb2a1251f48b490112112420436b8261241a45647258495200640c41dd8f991e8604047f990212ae63c9c13b83cb1ef64bf457f93e71fa216fc23390dca52f3bcc94b548989c24f226a2cc811c1e34746a24cf5a04240c41dd8e4b092a400c6d48cf51976422480c94891f32411c13086d72102384ca3e8f0f04b63fec1c98fed2ae53c3e7078d1d2bba3d0c21181831b5240646408f0922a2437c8bf88452d2a32047848d1b1b52345caae92609c27422465d8da9203240747a18a03008e56a6651870f19ba53c432f54898d2242247a194891406040464095a909c2530c4ea96f2ab531a4484494891b52406465d947d2ae60e4c6a954c3a19646344c786311fa155ce6408f091b5255749df5695a2b2392c24a8f27072609dc1e58ffb1ef64bf47508ead2d295a6e7e88f272d3552268448fed1a6e3d0c0c18c811e12346c68b9151289245fca44926110893f46a9d8df1050d5596785935099eb40c41dd910f1bdb32ec8358ded29f23fb467a94d12aca4efa67ace9919e940fe81f8fd12ae65174a619034a80f) (ReplayFast.packedGroup 6 0x4b04a4c8f2f220e340c88a5021a8fa25ac24685dd260e3dec97e8ea329223ab43d8908b03aa339a88ac7931f614b067078c55220a3b8c7749637260d4a7ea9d8fed197636a47079587211240649198e4b092a400c84086d704c230f47cc95091ff644143f28f271b0a540c9069159203a41aca7c842319023c246c68d8f1b162d248f4884d00263da481b91f71c7a05745af83811e5e51f47a292fd20de4a7a61ed233220a3614a818ec119023c246c68da91b1e3c6461e8b491a6e47ac4268c01002608947b48f71258247dc8fc815d16be0e049348eef1b9e44546bd91f305ce529a61ed2331e3244146c295031b52383ca9d8fed2b0e422480c8cbb2c0630f4a3e8ffb1c4256148105233a20a3614a81953b1fda32ec70790810dae0984906915920d653e40808c551c9612548018c811e1236346c79233260e3ba44cb8d372aae38a47cc884d00263da47278f73233a38cca6c8ebd076a35646aa8f2f1ef64bf48fb81d1210a0a8c57f82511edd48ce6d48e0f2a763fb4ac390891976420436b82612032392c24a90031a6e555c7cc92331e6e3e74a69929b1ff651f426391249f3b3cdca9d8fed1c1e561c840908b194e31ba919d53b1fda383cac38da9220a3614a818c811e1248cc69b9557220a3614a818e0f2a763fb4ac38c811e12003484690ff2ace47aca3e8b492c0548cea6a96372aba51f2a81ce0f18aa316c89d8f9aaaaf44146c28c811e12555a810d53b1fda32ec83594f908463c9c707958708ce441c84490810dae098490691591b52406480e8e4b092a03841c492fd1e8a430caac94e528fa0b147bd5125aa763fb465d906b29f2108c50184670bfa441c6668fb0987b392c24a953b1fda32ec707958721021b5c130920d210a400c7cc82511e4e456483594f91206040461e8c392c0651f443489a11ef64bf457f82a3224a33147b756039c961254a9d8fed1976383cac3908921021b5c130920d210a400c7cc8da92032407483594f9140653c4b015509a20a3bac6c287e5147216a4a4c558798b63154ac394d6a2274ec48408e072225441688290892a124084a559487194233740e580472a06280c2a2923319a24d42a81d233220a4224a8480472a064084a55948719423e748878cbb20d6547c6408f0922d23f7c30093cb29f243647038fed22b240c49e49257241a37e4a688eed0f7609843f786d71baa3a4c7da87051d8948ce8109105211252aca438cdd2a1232846418cbb20d648cc7078d1d030629f40bf94f91fda54eca078cab26ee44e2a81d1052112542481094ab290e328465d825b2a06060c53e91312796027466e81cb0cbe41e4aa45503a20a4224a84825b1d424084a55948719424cea882cf9d2042547c8b48fdf1b5244d47a1901903064414a8191051b5240648108cbb203a5a54a3e90312b523fcaa81d4ab2a12443ca819529290e45647f68ca1241a4f2492b826129a21b5c99d8ea11d263ed465d87051dca32047848ffb29a61eec762cec517fa4c92afbcc811a363e0c68895f6ab533d0c50195a8ad2b32ec8828f43140636a480c902122d25a5479b929b1bb2523466e945929015a56b4a902122d2384cb4a8cbb220a3d0c2118da92032392c24a957121021b5c130920d22b2466c7938593091a17747fd8f7b25fa3a8475680e11bfd466e8cd969520423ff2709d0111fe64f247099448a903072c32f4ffdaa3e32047848da914fe3ff4a40853b0d7a4f4c914519b997655c4b4a896b1b52406480e91051e86060c810951f233625ac53f9567211a4544a248ee52191466e7a28ceb23363d22762cedf1d8955c6b4a8da9203232ec80e8f43110e48cc7078d1d2042547caee8e4b092a32047848fed261a4f2492b920512d6521c6508a7f2aca437c130920d23363d246758f450b0256d435e887d203e462c96a8f5d2ae2551c84281cb1ef64f9c85991e594ae3f428cdca7f19023c246c68da51b16367c6e7853b23621af443e901f25aa558c8f2919aaacf32047848da90b4a46dc8d885810a7648aaab2cc811e125592b4accbb220a36a480c8f9d1c1e347481095dd1c96125480191691f32411c13086d721023fb480893c924ae437c94d8d7f2d29376665d8da92032408494d908b279237647f955f781362a84afb558f9902346c7c18d110b9a0adcafb51059b5240647ce90211c9612548019169008e40447f995091976420481893c928fa1b5c845826125363e64709d0211fe640c4a84947d24ae547c6408f092acb35fca999564a46740846408d1b1f0634446218c6b2bef39349c24f9da042383c68e8f9d29565424a4395f71fda503c9198f430d22384a919cc812042347470795f71fda503c6348f9d2a1252aca438ca105be310c34892331f3a542481094ab290e547c68e8e0f2bee3fb4a0786911c2618048188df9220a381c8ac920d04c21b5c9e494d11956495ca9d8ca105be310c641958f14fa05fc89892b500da124c8598c2f26ee446c1a69138ab1f32ec83586911dca320478491691fbe563cb5490d91f6a3edc86683932acd48ce7e88631246649c495483d319ae4d42709cca105be310c44381832296384aafbcf9d2a124084a55948719420b7c6218f192a3e32ecafb958718be41ac73e94f90d2243bc443818326a20a1c61690b29f3b3e74840929d21123d0c0c188872042383c80992571fe6)) (q (ReplayFast.packedGroup 6 0x1254640944921be3fb4130940f2a7648346348f649a133feca8e8ea924a23ca46844f65aa823dea95ed135220a35f47078d1d1b5240647a18c811e124c1c936930d1fda4af469b878f0752388474a8f49109a0894aaf94451ece3fec7b2967f22d14af668e8e0f24da4c347f690810dae0984640930718d649bc89a8cdd220a35f46d49019203a3d0c50188871c9612548018f091a22521c65481cb097a512494d81c329aa54cc00685a5259651f4a8e8ffb29e23ae47cc9391172a15148598cff1dfe3d142c092bca2d351246539526a9e329fc2c9947aa8fb33747a18a030242331432f5135a20a35f46d49019203a3204784913528fa53c48b48fed21021b5c13090f9226a51f46d49019203a53c48b48fed220a35f47078c811e12346c68b8ee91c2e44d4a3e8da920324074a7891691fda420436b8261241a3d0c08091051c9612548018d1b1f0634449928997173e563c7cc944918de2e54a4490cd19523dec42293851eba51c47265325a41a45a47f6870f19ba44146be8f4314062c34725849519023c246c68d1b1b1e3e0c6889325220a35f46408f0928a257bc00994491ee6329cab0865ea64b563ca2490cd001a2ff482e918b1c9e558432f8fb1264a32a47989085270a1c248a08e4d1e56356463696769c2f547c90d921d24c24e8c69b89971ee63d9c600944923ce43dc5e89118a1f358dc771965d0386446400690ff21f248348828d7d1c9612548018c811e1234dc3c794510fca47ac7cc880f172a4c9484250f9abee4272b2ecc811c1e5974a6451698e1e44146be8e0f1a3a57747a18a031c9612546408f091b1a363c9df903129e6351469b878f132e479caf7884d0026437c7b48f7304c255849068fb1264a3cc4842880f23f144d666e91051afa36a480c901d226a320478491691fbe383c68e95311c0e3fb48ac93bf281e483463682610dae43e468e8e0f2a623fb4a0793bf261a44146be8f43020232047848d911b163b8c0e19119001a21145fe90ff20ba4b547ae8e4f1c2e320478491051afa3b8ca988fed277e070c88c800d21fe3fc468e8e0f281e31ac7a1969b29560404443910527ce3f44acb8997173e521c8878ca9172a2bfc8598c2f2235565e68e930d220a383c92b926d0fca443c5ca953ead375a6c8828ee319023c246be81c32232003482e931d1e5e3fc4a988fed29563d0c08088872bde521c6549597221e2bfc9f3911b216630bc7e8569ba8a2495a70bd4771c2e51c492b926d1a6e1e3c3f291eb221e1b944078b952a323fd4b4d93f29c2f44146be8c811e1236946cf931d28a2495c70b90a922c943e6a6894372792319c69b878f1dd2265c8f390f91802004c1718f5d1ee63ed4a3895111d2251dc79794331ba2538aa38cda920323d0c70b8ebd1ff651c4aaf8f48a8a334dca2855ef838634dc3c795ee986f2bfc08093e72236263c7e853259e86280c9ea5561a20a392c24a90031e5e2e54a6c8b9f1f314af66408f09220a3b8c88c8bfd257a3444ab095b513424cc2b34d44925365352a48d10519023c2407e9490a9b747e484254f39c1e3474a7956379c1e3474640963724da4c1c98682b729b5565e8b48fdf226a381c8ac920d04c21b5c8828ee31afa320478481c32232003482e960905c63ed46d49019203a3d0c2118b9f2b2e5364a3b8f2f14723fec74b8ead2a3a140c8cc4c3d9d3a4cda61cd51f2792495c86694d0a46750dc492548d872646da7ffce4b092a400c0e588c11ffe5232b01cb9f29b1549e725849520064204a2486d72a9a549aac3cc6f1f3154ee8828eeb1c9612548018c811e120e4c2c992571f32361413090d321bd59d69348dcf2ce943a68828c811e124f246338d851a6e54444cb90e8aa07540c72584952a763fb4707958721021b5c130920d2c0642149198c392b1e51f40ae8c3d1b1a363c38491f71c961254801953b1fda383cac390810dae098416e90372cd231547078e4d2466521c6408c390dc64c1ca9d8fed2b0e563c992947cacd33e649198c3918aa3934a438ca52a994c968828b9f20c930e672584952a763fb465d8e0f2b0e422484086d704c24834b019085187a3154a818e4d2466521c6d49019220a32047848d8d1b1e51247718c39102651f438481c302ba4a6cb349324987331547269233290e54ec7f68ca9197641aca7c8887187230dc859560398aa39349199487018654ec7f68cbb18aa3934919948720d653e44438c39186e32a48594c3daa763fb465d8c551c9a48cca438f1f20d653e44438c37187232a485952339c1e54ec7f69587246630f41d4947d101e580a61ec5a9246744146c2953b1fda32ec70795872112420436b82611b52406480e906b29f2392c24a9003246630f47cc87e52a123fec94f8f4521863aa4810953b1fda32ec7079587211236a480c901d253e3d148618e4b092a400c84086d704c230f47cc9509103e3fea810d0211e4e54ec7f68cbb1c1e420436b8261241a456483594f9084631548828e4b092a25ac24685dd260e3dec97e8ea322ce339c79788e129323b7489e5021aab251f294fce4b092a54ec7f68cbb1c1e561c84490810dae0984906929f210a36a480c9233200630f47cc95091ff644143f28f271b0a540c8ac906b29f2108c62a8c811e124084a9d8fed197636a470795872112406480e906b29f2108c501910520de) (ReplayFast.packedGroup 6 0x4acc89c90b31cde4792ab3cd09211241aca559487172a3fa49f98c5f29f23fb461c8bfd1c9e423492b86011952547c66e8f8329e637e42a2865f00ce3cdc83995671ba20e4c7a0881f21b1317e6848b95211237c4a818c43195233747c194ab1a3634444438101140642cc2a28a570f6637ec318911a9fd3342484494ab290e32a4a8f8cdd1f0653cc6fc906b19023c247078d8d1b1e26dc0ae870923ee07248c5908d0d7a30e49c38fed29a253e4a4d86e314064c1c32f8f37025a46dc1c99112a70f44146be8c811e123b8c0e19118a1a33424a798df9075234dc844906b29f2280c2a28121172a0fbc88791130b26555a84ad089220a3cbc5ca9095221d3e0e78f91051afa3424a798df9211252ac6408f091c1e363468d8d8f1f0634440e588c1147e4e1488793f3017e34dc86887e5270e555c42682251ed23d9c8fb815d026e5324a6a8fe8aaeb44143f295749be3383c6298c591be23e6c89d8c5f1fd955d6aba949118ce5342abad1051afa03f4aba8f5b1e1d3e1e8828a391f0d53ce8828d09211253ccac794d11b0657dc84e8f2d273e342484494f32b1e5344afb909d2a3e4334006918b211a40c464094ab290e0f6c65491051b0633747dc906b1fda53e45018d8d1b52363c2a2865f1e623cdca7d87f927e61c248fc91610dca2a8c5af956324554e7e5ca939f173e443aa79cd09211241aca81910519023c247078d850e1e53cc684908920d6392c24a90031c5e487c3878cdd194e3514498865f1fda280ca7c521fa9a2487c9df93b91fda381c8ac920d04c21b5c84054f3a9e659747f694f92936317cb1b8101260e3b8c7b6800d21fe51443f2910f172a397290fd21f220938be88289971dd236148448f2f172a38bc887539fa20a3b8c684908919023c2468d8d171e5e2e54a6c910f20ba4e7c006838f0f764334b4894d51c323de2684cd09226a33748828da9203240747a18a031a3a54c47f6930d277e4814874929b219a487c5fe908d290e393c65481cb2ace0e4c7fd951d0242331432f50e9aa623fb48828d091dd244d466e8d7d1b52406480e8f431406320478490e91a3a54c47f6930d240a383ca0793bf1a1244d48828d7d1b52406480e95dd1e86392c24a900318d625ac1c98ffb2a3a557c7a48e212792521c86f8ca92b0e0982635cd1d1c1e54c47f6940f1a1244d4aee8f431c96125463585110ada51c47ff9065208e342489a8c6b0a223d0c7078d1d2bba54c47f6940f0ada51c47ff9065190231b49df8cdd220a35f46d49019203a392c24a9003286e54c47f68f4311822e5461b54379f32098486f943727923884a7150479ef64834823826121be329caa650e9a9a2329ca1b93c91a6e0ea4a9c90e9221e3cbc861c8c10cbd3ffe8828e4b092a400c4cb8b9f27923ffc86f8261241a3e647bd8b95186d31ae6408d1d1c1e54c47f6940f18d631a49869205277e342489a8cdd220a35f46d49019203a57747a18a030202221c725849520063f1c8618997173e4f24a438fff21be32a48598261241a55847cc865f0a8a51bc79b951d19fe3f447fd8f45185e160488d8d911bd9430e7b18fc71fee320468e8e0f2a623fb4a078c6d18d24c3490293bf220a3424774913519ba35f46d49019203a57747a18a03065a392c24a90031e124c74ae48e332be63cbc1da93c9290e437c65481cb04c2151432f920d2a3a33fc8ac8f7b1ff63d1497e8a3921863e640e89540aa6344146848ee9226a33746be8da9203240747a18a031c9612546c68d1b1a2e363ca9890810dae0984906952721021b5c130920d2a62342489a91051afa3d0c0808da92032392c24a900319023c2468d8d17253654cca6a800d108a2ff482e92611c9e5584ab28f991182559c79382771bda4632a93d449194e50dca938a7f173e25ac832939f0a2225c47978ff71a963da4492865f21463cc44ee8d5529b5559e2d291051dd232047848da92b6a559c2c08d5908b22a8c915907123693ece8828c811e1236946cf94d91f66459290fcd7d132e57ba684d135220a35f47078da9203232047848d1b1a2e342490f8fed243a53247b3965b2cd1487e9df8d099a12495c7f695311a12495c7f69135220a35f46d49019203a3204784921f1ff655448b48da9203244d490f8ffb2aa2441477592bd1a12495c7f690810dae09849068d7d203a3d0c1968e4b092a400c6408f09218616046c88f7b1cca539428494372892513ca99800d0b4a53c4ada8f991e4e55028b4cf4519d63d246e7853b1de64d949b1953329e245a26c8cc811e1236446c5865910d2408cada521fa26a342492b8fed21021b5c130920d257a487c8828d7d1c9612546408f091b1a346c6c78f831a223c7c0e58a3f270a4214726870902ba2c9c8fb944903923b8c0e1908d2231487e6d49019203a3d0c90f8da920324074a8e8d0919ba3d0c861955f1d5239349289487046232a4a3e521f9e8a280c83c4d09a26a33748828d7d1b52406480e8f4319023c246c78d8b1a6e1e3c1d48e211d2a3d244268c0121fe3faca228f710d7a01bc68491351b5244146be8e210f1e3a5442694450b0243fc6408f0900de487c1128f672cfe1af40098f731fd64a1c80c8f490752337480e8f4314060cb46888eeb2aa255748fd804313423ca499882e328d62cc47978f312a76329c919553b9e4e383c68e95dd1c96)))) (q (q (ReplayFast.packedGroup 6 0x42047f6938d0306327c898936b02fe3a946418cdd227232ec9e58e9914fa3c4c60e9103192935ee9c68c1ca8db4064a364f1b9ba241cc8354cad81365302674ccef2ab240d4a034cb5995e32d42e84f7199de33cca5a54ed8dbe53b292dd25b1ee2371c4b156a3949a0cd4b514c4f996232bc8884e699ff64ec4a03509191d239a4848562f99c6368c6cd8fdb1c5a3d1c80c51558eba4c52a6bcc5718ba535a64acc95191e45528c3cd7f05a6461a7d0c2b31b023e829f7cca50cda4fba70ed14717823872af2cc491cc25792a88cee91b0a5442ae5d1472b95318663091532c5d4e066279380a6db33a49b6502f995a40ba9b8cd3d26e1465e69e91969b8f371c69a8f1aa03340643755145966645127c4c3bb1f1155762c5955cadb735f4b6d54b3869252caa28cd8128a157be6bf95eea7cb36049f253999d864e627accd851eb142d634f90b49ca3156c72855e99a6e57a2a53cd85294d564e62395929eff0c0c7bf54df9b0e537a876c7dd21d9571627693d0ab3f39a4acf56478776591ab16cd7d2c5958566c196149dbf3b7cae254ff889a53faa26cd7d2899500674f8ccaa7c3336c9f053e39dc24f8a7c2cd851f09416e284905aa9ab360ca6a56079b06581aa49cd7f29254ea678993a8a72b360c9ca539da73a50026fccdf918394fde8b993f69da30d541c98a630b021af4ada4c41988203947a1c8a1247541de83b8f430846331aacdd59b2365533ea678f509c0334ec69e8e009c3732ec638943b0dd6367470d53938c023d0483550898c024f2c6fe4d279b52569c84090109b5331448409011216d3e2e6988ee91afa3e2c6848da91afa3ba47608d311ac6349c17188c9211234ec75a925f242a1c844d486bd00ee4e4c9af9323233a11d44db8ed1235e11f40298d7aa11334246988d271ac63ba48448d091dd22f4411c82e3158e349c6b18da91afa3b04698928525163da480a92911f9a4c8c69f8d391a7a3ea44db8fa5241a26a40de83d71fee4564964905d25aa3d9c2d294d922323cbc9678f2704ee0e4c4b583cb26b6358c6938df31fbe4b544648239158e35f47748ec11e4e09dc1c9896b07964d648b28db11b1649946ba8f43084659f479792d5259226dc8b28d9d1b663734af889631dde2f9c8fd8f372032363c6728ced220e41fa6c7cd091e86108c7fd8d8f1e914d6e9ad93590dd632ec6c591651b3a36cc6e68db120d649946ba8eef12c649a45f38cfb217a3cdc66e92fd29564ec486c93af18e21804a728c80a5fb403c97e9003277231c2967cd7d1dd23e944d4905d29b23fdc2d283d725ba4b3c96481bd136e232411c82e3158e349c6b18ec1278a4b7c51c8bdb1de235dc23e80530a86498c7698f1d14ba11d41258d9e9e3b26dcada8f1d0d8a3fd26bbd1b1235e16b45f392651aee35d44b152df9d8235f46b18ac71dd23e944d481bd278a2f441eb8f6722324174a6c8ff70b4a4b7c96a901f259208e469392c3077e14ec2a1904d136e3674013926914ba56d478e8de51fe9413668485a5136e45948d0845b2b6a41346eb9226a5873b0477489b7258616946ba847d24ca46c46d88ddf22114b0e2d28ac71ac646c48d78a5d17ce4b0c6d98dcd12c54b0e68492271ba64132844cab71f4a34e475a92189f173e2c210905d135242246988d3b252542267d28d392525320624a8f7aa957038488384230946220c9e5909f18e23aa424a92750a123dea6cfd08722d53fd68d59358a78b34247ae93c50cb246ec7fa8ed3174a573496d4d8b936e00d42a18f1c9b1f3aa4a7291c5204a3a748cf4da99a1235f47748d31127a36a46b195f3109a004c7e68e4f276536a677490f7084241744d493b32525338e6848ce29b4b2ff48029190a20b0adc0d193069bf3314c983546b9afa3b74a3555418a125502684ccbb1a1153ce95685449a133424a798df9220a36946d48d8f1b16367c6be94ab190242244cb95f3109a300400990ff1ee2393c7b992c30d7a3ddca6c91651a3651147d94d1b9a1252aca798df9211244146be89972be6213468d8d17252551161aa9444a11334248448e4b092a400c9df8d09211232048878b9529e637e4a5583a91a6e33747c191051afa41ac7078da91b1e362c710878f1d2a213460082251fd651147b88f6700de59fca688ca718ce3fb4a7c949b21a2040498391172a7e35b4a3b865912c54efe9df93b91fda381c8ac920d04c21b5c8404c819a1253cc6fc94ab075234dc8828d7d211241ac6408f091c1e1f94a9c95572bd212342c9884d002651dc81b90951b1a55d4a488fed29a253e4a4d9113025a108c8b393069b1b346c68b9292a95744146be8d0929e637e484494ab1902383c6c68d8f2a3e521c68e910f14fe495c7f6949b27e641ac684908929e637e468e910f14fe495c7f694f9110e547ca4d94ab290e310c6548f83220a35f46f895031902383c68d8d111fd23cbcac193070dc642cca688a57270e37ec00693e728f61234a3b4fe9a0d6342484494f31bf234748878a7f24ae3fb4a7c8a032956521c6548cdd1f061fe42a253f3a7e605743848fe923ee3cbc0e49583211a4c1c9c386e329a1560e8828ee92b05495e8828d7d24ae30e4774896b1f0e562c0064d1d9a124224a559487188632a466e8f8320d6540c7078d1d172a3fa49f98c5f29f23fb4a078cab2ace1dc459486e726ee) (q (ReplayFast.packedGroup 6 0x314c62c8e1ea2ef34247f991771ba6512c693940720121b5a6b9c6bd10fa43fc8304c1b997641aa830cd0928c61b7c2ad91ed1ae24182b5ecdd11ba632eca36901d2d7a3fea9e7cd091e6e3cbc6e88eef1ba63bcc38f8a390b322094a368cbb203a3d1467f8607138e4f3c9ed8c1b01fa3b9c0f68d8729be35cc006884517fa3d9c51092db14f634546b08d191ace46dc93092651aba3e2475f4c1b9a12374ca368e1d092a400c81a8a0319ba467c7a58ca30a8a3c7c60d4cf18b164e72aadd1b12ab64f9260dcd091de6374c6e7853b2ac64d8c9b2887d25b646c468a8d190b16352a9edd3db19c54f3e68488251ba651b470e8495200640d45018a391e5e4f3c65e90071e054f3e38f88251ba651b470e8495206a280c2cc8ef319ba3cbc9e788251ba651b42cc8f1f03961c3c60d8dd119f23d1c6fe8f4519e2424c81a842314063c7c7978cbd287636bc4128db1004e3fec66e870f147e0f4438b90ed0712403449294751e4e457c6478bf70a7634146848ff31ea24c2c808945921024a6c36b9017200e29ec713907d02ba533a682d4731a0a4a6c0f6950c9a0b516491795b09837125460d53cf8a8a4f3c6718d091ba61b945518a7f26c64f7496d53cf9952306a70ecf47196e38b260dd00318361b5c67190811fda32dc9818df912ca14ec6b94c1b9a1251cc71f90071b6a305460d8c211c3937e6a3994cf27f63d326b9cef32362169443e908d26e635ccae04f039a1233748cf90df1e9639646518545039651cc98c8f4d9a1e34649c28f4ca47f35047f7cfef299d30666848cbd20d257749e6546da8da338a939ccf119f64226852906a98c74cf46848d070ab233ac7528c6317160e8c2d190351ed232f484492f322ba125466e8121200608c451590072d661b5c7378e85210249cc7f6924898c7341c33c85591d4a3d8470a8e8d1cf63a6c74e8c631832315491f4c199a12280c6798c19192e28ac0904c1999ba592c492924518763cbc9be9235182630647818df9178201c49e79249242a3fb47f9903b28d644f2631cd091cf633ac6798f69197a422424a8cdd2006401c36b90811fda48fc6bd8c63246e48d43739383024228ac9584c95982630446798349056e48d2ae1cd091fda4c3490294cf1a863504a318e0d180244dc3c78e94a20740446d4930b1a8635047a896eca743342442a842124c642ac6998e0124bd387e9c68e1f20523dd66a18d412dd950be2c5942ea79f338c6788ceb22ba4f747a48ffb0a7655441c98dcf1de6525291eccf119d6374c7a45249a71a44aca17523f99ba39f4624923f26ee1dc4924923ca47f312466e8e7d1cf64ac495d923f0dce49261188120a6d74dac92450159d4a060c0bf913112f232ec8358f69202a4dac9e78ca7206633747ba933d1cf6156489c8c4927f14f3e9e78f2f2262060c80a8cbb20d60274653903319ba0f4449253cf9a12338c0c19285206a40649e792f9274244c47b4936b197641ac80a8cfb214a4f2ca038495200632f480386d72102440c8ae92ed150225e4300817f1d4a525cae190d91d3a32546248ca719ba4cdc89c8d051d0e1f748cc4c9599c634240c18601206a32ec835915d22064f2c9429407092a400c65e90070dae420480a8cfb214a4e8480c93cf25f2525c86c8e9d2b8644c44bc93f918ea329c99b53cf86920adc9fc54979f2e3bcc6e782c10a76558c42a89bd0c76464c8c88393134249ac9859011289a51ac8435619a61630767a89472a7f334240c1903527964a14a038495200632f480386d721023fb47b48a7d1af64a0a80ad015030632ec9e58a7d213e41ac78d92ed150244c404e8601256a4fe460e95c321b2586474e8ea9292e4f3c7948231192a45642f19199199a3ec28accce3030640d49e59285280e12549068f7b203232548ac900325da2a0402f8f9923ae0ce4792879923323cbc5278fdb1b9a3bf46fb87590292414264ad2ed1502331a8acd2ed15023c9c6634c1d9a12060c81a915d2206405465d93cb250a501c24a9003197a401c36b90811f2e29f484f8ce11fda3da483592b51e2630747a8930b202240cc8ac8c49013e35ec64a4c1d9a12060c81a8cbb279629f484f8ce1250a501c24a9003197a401c36b90811ed241ac95a8f13183a3f3404f903319293f360c1903522ba440c80a8f9722b23f3264acc9529b339fc92c515999c64fe49068183206a32ec9e58a7d213e33848988f6926d641ac83992852032501c24a92b502fe3a9465390332272416c7438e711ef6525c7ed92f917b60d5467b4fcd830632ec9e58a7d213e33848988f6926d6440c0bf8ea52022329c89c8e6f2b6344ac9ce4f979dda3bac935901126154fe66848183206a32ec9e58a7d213e33848988f6926d6405483590732206457475291791f5232f483495dd2bb656049e693f91afa39bc6238e0d24921c446528f9728e62154ad89260a02b4e840c1913112f23a6c65d8f7520d535ee81a915d1af54e8668481831ed240d49e59285280e1254801915d25da289c593923718424e8460e549799c2060c65d906b256a525c3da9258a207060c8818f699a1240d49e59285280e1254801915d1b6a45ca881c183250a440a895cd431a8244aa942ccbb20d6374c6eb90a4a207342465e8c9f22624dac0bf8ea51906337489c8c49030640d48ae93cb280e125480190070dae) (ReplayFast.packedGroup 6 0x35ec7b493cb1c96029c25192e919c624e4af28ff524ee2674a0e4e4b959e415285fd1c122133bd4a364e458a123912860c00d20ba3bd47738d8926b2360c7d68df2a2b332f49c9849520063c7436b903522ba349a8eecef91be545d67549274a79f3a349c98495200640d48ae8cbd1d263a7c9e78f9920d23064a86912d1f9e576c7bb87e1072645d41eb8f67292545d66238e7d1d1a4e4c24a91b51d7a45d493853cf9de63cdc65e9393092a400c78e93cf0b2646440038ff723ba3bc486f8fcf2bb61f840cf8e33272612548018f7714c6467c8ac51dd800e42347bb8d7f22c531f69c98495200632f463e541f8b2621a4a0f4c7da17a4d647cc8f4b20d23e527aad035197a4e4c24a90031e3a1b5c8408fed22ba2f049fa8ef122064bb46c5935929aa3d54a884c7798ee443429c8c7d23ea477263bcf7d18ee44426f2cd8722c547068c88de5238135ee65e9393092a400c78e86d721023fb46298d7aa02b405474c8047269d429665d906b06aa0b0485252ef9dea51b2b0cd0112c315136775944ca5e33b9ca2752f588ce180465d906b288a3c6c7a08ce10c624bd497892ef188e4304318846725e64bbc88d8601197641aca228f1b1e8233f42338ccf1f6143062e890c10da2446ab4bc81f2d2d5116a2290ed11822a049799078a88b230438b8467071241e404e86e725d2457ca228bc1188e18c495c5445918241e404e92e922623da43b893770dce2ca41e89285206a40643bd92f90e2e33749398467197a4e4c24a90031e3a1b5c8408fed22ba4f2c804950d241a511488191091de23a9474e8ca7258642fc95d855918924a0a68bccbd272612548018f1d206a457486f93192bb651cc77487331f6734dc7d0544588ce328c750934e9de34e4c24a9003206a45748cf93191de1346e6998d2f25b13bee77d8a2126e53dde81a8cbd272612548018f1d0dae42047f6915d1eed4426a759035197a4e4c24a90031e3a1b5c8408fed250a40648ae84c70a963dec77d8a2122123f6c6e59373108a53547bbcae712ca4ffa884ceab040238c2826d05d27294b0e743838923313fd681a915d1efa2dac8134ce39ed24f2c08f8ce29b3f4e4c24a90031dce3bac8cf8f4a99c7026c94150bda50a40d485e50fd9e0e1a7c87e56b79a125adab75cd092dd536d66848db4aba73424ae952099a124822afacd092be94c666849318a33f34248cf55019a125402b4fcd092d3d4b1e68492c6a1ab342486a56619a125982856cd0921593f666848fd8a8c73424a314f219a1234fc7905303a606338a97cd2f919c54f769ee8ce29e3b342480352279a12489a933cd0924cd4b6e68492da9b5b34246d652159a1248527edcfdb19c53ad66848eb4a30334248c0525f9a12497a834cd0920d144b6684912c9aef3af49bd8085149a46f2778cfdf1eea4e7296fcdcf26e54f160e18965265132067ca8fdf204d53ae65d94eb20d54bf69b89264a17b2094a3650bf997641ac8198e9d0fba4cdc85f892499cf28c467351ad9a6e46b2676c5c91f7d56ae36f95aa99cb2c649884fe59b9e1d747f24d8f9cde304c7b493cb0ee22ca49418c45227157c61609562ad9f170cb674db38b26414ab3ecf75273935d66718d7f1b124a1481a9019197641ac3008e8f1d523abc86c8fdb1b1637346f9944ea0ab029c82a4df39d8637ca967d2cf1249362e65d906b0efa1bcc85256ab9b9a3bd4b555359a50a40d45ed946c9be721147d7935b9a7234f493252cfa5d202727e6cd0928c6211486650519b9a3bf49874f259a12518c60095ab9b0256aa8ebcd09206a457465e9393092a400c80386d721023fb498693ff24da3dd28accfdf27394db625e8e1ea4f34a1481a8dff804e51b2976cd09206a457465e9393092a400c80386d721023fb4986920528e637e491f93859a864e14706550d9a1240d48ae91791f523064b4f96eca54734246a18d412545454680a91509d2b32ac6825393a50a3e2275fce67056e5302ac6c76f2b194ec660d8c5d2762512c89d825b1fda388c89e83fb28cd3e2681a93cb280d5a7668484c91dca3b8c7738ecf198232ec60d8dd11bae5a746bf85ed1f1207b469b83a92652003487f92c925964b4c96d91eb1c52347c9f28dcd0f1e3adc6e3875d12c64c547948f2f1d7e060c0bf8601272643646708ea9103e49d280bc00d21fe347ab4ecd7f1a125a742648ee51dc6405c6a18d412256003487f8eb51782136c74a92412102404280bcee31a4d5a767728ee3197637449c990811d4e40448818d2717824c2c9358e631ea235fc2648c652256136c00690ff1d2a51cc9058ca92d3a5b1a920d30b204e3d44935968928e53e267738f89261a32ec60d8dd11906490430090351ed24e4c86c8ea71d52338412d90171bae51b46e6825b190613247728e8d1b12350463289650b0244ac7d78f67178229ec60995b51e4e54340bf92ed27f22a047338dff24f2140c9b6550d9c4a51cc9368ca32801405e6fc8ca118863afc682ca7d02fe40ae9bb9138a483342498684c91dca3a3414981832482350c6a089650b0226b4895800d08263d9c75a8a7b178256d47128f2728e649b473191c709b640aa75fcedb1f123b949ce93ff1fbe3ed41fd9466a48349046fc4f89a1023fb2920d24127fd44ae4b289ad2651440e80891032b4d4fd6986926d24d6388c89593f4a013))) (q (q (ReplayFast.packedGroup 6 0x368440293e2a5ab3b6c9f54ce79d5a339a9d6ce9d194a4cfaa0ec767283a26747204d5d9ac635946ae8d5f057d4c6e7519585898e4712b5ec73529bb3aa4a6e4e439e4e46c26d0ccbb22ba3fec6d08e432d7a5612721ccbb22ba3fec7218cbb0fba457481a8a03203a337432f892504624c6a721ccbb22ba3fec71f86d721023fb464d8ca91946390c9d693dd25364b5465d915d1b1234646b08dab1a2a358c6b28d372cf2459468c8d611a2a35946e792931fad45967a491651976457440f8ea9203a33ac7a28d7f1976457494d8e8d20ee3c9c8278f2112ca16047035165a2ca498442252d59e9a4814903901125aa00348d54e43997632a48ae8ca71c7e437c72c8f4d21261254801919f1fbe40d48a98d611aca4eb49ee93b7273a557c7218f48a3574f146fc53ad9976457481a8a03203a55643878f4920f24eb28b2ccbb22ba4a6ca6f531ba2023d246e883d11e894b567718da71ac6368482e92d52636581c8b25333999a3ec2790ccbb22ba4a6c9e2904f9dc63b9c746915d1c7e1b5c840939d209e4042adbcd191b5634546bf944f278a48746a58ddd1b9e3bccadb4e0fa5e23b9c5fe900523814b463349540a8ef51247f6938d1c7e437c7ca53b7a8923fb4a078f9b1c7e481c86f8fa2a0372afc9a3506b997641aa844ccbb2111344e80d8d12a0c7310c5618f3c9ad734cc69882beaddb45e47d4969f2dd94cbe5618e54a38702148e153239f8e14448d14d35964e49229a6c0852621575eaeb905d28c93836706933ea5933bb40b59190a0fb329c99f4e0d98ea4cda89bd1371c1946e68d9815f2369531ea6390689cd34cac6a891629a3724f48f3567da6163d44b3e51978ed64b7a9f5cd7f27d554be169952ea2d7360ca6a931d0fca463a6f2c3031bc94d9e6d78df2a8bb1a041aa90f2aca31f841699651292550963f08a9d039a50949ca4dfd98e237f4a2e90791e894da6770813f23253d4e6a18d411d6947f66998d2f24c5445e8018495222e32dc8fe8c1b1c3a3bd47a99003092a32dc70e8dcd222e47f460d8ee71f063bd46c48ec329a214ec422863b26c64da49b3916b06ce465c76c8d391a353d4e7a994ca983732dc70e8d9d197639a460d51fda006125465b911719de47f4a658267099246e48018495196e47f479a8e1d1b3a445c60d8659204a41f457389651b8e53e283eccb72996132413395b50b4a423496951b9a37225945739003092a32dc70e8dcd0eba29fc83e86bd0b4a21f49648f5d269a409477e8d3f1a9634d46978962a37346e42d2908d25a54d3679a8cb71c3a367460d94f91b8f3cd462b8c5d225244ec1a98e22a5a717b46bf9328a3fb33bc88b91fd2006125465b8e1d19de35fc2ed8dcb1df21a6423a853b26e621f453f8cb71c3a372c2ed8ef926c64b4c6e392c926e6198c30988450bae261403b936726d237446c48ec319824d340f68d1b1a1a34e469e93231db23b6c77180f3265e372c6e8875d12c63f546b551fd8a76176c8018495196e38746e58ef926e621f453f91fc9f5f36246a08965278a070c2098faf09b658aa677ccef196e445c801849520c640949db90632006125465b8e1d222e3be46e585db28ee176c65b8e1d1b963be46e88f351b123b0c66092d11c1e423429d94d126d24d9c3bf89bd251a346c7908d0d1a7234ec69e8ed91db64ccc8d591a708ea4cb2a3bc53b26c54edea658e1b04ce13249db8d7f28ed4ede62b8f35183632f484991290a960d4c8c093b7284551966858d0d2431418e8018495196e387476191171dfa418c6779117200612546e882671c36400c24a8d7f196e38740428dcd09923bf46c49465108a3d9c7ae8a7b1a7e56d47d789651a164982831d4cb1b96176c510936526c64da49b3908d20c6021469f8d1b9b1235fc9e28d1b2525519662b84c9212644aca2584c92256513ca328d091bae32f4b4e86d7200e400c24a8f8903063b9476d8ee719764ec4a0395951ff551967718ff299df36248018495196e38747618d9d1976445c9c98423140633bc67c8ea9280e532c94d826728ca55149c95465a04a3bf466d881f22021f7411880851f62197cb4b8f31199a326c7139199136e519474686bd0b4a3ef48c5908d182e44ac6a54d3f9a7e34e48df4e079ece29ecada547795ce45fc7b38a7b2b69445e801849518364e4c79383cb13420b148129129196e387465d8d9d280e3fecaa29025200612547938c1b22523674638945d2935331e74e8023198d434665b8e1ca93732dc9c98423299632ec67c8c1b2252501c6fe8ffb21da3d12894d1291cd63994a3054f999764e4ca038e1b2a8a3fea60bcd351a62305a633cebd1c45534677c853b26e559fe65b8e1c9c43303c9858f512b6152ee5e08d431a8252ea707cdcb0a764d92adccca30d22280c0c195b8983b4c2c6788c1c9f070b041aa94caa96b31c46fe945d1e8938b62fe86071f61532e70e8c1b1b3a32ec7b894071c36532c80e4e1d99763874716906b28da33bc6798dd31bae52d2887c8251c3a32ec835946d1ba6375c65b8f711c59533e81a915d197a4e4c24a90031e3a1b5c91f90811fda41747d68eb51a86533a9dfd035197a4e4c24a90031e3a1b5c840915d0b921b7cb0c525388ce4632670cea919c235ec3da8bd7014e494c6718f7ca4ef398c623863124e13fd60429050ab3b3384ace55e5959e) (ReplayFast.packedGroup 6 0x407469b8d811ac23d246758f45195a4b346b18d6521f535866568d611aca58726d5ccad1a3235846d58d151aca36248b295b702c6361c930921d108a3d8469b961b1bb956de8b28cad20ba368471f86d722ba42047f690351406358c6bf95b72c2a514c573869f1e5e4f746fc8cdd03964eec654865eab6f459465692cd1ac63594adb8d511a9e0afaadbccbb22ca3c246d0915d29a63b9c71f86d721023fb481a88871a3234546fc9261273a211480895b71942418c9ee53bb9976457480e8607089a4eea8b2ccbb1a3245746d094d31dce45946c39163108a345493091651ac236ac6b18d652cf1459665d91651b424574a698ee71a323454a85884524c232ec6d0915d29a63b9ca858f6714f621146bf8d89195a4b3481a8a031ac2358c6b281c31aba22ac7989675197636848ae94d3206a280c0298dcf15463d248fd93dd1ace3e6ab3ad2d908fa0694ab191fb1e924f747cd8d678e1e11349038d671f6145968b29207240a3d3465d8d7f1b424574a698ee72a1632b49669035110e358c6b2939d2b4e070cb3a82bf27ba3bfc450932ea2cb32ec8ae8d7f195a4b3481a8a03203a358c6b28cdd1ace459465d8d671b424574a698ee72a1635fc65692d7259a40d45018da71ac635949fd81c32cea22ac15f93dd1e621c243878fb11faa11347e451659e9a072c654865f0a8a3cc467f8f450bda22aa6b3ccad20ba368471f86d72102358c79780472022360ca2956759ece29ec4228da11b560e4cada85812ce9431e8ae9035110e31ca656ccad27ba36848638ee71dda3b846b39093092a400c8a9919f220a45926b3cfdf240e3e6a863ccbb218e35846b38da12c4a3bcc77792251cda457480e8dd11e8a373c65693dd285640d468c8da71a2a358c6b29219262e3f5c65d8d191a2a457490c8cad27ba50ac00682f31c7e1b5c84090351716358c7ef8f95219a3b7c86f8fb52a9619e47489341266e0adc2e68c9f1c9a3d348088d370f1e529a7ebd2072b4e4814a6088a11e9a34dc6c0878f1fae59647f5928f18021314b0f91eaa18f32ec8ae901d2c4a37447a28d611ace36847798eef244a373c65693dd1c7e1b5c8408fed206a2e2c849849520061dac75e93631f363cdca6992071fbe467c6538c6303460adc8635625995a4f74a158a4d066a003417989a91b4234646d58d152452589465d915d1b5648a47a49093092a38ec8a1945521223f7aa2accbb22ba36ac9148f49228600347b08cad27ba481ca2a95a6ac4b589477b9219237e3e6c9038fdf27c63d849835625997632b49ee915d1e921ed46d59229001a0bcc81a9093092a4f8c7b09625241a3dec75893e09f37457481a91531f3654ac93651bf9d7a46d41da9039237e16ec8dd56259976457471d9069225a3e547e7954b1fbe3a44b1282b72b4d42467ca9091298d51566d0915d206a0cb484984952006454c71d952b24da1eeca2a82b718d244b49068f9925a23deaa2acc490f6a457481a9093092a38eca3c923b1ef63a2490694552259450e0068f6105e64f8c65693dd1b42457481a915302d64c1c7ef920722854c1e84984952006454c8b29105233d450e93695a72a57026ca955091995a4f743da915d206a3ac49f04cad997650ac0068da122ba55446568ee72a1532b665d8cad1b424574aa8942b0d7a38ec6d594ff1e9248a42c095b51e4e0e4c4348593212241a48968f951fbe50f48a15091a2ba40d41969093092a400c8a9920d1f323dec57f95411d6242447329306a9ff3bcc6e7853b26c532b668c8d152431413e65d915d203a08fc4e393baa85732ec784800d22ba50ac8278dd11e923d8465693dd20fa3f7c8a1507da2ba40d45c59093092a400c71f86d71f6a467c748823f20f9450e65d920722ba37447a48da1206a454c68c8d152432569c76894a324d932b6a15800d209e3d8471f8f0922ca3f7c65690df1f9e450cad38cbb240e48148ae8dd11e923c2481a829322a63d446298c5101ca4c04a7f8e89247631046228f4d10f209bcb0b926c995b32ec8ae8dd11e923c2481a954b2c4a39fca2a5165997645748498495200638fc36b8fb5233e3a44aa596249ec332ec6d0915d29a64bc2b12d15d206a2e2c653933ea09f32eca158f091b42424c24a900322ba407481a91531e8a413c7468ee71dda3bacb1293dd1ec2467c7ef920724da45947308caca2cb32ec6d0904f1dce424c24a900322ba3c24a15901d1e8a3a347758eed2c4a4f747b0919f1fbe569a7b0d15d206a2e2c71f86d71ec245947da8f4aac4b3c24b128e3f0dae457484090351716481472c920721be3d8480856259a32345490c858b22ba40d40c19093092a400c8a98e3f2c4a3d348cf90df276e3d2c8a1963f1f9e50c465096a92b1a21e2827cda11b5648a47798eef1ace34646b08d15244a486482782c114c64c5c5108dcf26c5413e8ae942b1b4200346d592291a3234546b08eef1ace3bcc91292191aa241dc736904f2b4e3c2481a94c127b95896784915d206a2e2c531858b2c4a3d346528e14a09f32ec8ae901d1e8a3c248498495200638fc36b8fdf1f6a413c65d8fdf1a3234548ae9219203a3d1478490351716424c24a900312ca298c8cf9625194e3852827d3dd233e3a448b250778de635fc99551659976457481a8b8b2a9619e49a0542b85e6368468c8d151dc248646a6942aa7c7)) (q (ReplayFast.packedGroup 6 0x3abc7ed940b1af63da49e58e0b29664a0aa05cdcd21be457466e9393092a32f4aee8f952b023f7cb3e95b12c22311c04291391ef6329ca055683a2ba23045ca8cdd197a4e4c24a90031e3a197ca408ca721be4c647788d9f2b0251cc3888fad127a5a0a63bccbd272612548018f1d1af63da49e587710dce4adc9388c7716d64a0c9eb8ca70692318a9ebd0df27ad31de8ae8b290c02511486c9393092a400c63b8c8d1952329c815919f26323bc46cf8fdf28e62f049858d371f4249dc935826f273931de8ae92f306ba1b9c95b88c1197a4e4c24a90031e3a1b5c8408fed18ee3da43b89377165233749c98495200639bc62391391d4a32ac8cf8fdf2b4d31de5e08ef118c652cc15b8e1ea4e3328c9718bc1202a3bc2971c09d22621b9c62386312b8a39f495c502ba2ba23045ca8cdd197a4e4c24a90031e3a1b5c8408f6922063d2c5e0919f1cde311c653865f0ee240ac594533391822e5430090d90ef656744418b292666441a664c63124ee2ccc1e98cc92319564669b94ecaccb19845fb8c471cde3da40bf96651a095ac626d81c3166133b63888ceca26732a466e8ac31246311c7378f69279631cc4018877177a01b489993772d6232ecac856b1a55a5ac497192e706ba44e432f8e811cf21f745ca9271124e31da923cc471cde35ec7b493cb250648dc9c19246a11f35fc840908f038657b48ae8f1b1afe4a1430092cd21fe31940e18f53258e2f0426d95ab1b76457466e8f690fba1c5c6c787dd188e39bc66e8f691d42328c9e88e9527f1363e808930b2b4e3d446559473290232a43b893771b1d36ee86c8ee71de61bcc80d90bd108a2ff48468fe5200a489c8c98bcd1b762cc2847c601211e4e748408ce704b63a846bf8f1b250a40d480c95bd0e2e328c66e825b1d421c3c32f809d22624f42aded2f9219e3c9c87695bd27a1339e808915d1e361c5c3ee9081273a3f7c7f69393092a4a1481a90191dc645dc4d4800d2926542c7da94eb16ce3a5c97c870f20f202749748e4b19ce4ffc7bd8b9f001a1c846c18ebd1dd246747d29119036a355ca32935ea11f43648ae8d7f250a3b9c6c590bd22c6211484696ab1982489a8bbd2791b9e4a1481a946d1df245528bfd15d24e6373c6bf800d250a40d480c917f250a40d480c94eb25f21c3c83c517faa1653548bf93291d9e070c9b1853b25f245dc9ff825b1c95406e77386f322c559f68ae967c98ff40647d88a0320694dd665b8e1c98771df4a275525a0ba003442a8ef320ee0b4c97e4d61a2ba3d4c0068f6c9ab745746c28eeb14723e4498e8d3124be2152980ce99193e332a781d38f1ee934a669491a0a18f4174b0353dda2ba1dbc81350e5a11a458c78490e4ab9f39ac61f95cea81748348964de59dca3792a40cca919ba5202701ca6320bd35968d695d6addb4574b765153a97637e29b6d15d1d3a32949d68e0d26d9430e8cf8fde9cb3396469c919c9cb3457487f8eb51ac734bc69891e6abd745740038ff710a6298c7a985c31c6556bea6695af2bd538ee8ae8dc31b964b6a849d15d1f9a2274af74e3f9afe34346858cac9b4345746bf8d0d1a163b8c86a8cad801a4f1490c53bb9ba6375c7a28f409e9b4be49818d9d203143ee1df92deabe3403460d95f11c35413e78e86d69b5737447a4515da2ba40d450181831b5633748278ca721f6011c74c892519a2455a87dd0fb1e9a36ac653904f19ba4eec656905d1b4238fc36b915d210240d45019093092a400c71d8d63240a3964903906920223baca2996091e5e430c7cc4f4d9e9a36ac653904f19ba4eec65692cd20ba368471f86d722ba420481a8a03110e454c6b18d651886072c32f81211e5e3cc4a2984c520223bfca058e029b5743ec8ae8dab1c7e437c72c8f4d1886424c24a9003233e4eec65692cd20ba368481a8a03110e358c6b28cdd1952072c9ee90fb22ba36ac71f90df1cb23d340e58ca91886424c24a9003233e3f7c9dd8cad259a40d450191531ea2358c6b28f0d008e431c78193011e6213146ad88aaa7bb3d2ca298f2f0a8a42cc7988eff09894eee87d8dab22ba40d45019093092a400c80e8e3f19364eec64d8e3f0dae4574840903514062e2c80e93dd1afa404466e904f008e3a64492865f266e1c3c6838d60a7bb3a9464d90fb22ba40d45c5888722a6481c9028f4d1886502c9ee8e7b1d2233740e5904f2a4a30ec7018c63267a4dd463f901aa7bb454c87d9207240a3d34a058c9b22ba40d45c5901d267e3854aa58f45211e4f729ddd19f21be39646be8f4d19ba3d2c0e580470a8a197c67f93bb1ac34f748478f44a1f736ac84984952006457487d939d1fbe467c71f86d7203a34dc6c08d611e9233ac7a28d151a32486c8c293e31f6a3a44afa920d1a96169465692cd206a2e2c8a98d631aca413c653907d29ca4cdc78493a31ef63c449ee865911560ea4a23524f99762e2c7528cdd194e385499f9245047e4dfc9274dc79b8e41aa894d12920d53dc67b8906a9e3732ec78d55ebabd641aaaa5ccbb2a95538e65d94e2a99b53348355033a06641aaaa8ccbb2aa153eea7d906aa9a732eca69529b99764a6a7a4ccbb1e9141fe83f906a9e833d04835501d99764072839d07320d54e0665d9380a49b32ec926561d9976493a84fccbb213d4ebe9d7906aa1b343648354ffb99763fea87dccbb22ba) (ReplayFast.packedGroup 6 0x3c6c7a05271a2ba5a0c9c98495200618049389139191a326c6548ca32b2649cca228dcf21b2367c815915d24e244e465186012b26511486c8d9f24e63bcc6e78eef1952326cb41928526664d6468b960f2d0644e464d959324e61804a2290d924e240d46518d9f19524ccc68b9359172a4a1480c91f320ba533c98e9473132e07b48eb83d125f2338c71651f38c02564ca2290d92d0644e464d8ca9194649cc9388d9f26664d647798dcf1e3232f49c9849520063c7436b90811fda0034204885329fe4d8c995919323221dac6a8892f1bf237948f9560faa1600348468df320ba5134913502ba6323bc481594731a6e0acc7c2960f10aa1b94ab14d17a6b2342c686940320ba003490c9585a9aa35449955333a2ba373c65e9393092a400c78e86d72102440c808930b1ea251cc69b94972a16003442290ff2ac61b9468f5593a2ba44e4651927111822e5465e9393092a400c78e86d72102180478d8f412b263a346cf90d91d524ccc7728ee3220640445e0930b25ea49ac5409584a667457494290352032180478d8f4124e244e465195931b3e4ccc97c90d9195232344609393092a400c8cf93191de240ac7ef95b11a2e18c49295593a2ba180478d8f41206a44e46518ca9191a49c49c9849520064a1480c959322ba41cc81a9139194632a464d9683118232f49c9849520063c7436b9081250a4064a27800d21fe33248ae9683227241cca27800d259a42343008f1b1e8240d464d88c1172a337494290191f4a35b46e68fdb244e08047578e3116523ec479885ed158e22aa7d2d15d1d8236243008f1b1e8241cc89c8ca9193632f4006884517fa41748fe8e4f1a263f7c7ca9069241a3e948ae8ca91936230465e9393092a400c78e86d721023fb49868d7b0c022f04b3d96450c624d64a1a925321b13e9675a8fa51aea34e469e92652a7e2e5493b915d206a33743008f1b1e8239146c490732726125494290191782306475a920d1a7234f47bd8d7524ca49d477e89271c623f6aa9fc8c1172a4e4c24a860107a6220ca9f8f7b1dee4c6c86c4fa5a2ba32f49c9849520063c7436b90811fda3d4c75a91d71bf234e469d8303132e3e92664d10320222f049858f5128e634dc49e94971a3e479c1d4889d25f233249355593a33e4c64778902b1fbe56c4a398d371f423c2460e92f90f6a564cad35497a2ba32f49c9849520063c7436b81631a4d30d68ae930b2cfa30747a88d1f28e5494e93b84c707a6494a89cd15d24e25a0c81a88c1172a337465e9393092a400c78e86d721024a1480c8f692796197c3b88b2926ee44e461a915d206a33745ca88c10cbe44e437392b3165249c4b418cbd272612548018f1d0dae420494290190c0249cca228dcf21b2367ca4b927719c62f0497c91031de214eca7f8d8326b2558ca6788451dc653aca6a94df1e124744a395497a2ba49c4300944521b240d466e8b951182197c89c8d9f24e6373c67d9683197a4e4c24a90031e3a1b5c84092852032525c8ae8601288a436466e8b951182197c7b4877126ee2ca465e9393092a400c78e86d7210231dc9ac910320222f0492a8cab2b4d31de300944521b233745ca88c10cbe31dc77392731b9e4bcc1ae8f690ee24ddc37396831af64f2ca4a8601288a436481a8cdd172a230432f8c771dce49cc7798dcf1ed21dc49bb92f3165249c4b419285203235ec9e58f092cda3d5431892551d0632ac71892371fb61d9c63a83d11bea3ccc8c988530c7643ec98a5495a92a4a0c6558c4916d6391c74292baa92f4be429d94972ac64d644228f4b233e3ddca854c35a0e6427c7538e4524aa2f0460c91031de248346c18ee31b123dec6ba944f24ea249c7188fdb1b9a3bf46f95139a2ba027497291311ed21dc49bb8b2911822e5466e8cbd272612548018f1d0dae42047f6930d240a35ec64192e32b964d3c73c9351227230d43b9911a99c74bcc1ae87711af63da49e58b3319c6026c63d4ce399c6507491b54959de61d9ca0e910d1e4e3ca4a4a525599ba39bc6239138a4e3457481a88c1172a337465e9393092a400c78e86d721024a1480c93cb0c023c4c7528ca70cbe1dc459486e725e649c495b902b24aa33745ca88c1194e197c37392b7013a4ba43b8927f2796511474e8c3d213e38349a38ea90a06466292ad0d926b2495495b8f6926ee329c7528cdd1af64f2c69a8cdd18921cd495d8e8724e934d691b8e0d1cfe39eca0a52559e8249346e88c6324aa457465e9393092a400c78e86d721023fb493b8a271a69495663b949725f15056a0a9274ad0740d44608b9519ba4a1480c8d7b1ed24f2c3008f372d064be485290d9288a3c6c7a09255194e3a7432f8b290dce4bcc8ba92b70e6a383491b5255a7261254942903520325a0c97c94eb0c02429486c94451e363d0479b8cdd1d5223047788bc125ea4954801919f1fbe1cd4ad35683a2ba3cdc4608b9519ba4e4c24a9003197a1804b41944521b2362c63b96f30cbe52047d88c8d1936329c033902b225a4c647789359241a51cca0190851a6e0acc407960ead073cdc30090731e36379c6f58f411d4e1ed49998d8b2d062e5466e8ca32de62ca404e9275226239fc99d5683a0564d646be93330f6a3a9c81a88c119ba32f49c9849520063c7494290191ed25a0c3b88b290dce4bcc9bb8e4524ea4adc1ae8e7f1d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x433c7cc4c4ba2ba2f0404e92e9227240d43ee9415256e0e248af928520323f6c73d8ca3194e323c9399271197a4e4c24a90031e3a1b5c84092eb1e2a312c8ae92ce989740447a5930b1f2a467c935906921fa48348478f98a6ff543497691031f3216a43f2875d24f23f0a967d41524e63be473d8ca91936373c9388cbd272612548018f1d0dae42047f6930d1af6344ca1a8fdf2c8a3e5442a90692622009c7cc52c39d463a3473d8ca7195250549399271197a4e4c24a90031e3a1b5ca868ef125da475c741d20d1f320c0c84752b7a06a4a1465f946c9cf7505489c87dd1cf64adc7418e7925860274974838923314b0ea0a91390fba33741e889249cf7505489c87dd19ba1b9c1e88924a56f457495b941522721f7466e8e7b25860f4496752b7a82a49cc6e78eef22721f749388cdd197a4e4c24a90031e3a1b5c8408fed261a48147b492b5256e4dfc67092bb178230646258c43189228acb3e920d1f32454c924865f1fbe360404e92e91c963a347508e971d3a40447da8ef11d8249e4a3582e305a64e82725ccbd272612548018f1d0dae4204b3e941524e644e481a87dd250a40649a78e0d20223bc4771908f03da0c0c97c8e4b23ad505689c87dd19ba3da430090731e363d047538ea9282a5674745937f22ea457465e9393092a400c78e86d721023a9c6708bc11afa49c460c8f9924f248347b4937f256e40d466e8fed250a406404f87b50e6a142495d92f924923dec7388e7b1c1a3f6c778937b1dc617b400690c4a2eb45d44418b290cbe24945158ccd257639ec8cc4e8bab3a180478d8f411d5244e43ee8cdd0dce4964118865e99c3311c7378cdd1ed24dfc95d559dab3a45746538c9b282a41cc9388cbd2726125480192851a1634346898fdf1f2a467c8348ee31f32326486a84db2431567681a8ca71952326ca0a86011e363d048399271272612548019285203254347788f991dc649e42f692ed2c8e1f948eb931d20ba003486292f90e1e56742aa8ce09a2745746538ca9193649c465e9393092a400c942930b1ea251cc69b82b31a2644b47cc87112d6e16a4a764d13a2ba344aa0ad15d0c023c6c7a0941520e649c465e9393092a400c78e86d721023d2c80891031f2a4c2c8348f511f323a2c64d8ca9194e4efca39919f292e57a4b4291589d17457465e9393092a400c78e86d72102180478d8f41282a440c5e08c471cde40449858f4b1d4e44e43ee8cdd1ed24dac9748e8b1d2e3a747518fb5233e49ac1f287e121fa461cb298f331e4e441a745d15d0c023c6c7a08ea719ba32f49c9849520063c7436b9081282a440c5e08c471ed239bc9b590111d16399c8134e8ba5d244e43ee8ea9233239bc7538e8b0a064e02a0acea9227256546518c831d4e33747b48a7d282a05fa89cc601227149c63009271237232f49c9849520063c7436b90811c4234f479a92392b6232f49c9849520063c7436b90811afe3b9c9429035203249c464692f92d063fb48d59285206a51b46e690c0a357537c8d54f35988e3cd465190109e6b34f43188e6f1e6a49c464688c1172a33747b493cb25ca02749b594f71d023a9c67f909f246146e686c91398e2e207c89c4d3da2ba48e4ad88ee7250a40d480c9271191a4be4b418cbd272612548018f1d0dae42047f6930d240a454ca6f915d17fa393c00692cb21fe104c91c95b1197a4e4c24a90031e3a1b5c8408d7f1dce36249429035203249c464692f91e323fb498692051782454c7a98d3703da0ea471491eb1a624a4c69c8d3b1a7a46e475b8ec125de3b628dcc393237148e68ae8cbd1c423f7c7ca9069241a56c49c9849520063c7436b90811afe3b9c79a9285206a40649388c8d25f25a0c4608fed261a48146bd8f69188632a491c95cb21063cd491c95b522ba32a4621927111822e5466e8cbd272612548018f1d0dae42047f6860119563a9c9248f4118e63c6c43b8cff29e556d681a8ca9188632f49c9849520063c7436b90811c4256c477392712d0623045ca8cdd250a40647b4880310ee4ddc95692b129ee320c7388cff20223f6c8398dcd2182513a841d0b318e63cf452b92491e1242143b7950b136e4fd47b3839314f6420cada8a5d211148e66548d7b188649c464688c1172a33747b493cb1cde18c491c4e21a2ba56c47738f3524e232344608b9519ba32f49c9849520063c7436b90811fda4c349028d7b1ed24f2c71095cb1cde311c3189017195248e280bd15d26163d44b3e95b1250a40d480c9271191a4be4b419473183a34dc6c383a9202e537a91cd2e500da4dac7d58cab24714b9697292e725d6463488d8e6b1cc6255c8ec55b1a2ba4a1481a901924e2323497c90332d0633749c9849520063da4300919f26323bc47ef95b11cde311c971915d24e240cc9c984952006467c7ef92f51956409a97ad15d195249c48199393092a400c8cf8fdf263256c43188c471cde33747b4936b25d6399cad352e3983a51cc69b8d810752347c00990ff25c649c446093cb0e2e207c97a924ca5c73dcc86c93fd25c653fc7a58e8d1e82328cae28ea71a094b8e8ae903524e240cc9c984952006467c7ef93192b62311c7378ef1250a406464692f92d0623045ca8cdd1ed21804a398d371b0230741d48fa11a3e3d2c87f8ca325c653fca7b8f4119a23a9c6829350991b1804303844d2273) (q (ReplayFast.packedGroup 6 0x4e4c24a90031e3a1b5c8408fed261a4814942901927964be43878c8d18fa475c63e9285206a406497c8cdd1a2e32a4899911d248e32ac670511da50a40d480c92f9191a1c3c66e93cb0dce4474b0e83d10241345e7b49271272612548018d172a1a4bb43f28f98a3af2f0460c8f990fca2e7c8a991d7188632a45508f3d10ee4acc956911d2c3a0f440904d17a2ba3da49389393092a400c2e482b31f325a7ca394c7da50a40d480c92f9191a1c3c66e860118fa345c7a08f1b1f224574300941521b24a1481a901925f2345c7a08ef31b9e46cc6238c7d0e1e3da49ac8eeb19ba4e4c24a9003256633847408ea519564ae49238f15085e31cc7ed8d8b26223bc498c88551f0a51ca7c8c6e707a2048268bd1b318fa32347538ce1223946ce8ae8f69272612548019285206a49c460c8f990c02505486c93591dd635f498e88552d5651b269dcd391a7646ca6c5c601282a43647b493591dd6362c6c1931d20ba00349958d171aa25194300941521b23da47758d831b164d6498e905d001a4cac6c48ec124e24e4c24a90032a1a4bb47cc8d371f224bc456596ac98fb1804a0a90d91ed24d647758ec1193631f498e8d891b162154210905d001a4cac68b944f1aa242246e791fd252634e4a924c7d994e3da49c984952006467c7788fdf1a25345e300941521b23da47758d8b22c5491e9238ea522ba1804a0a90d91ed23bac65e9393092a400c78e86d721023fb470f90271fbe467c6be8d8b1a2d3da681a8cdd250a40647b48c7d1946011c95d8c7d202a31f40238ca3190633747b48601188e53646828f1b19fe011c65191311e3633fc6239273008e328c6418601282a43649388cdd1ed239e473e93cf26d62ca49755131a7a244c4b32809d29ed34167a08ea71a0a33849b586e726764d4473e8cd125d553663008c7d008e53647538e791e823c6c6bd92b527a135ee0238ca319ba1b9c1e88924a9b3311c63e80471946320c66e8f692796341467086e70cbe249411883d119a25874a6c9156a02b45749398bc11de24e4c24a900324e230647cc967d1fbe32f478e86d721024054300941521b242946bf8ee71fda4c349028f691af6572c65195c10c02505486c90bd206a4a1442296ab28d95706ae094df1e12454c62181cb1e7a571cb5450158c02505486c90bd1dce35fc65e9393092a400c78e86d7250a40d47db90c5108a5aaca3652bba5f21c3c646865f0ee20274373937722624aec73c93d0a57745749388cdd197a4e4c24a90031e3a1b5c6418ca3008e338495d8bc11832310cb3e8f99269e40549768fdf1d3e3a4c77890f523ad4bae9758bf729ed49ce651901498fb4574300941521b249c481a8cbd272612548018f1d0dae4204942901918fa440c7a58bc11f2a41a49068f9924e6367c752903319c25acc6e88f4120b63dec3548ef7223a4be4829946c9b3f45749399393092a400c9388cbd1e963e548348f99241a3c7436b908120224c2c8818bc10c02505486c8c7d1b3e467c6c58d7f211e1804a0a90d9250a40d461d88452d5651b2847d089211e4ccc87e926b2b1a409a88ec6e719ba1c3c88e8cc50cbd5ace7378c47206a33747b48ea52d6640cc300941521b24a1480c90732112318c6e78f09225e311c7378f691d4a32549be92b0a25f4be4852853b14fe164c8975273a2ba4e4c24a900324e232f47a58f9520d23e6478e86d7210240449858f5122061804a0a90d9194e49cc8ae9393092a400c9388cbd1e963e548348f99241a3c7436b908120224c2c7a88601282a43646548ca728e6367c8cf9497211d49ce9398d9f233e42241128f67187549ce64d8ca924e539ee300941521b24294a7f5273ab2251caa0ad15d24e240d465e9393092a400c78e86d721023fb494290190fba50549398e7b193632a46538ca325d245fc81a8e7b194e50549399271197a4e4c24a9003250a4adc6898fdf1f2a467c8348f992c5a49e442a8fe528d945fe88190111e964c2c7ca919f1ea241a4a39920d1f32525cac8908f21fe3b948bf926b1106579497c94eb1c7d56462d49590a56f40d473d8ca71952326ca0a927324e24e4c24a9003250a4064a868ef125da3e6477187e524f24c7442a8fe5256e3f6a974d15d206a39ec6518ca9282a49cc6e79271197a4e4c24a90031e3a1b5c84092852032027497492b71fb643b477c8f2726fe457404e92e9227240d43ee9415256e0e24625809d25d240d4a0a92b721da3c9c89c87dd0712457c94290191fb639ec6478e8d1d2e3a8c74192c31fce4b3c78a92eaa59f45749618ea31d1a4b3a7f3d15d1946329c6548cbd272612548018f1d0dae42048088f4b2616467c7da8f5124d6594418194729d0745747518e8d1cf6329c654941524e649c465e9393092a400c78e86d721023fb49869205178230648a993f51d063bc2625d1991d5a49cc94290191fb63be473d8ca31952326c9388cbd272612548018f1d0dae42046258ecd1fce329c9c9849520063b8c8618d129fcf40447a5930b1f2a3d448349473241a3e642d495911ef61d743b58fe6989702749749035282a43b47938e7b194e44e43ee9271197a4e4c24a9003250a4064625905525f2392c6898fdf1f2a467c83494eb1b423e62725d15d1cf6328c6538ca9193650549399271197a4e4c24a90031e3a1b5c84090111e9630747ca919f20d2) (ReplayFast.packedGroup 6 0x4776a6f94729c77003471d91dca42f170c54e9216a07340e48e14cffa212197c67f8544a25b2094b55569fa1be5602aeed69927254836906940cabbf4e4c623842f245e399caef540da81a4f2caee8f112d3e44b490496ed182a41a4aed8f09194e4cd2a06d3cb2d3e5774788912d24125bb460a90692bb650349048c1520d25bb4896969f2ba63e8ca1455d3a2ba5a7c90495dd225a5bb460a90692ba63f3c9e58d5f00de34dc6c0893d23ce43fc35e8f112bb6568c7289581193e4cdcad28ddd1e6e0ea41c991fb0a7656ba6eed2f91bba33e44e390329f9f50f47ca8fdea81b329c99a4ddd844a37746ce93daabbb44b49048e6f2d3e5bb460a90692bb657746428c471d4b4e4c7528ca72819576e74895db1f9d3b5e7678ed6abbb5a7c90496ed182a41a489693c12bb940ce9dd9032abbb329caee8f691e161c44ac0804722ad57769c9893d1cde30446c082bf188e34dc7f5884d1f2a493c7ef8f092852479a819d033203150a644e943cabb7360474d8e992bb65604aeb826f285156969e595a4a25b482460a95dd22594a3e94795b32bc23f52aeed69f24125bb460a90692bba058c9c7958128a208947b390cd279a576aa28d451113a4f34aed55dda2ba574a9e6cf6919465002b4fd15d24125a7ca3993cd2bba30548348c80a79b457478492092d3e51cc60a9069279a44b425e90271f2a3f7a9e6d15d2412305483496ed279a42fc8ae92092d3e305483496ed279a3e546f08fdf03865a1c85b4de1a4e24e4c7728d7f223200349669473194230fc7378de11cf239f4749922f1f9e2fdc1a683e52166491477f96a49bc33da47129472a17f560485695d2abbb4e4c61f8e672476249c91753cda2ba4e4c9048c1520d23e547ef9240a41348247f693cd22ba4c34aee9205227e41a288ecffb223a3fec67c90bf2999447683f8dd32031498e85286311edd4e368ae8c572719331e8aa8ea9198d4d2e8aa910723323c9c7478fc2a46b45749c98c1922123a948138bc1188e39bc6098c111fda40449c694731a6e48d465f90d0a46b38746e68cdd194e4914642937d246a4d2c8ae82b3127a3b0478f870f20024034600942f24c63b247d0534ba7863c54b088c1b0fba4d2aa3bd15d204e3f7c9ba944928ee4044a398d851aca44729bacd9d26e931f69c98ca718fa1c3c6ef8de11782311c79b94fd189e345ca24908b196a399c91d8f09245e44246518c9b17823c542178e1d20f20f4460d8fb11dda58447978da92c3237dc26d889d1a6e08948f34cb5a9fa328c64d8c7d1aca4044ad34d1799e6345a6b2d15d1fda4e346b24c4f983240d4a7e8f07194e326c63e870f19ba37446e98bc1188e3cdc7a2901d280e32c462b8c5d272e313c65a914d221a478c78a842f001e3c241368e1d24fa49fc76193452bfe44249ac8f271e0e328c64d8c7d0e1e377c6f18f371782303c3798ee518361f7440d8fb1268633446668e092ca23b947778d0d153a343c8019025201e3af479195fb284a4de42314d0f9fbe2f0460a8f1d0dae374c68790811f2a3fb48089069271a1c447cc94732d6e34dc68d5651a022594489e55ffa7563594a2c54fda06a45746538ca3193631f43878dd11ba63cdca7e870f19f233ccaff8ca71946326c63e8dd30de6512488e939322ba3fb49868bc1188e54ac733923b1f2e49b49358f0928e64c2c69b8fb2abff44cc60d54fd9e8a4074a038cb118ae313c886911d1e12032ca7e942328e63fcc69b95fea23b4e4c8ae94491fda2f0465e902728464e347ef90112a3251cc7ca8711127a0acc69b90df2dd646027d9cfa1202136a68ae8fed1b523ecc6fc4d659aca51ca63ecf37158631f2899d1091bf9345e8848cf90de637f460d4f43a72630fc5b58e671e85475e9e585cd275931f68848cdd195252046628120991b44243ee9480a91732dca655687a4e24e4c62394732d0e522a8e1cefd238542fe6eb9018a2ef49c465481cb18e54226b109392a4b33bd441293d8a25735fc8954d69966235a43bc4ce1a2122e5465b93031c5a11349dd946d206736ac80e54b5a2124034716844d2969570e8ae8fed1eea4024ae14eb1a2f20c248534ea7a9a64caaa0fd155203a3cbc8838717103e36ae6d58f449b3337346ce885526223be4a7c5619a2ba32a46519618a0ef003461d81c320ee48a27f7d15d1fdd32d660c8cb49c73250c71c4cd9a72633644248d989cf73bcc16091909a272f04b3e90812021543677991929f5334dc49e83a9200145562119392a213280c9c95035961a4e4a942c753272545e61969392983314949c950a582024e4a9e5cb8b27254d663e893929ed3060c9c9541585264e4a938c8872727180465e9393092a400c66e9271282a43647b493592796429460c9179250a40d4a3693cb0c02505486c859322123da49ac9154a2f33e648bc8fa92a1a41a47ca8fdf280a35f4689905d1cf644246568f41283e44b47538eb10a1240cc670925898334574300941521b24f2c7b493591dd649c49c9849520064a1481a8c191f32164c844915d27261254801927118323e649e58f6922ee39ea844d089217e45749c98495200649c460c8f990c02505486c8f6926b24a1481a915528d942fe42990bea2131804a0a90d9279642947b493591dd64a1481a8853221246428aacdcd1dea45529e5d15d1ed249c481a8cdd197a))) (q (q (ReplayFast.packedGroup 6 0x32c46598caf2cc25a5c8218bc127ee424c6c38f01172a362477394c5201a4ea461d91c2a753458c7848ff927513e162269032a50b400c88b900f003e03840c99284a7c317f49f04f039a1a342c7718f031f0a40ec90e5189a0863b9c6578cb11b0e3c048b194df1e124ea48068b330bfa4622821c77d0de63dc2b4bd0031182306c4c793e1201a445c807801f01c24a129f0c77b29f6444261dcdcd2b5d53167738bc11b0e3624a6f91c31b9a56ba849d38b2ac6424c77394c521263b9c9c58d87172a362467c93c129163874ad78c3aa98b386c77994c518e240cc5ca83d11c595316806853b298a537a849c8c1172a306c6fe898f2202249c88d5563a6ea501c460929b29a6403460d95591bf93e369ba914d280e3e34a698c9718353e369ba8b95118245347c69563229a4e2c9ba94071b0e3624772909327c2424c1818ee5229a4e2c4608d87172a36249ba8c97226659fc6f28ce92a8a5a5c0068df3201a43fc77e8d3707524f9482153e19836534c6f295af2385558ea8c914d11822e54ab18f0902c607b49ff900d2b6633e49e0844d0f6a4f84a458e1d2de63df47478ff31e4e2f6c70755639dce453469b938b1b0e36248b1800d108a43fcab18ee71b0e458c00692cd21fe4dd45ca88c1229a31c469b938b1b1233e4a4593c11c3a56bc68f893d0bda0ea48f3900d1a4611346b48f3118fd558e70d95630dca347ca9095af1d12336470e4f8d983644cc6748ea9103e44048068fb11e5207b41d48ccd220e46647938e8d23623e34a6f55b398e22e5481983d11c594f067579048ab5f3bd46f95093a6ea4534a038d0b1a1a22748498c971bca2114af79260a12734346858c1b29a63794422909324c147eeb3e8bc12112409a64bd375280e4a6c806870f2ab244ca9b7cc9726dd4b666c38c851dce3624869800d1a6e4b626eed3dd03963cf261ad30b1ea251cc69b8c34ab4b328ca004c9fa3021b5a73dd05d10a63f1c9ba8e7a9b4b0e4c9ba95d910aa41747e3950110a639ee73d922b23823bd48e14e0f8efa383a80dc6f31b4a406aad1c7b527c141367358ead1f01339677e8ce4aa9f10bcaa750d1804e4342656c7111afa3434685929b209a32b26afce1d2c22306a7e7ce1520653e8e2e48bc1182a460436b90811fda2a74623922f1cc6399ca11520397822a749178e631cce508a8bcd08d29a9507690c96b124bd3ad65e08071228e3ad29e5d3f51bf232a462181cb22ee3cf43b79248a60308fc4e390329ed33da498050e5a82a4392884d5cf272552068849480ab2b3da4aca536da7964db2a7bd10929ed40d681a941ca75b4f2c9d6524fa49e4e4a706d3cb1c1930768ae8c1c987b4f2c61e5697a2125a5a7a9d15d1ea556e6adc9392a9bb53749c956bdad7a4e4aa95d52b272538b68848e2ca7a33da49e85063a4e2418a6fed1091bf9349e8ae8d26a85f4574a17523fa2ba48fa920d39322ba4902830d15d20c135ce8ae8d729f9b45747e65183a3064832951d15d2545440e8ae9102a01345748045101a2024e4ab5fcf692d7d3c968ae8f249c3f457470f5027a2ba409a924d15d24913e5e8ae8f9698c74f2c6314ebf9d7e4e4a9fad15d27e95396a729392aa8b55149c953a5a2f24e92a9bd1792a6d553eaa79392a7d34fa49c953f1a7e24e4ab25d1092c953ace75993929aa732ec6a950ed9ed25652b10d62127255ade8ae96b6add74574b755155a2aa43b2aa0d1792a8151d68849474a8ff4574a3f53d5a2124f52ae2cf692b8941268249392ad335a649c94ff9a82a42947fc5501a2ba5402b79d1092de559c68ae9670ab3f567c9c9520ba2ba482a877d0ef2725585ea0a9616a1ab457486a5661a2ba59829ffd15d27fd5a26b449392aaf34f2cabc55bbab764e4a86bcf6921ad5486a909392a39b47349c95519aa324e4aa2fd41528bd557eaaf9392a8c74574a315559aab24e4aa60d4c1272551e6a3c9392a81b55149c9544ba2ba512aa33cf6928cd50067b49400aa275054a895485a90a4e4aa51d4a3272548be9179392a7cf4f9c9c9536fa6de4e4a9f7d3ef27254f869f09392a47748ec9c95057a0ae5032821d04324193dee7bd920c9c2b4f2c70a5389a2ba4e2285bd15d216d489e8ae9226a4cf457493352dba2ba4b6a6d6d15d1b5948568ae92149d6b457475a5085a10a4832704cf992819497e8ae925ea0534574814530ba2ba4c2a986d15d26194f0e8ae940ea8474574a114c1998324f0a8b3d15522cd49469289392a48b49149c94c73a4e231ca665cf69199538967b48e24a2bf45548af50f1a21243c288fcf69223d455e7b49156a29b30648a65079a21241e2853d179214d4d669ac8e08a50b4a149015201a50a48028fad41523e94d467b49350a69f3da49a75341a7964d0299fd3cb267d4cf69e5933ca6773da499d53399ed24ce28e3d415238d47168aa91c4a66f4f2c99b54299832174271ad3591c69441e8aa9106a33345548cc5195a6b24652720d0351c814116a0a9044a31340d48c45111a06a44427c0d1791f013cfe8bc8f3ea197429486550dda14a43728c6d0a52319574e8848120a66b442432f4f7da06a3df2886d03522193cf69388f3c9edf42947b7511ba14a446a7d8d1091f61576e8848924a0d344242a24e55a4e23952859d27121653eae9388faaaddb372c8e15209a71a31828e1ccb71c39) (ReplayFast.packedGroup 6 0x30747a5939cad6f3b0460095cd2d6d3d2e985967d1e96331cb3e855b1b0a0acc5e087112a3234dc70496eb1eb23b24b6d4cc7a35a49aa7a5d67d17824904b3e8bc12b4e403424a8f4b21124f9c7048a6b1ef53d2eb3e8bc12b4e3114733922f124e417c784923aabaf35f48d695d6a99312f48134c1dacfa2f04ad38c451cce3074a648f4b2616331cb3e8bc12b4e399ca64967d17824e5c87793e71c121eec5358f7b092a4dd46a99406998f56949354f4b9e96467c9178cc72cfa2f0475f95a6998f403424a93e7124e3dec91d943d25f240347938a6b02d606d4704911d2306331c23380e1206607548834f198e1e53ec677ccdd26695326b3e8bc12b4e53248448e08a993481c902939d2992307489f8f1d0b5259f436f855b1782569c7338c45261648bc217892724763c24b2180131c9e3814935943d2a56437c9ed8f4d2b0241ec6a954c9a6163d44b3e9473299249ac0cf8c1d240e48149ce95a72cfa2f049858f5128e63d0c6778f19188a44fc78e90191e3e3cf478484bd241638cc86f95df07ae56047a6930324b2354a80cd207240a59f45e095a726163d44a398c1d227e3c747a192f927b6367480c969920f64f847fd54c9ab4e59f4b448bc0ad3338947a59699233d30769039205227e3c749858c1d21be5604a649207240a59f45e0939d2b4e399c89f8f1d183a437cac090ef1c1250a4622930b1ea2067c531896b2d9e26a40de90ff203e49747ae90611f9651cc67793e7245e56ec7bd8f1527c212548d1910f18355326ad2926a983b4e74ad394292cfa2f049858f51183a569ca14930b1ea259f45e094c92b4e59f4b108bc0a9933824a6485932cfa2f04ad38e67188a343468593970ab61b7c69b858b2c863eec6b9884d1802004c9468f5d1c9e3f2c702943d247651e47948f7b23621254aa88d28a9935774a394c1dad3251cc60e94c92c423822a64cd372cfa156c5e095a71cce31146868d0b26164e5c36f96431f7621346008013251a3d747278fcb2d9e49aca1e923b28f2528c1188f7b092a44cc60d5699acfa2f04b4c95a6a85359f45e08a7f21123822677cca5194233ba9fbc0232065319660d91011c3534a69ba9406a33b16a444e919d135243fc80f8d292c8533be8cf8f4aa64f375c99396e49e3359f45e085c32481484e6c086df0b52484cac84edb9cc63a7c8e353e19d423a74b4f53a5a01a4e9481253c1937a18ec8c89193125e421a87dd0fb2621435e8fd90d71d1a3b8c9e093e121ae3b9c60d8edb18e22e5478c8cbd210244f436b85031e3a400c677902ea78357148084cef803e1dec8078cef201940be88391552ac7207c81950d79afe435c9ba93e1280e40746388b9511824e2cab18631205e4f048178c6527ee4f8486b88c11f5651cca8c9563271635fc67d8ceb291644cc60d9429299256cc80653c1a0663d149e0944f1c3a52d46c488451d8647f463295af1a1a4982a5acc1b103e3ec4667911aa6fb32b47f9513b9a764982a64d17d299140be9fb93e121ae23047d594732a32558c9c58d7f205e33ec675948b2266306ca14932b038644ecad9926d22fa4032817d0d7172a2304318902f26ea2e549f090d7118218c46389033280e40747a293c126fa328cab1944f001a41744228e1d27ee3eaca398f512a324e2c6bf8d89081a207ca5a8c1b2b5e3ce47f9930d205249b42c090b8a05f3ec4667911aa8533bcc5ca884526e614ec80683d11c594df66238cdd1cde30449ba94f7266a40fc3fc8cfd26fa50a41cd902e9f57311c4608cdd1cde304c6089375280e40745ca8ca91f56422467f92371e8a4e0c81f550ba61a481460993b9226f37e46a18d41226d4ee67d590891c3d435e86b93e127ee2e549dc8cb71c3a35fc86b8bc126ea4f84a0393f71b12534c77a8dcd1be6542c7538f09038637e465483e320c54ee660d88c11bfa207caaf9481278651ca86bccb71c3a4dd47f690810dae37349f08d7f197a3c745e09407203a2e546c48cdd1182558c86b937527c2558c4608cdd1c3a3fb484086d71b9a58bc9dc8d7f197a3c748018bc1280e40749fb8b951b125184a2793eb2656522c7a2913d038641e467f83d10e5a306c6548e2d1f6251cc8068d01222e2b9ca7f900f29923ad40c981d11086480286bd0251dfa37cca27948b1e8a1dac83c8cff26c6306c651937b17b63fcaa30d3752b5e38eca7c53b9a6ea4f846bf8cbd1fda420436b8f1d1782362465b8e1d2c5e3734ab1950b1be656bc71d8efd29f240929f0d3f727c24ee4784896529ae51cc65483e320c54ee69dc8ee51dc645349c4946121ae3fca9dcd3e1277245345e0534fa7124d3c7f953b9a752542c0068f53277235fc6598cb12a1630ec65f91c29877362470e8c3b250a306a9d4c5db09923dc2831cc431e794f869f0900c9e735404b3d53e1a6ea32c465793e10bfa4fdc5ca8cbd229a3ce4831914d17824ea4a6b8ee720ed418ea398c43290232a483190b313aa30bc86553f7a7ee59846588caf231232f49fb9661271a3fb484086d71e3a32bc6598cb11f1a3ce4b4b90432989462680693e1231200347c68bc127533d4ca6b53e1a7c2306ab30cc7126ea2e544608f8d2cc23a347738c1b1bfa3aa440f93a923315986b30800d1782558c6c3916302c6424c038914724314ea66668c7eacc32f048498eb4a7ef3e345e093f72126)) (q (ReplayFast.packedGroup 6 0x249c6e690611abe447477394d31dea458c006884521fe4c5468f91030dca4b7a881cee71c36522c8878f2f197a38248c086d72102344c88190112876326cb0c90d31a6e003487f8d1f101e0ea4713900d089a4f52a1dce6f26ea386c66d948b28763b0c6d78c47207e311c9858f511bba4b64a3951eda61659f45e091ed24d6398c6238c1d245d3e163038f849ae31f748998fb11d52481e6669198983b59f45e09397183a400c24a8f15085e2fdc4938e1d1b9a481c6be90611abd481e90392052cfa2f049858d71227e47b493595192302311c9cb8e6f1822560486f943d1d36493aac0d30b23da49acad29580a3db3074801849523da40349858f512cfa4e5c6389537223a35dc60e9003092a47b4806939718e21c3ca9b911d287635c49039205227e47ec8c08f2f17b647a26bbcd7719ba400c24a93972876373477a8c7126ea501cb3e957f1ec64d949878f37010a40942c791b529c631f481983d12c954d96abf9003092a4e5ca1d8dcd1dea59f47b18007261e4b241df902526ca46d470d4d77a8e63d2c8134f639a6e22747b1893d1b02479a8dac44d29c954de60e9003092a4e5ca1d91ed201a4dd4b3e8bc119d254dc70d9025236a3cbc6bb51b5983a59f45e09003092a47b48069537204a3af49cb8c7126ea33a48198389159e457c8838f271036403c5cc91b5183a400c24a91ed201a206c8078f272cfa2f04a9b90251d7a4e5ca1d937519d2386c77c930b1ea238147748e8d183a400c24a91ed201a4e5c638937519d240cc5678d71240e481489f91fb2302475c712969e9c0b51cc3b580852bf615b47fb8e05273946d68da8c1d2cfa2f04801849523da4034a9b90251d7a4e5c9ba8ce91c3650ec0de8f5d237946d68da8f092982409a6bbcebd1df21dac9bd8d77066a29340da9038a37b3be43b58085237947b66b89207240a44fc8fd9181272e3074801849518e24c2c7a891ed28e644ec7468ee91dda447471294c8a2774c2c7a891ed28e632a489d930b1ea247b4a398c1d200612549cb8c7119525adcb3e8cdd0396520467f9033103e369488e513bad6e4c2c7a891ed28e6072c89d54c9ab02437c65294c9275a38549fb55eb9cce48bab5bcc1d200612549ba9397280e31c4903920526163d448f694732d6e35c489f91fb230259f45e08c471a1632a40e58047238657ac54e8f3d2b02532486f56b79e6e554488e87dd290147b69cb8c1d200612546389375280e59f466e91ed1e6e554488e87dd2d6e34dc118910120660f448aa95db1e4e4e7464d8e50a3db30748018495272e31c465b8e1d19e259f444e8d0b2bd60ea4b5b8a3f1c4e0d848f68c0121fe1af46388dcd0462534470d948b22022974a46911cad6f35c49039205227e47ec8c096b723d344ec6538ca32d3d44ee66e8d71240e481489f91fb230230748018495272e31c4a7b933519fe3344819823f21be4d44ac055eb9e5e1f7488e8eed1dea0e4c8c880070c7657ac7fb913aa16f3bec70d4d71983a400c24a8d712385407e801849512d629ac80695372049337e66f8eaf0f6a494281ad37519d2029c8198acf20694e9680184951e4e164c35493a49ae330746b8901f216d55fe137939ca03f400c24a8cf1201a59f47848bc1204e490673394c0a16f35c460e9003092a4c2c7a8967d178251cc85b8c512b4d42de81390b72482298c7a54d71a72e3074801849518e24c2c7a8967d273a569c6b890ff203e55fca398f4b23d2509c0de83d7033e25ac92e8f5d1c061d7492c8fcb2342447481288e920c344046fe51a1a342053c0618e269c0759f460e9003092a29fc7a5557f8dbe156cb214d71ab4e4e7460e9003092a4c2c7a8967d135235c44d4939d2cfa2f04abf96cf24824e5c60e9003092a31c49ce957f1c0644745268335135259f436f80fd20c2004c81b91231e5e3f2caa29024a2474e74abf80fd20c2004c81b967d0dbe293419a8bc12b4e399c60e9003092a4e5c3ae8fe51f96448c70d90251e4e0c2400790a69ae330048f48f4b28e61b7c2ad85a923d947a69ce967d2d9e509c36f855b01fa47b68f68d7123d1509eb3e92411781380e41296aaaaff4c2c7a8967d183a400c24a95a71e9651cc4d4900d0dbe4e742d49061044a569c9ce939720061254638967d17824c2ca95925924d644742e18e332a6e55fa7a5d00d1e862f02aa2d39718e24c2cb3e954520661c5c8aa9167146249acb67900c9d573aacaa74c1d983a3d2c9858e03284e49acac8930b183a3d2c70194271e0e49aaac8d5911c11509e97c930b1ea259f45e095d728e63d0cad34e03983a59f49cb8f4b18e212549858f511782380c704939d284e380cac88e08a84f49acaeb85c314c651cca1391091d7a3dea701cc1d261659f49ce8f0724d625ac7014f07acfa30748d68bc11e0e49027a5cc1d261659f47a590572cfa2f04a0f967d17823c1c9208c1d235a59f2a0fd5191c11415e935905712d64e74531905ea0af59f45e0930b1ea25adca398c3f153a3ba49cb8e092212576442a905d273a569c4d485c314c6399cae48e331dae48bc7bd90571e4e0e4c1e58f15092a44748079375280e38740708dcd283e4c42b5bd5d72cf95646b3e9519178146b649e8f589e973d2c60e939d2cfa2f049858f512b4e3d0ca959473235a49aa7acc7111a6e3d6476482b30e2235f4b5b95909e97) (ReplayFast.packedGroup 6 0x4034b3f920924d63ba486b950b11821ccc4cb8dfd1a6e0ea440f90eb1ae20b8c89555c5a0223a84ae2526ba61a388c936926b18a23dd4814567f986a306c7f6967f1c72334c00f854b229a54646098467261a435c66e88c120c237f47d58f2919fa557c6be9435266a35c46538e8d233e5914801902510aa403c77e808518ce3d74afd4cd3a29a31c423388c1205e334c9314c5b8c62306c233877b09c2463262acc5518b6492286ec98f219614c486e4e399fda4e2460d8467118241846fe892719fa3ec4667911a9dc3205c9b48ee1100a3b1c71c512b986a3a7474b908b1f694dce5ed8eeb1dea37346e894ff29a24f0482e946aa1933bac6598caf24123cfca018f271cf5501e11f8cdb2bb54fee29d900c9b732fdc8345321a63a36e4990521d9a164872761cec31ece21146d7936723fa4876686921ca6cf36c49b34e85a40a3a1424a9003254934ce60a8f5726193a167428d3327f6481462b8cbd26ea501c9868fed289242044b286d71e3a400c8648c1b26e6522c4d68581225600342098f671ea62f0426d90b92c564884937900f1e0a348411d8edb26f944ae62b937329164dd4a0393fb1a663a14902930d1fda512494d912aa6e7315c9fd8d331d0a48149868fed2892420436b90c926ea501c94d8d7f26e6517465e8f1d1e4e3744b76929b26ea3bec81290cf12d6526a867ccbd21ae4602a2ec84527894dce902930d1d0a3fb4a248c5727f634cc84086d726ea501c6bf96ed253632f480d937328ba48149868e851fda51249fd8d331afe2594867545da1ae46029b9cecf0a764dca80dc845278943264b29375280e4a6c65e8ee721ae460488785932192522c7798d7f2035432677390c917fa4234802919128ba3bd49134e85a40a3a148018495261a3fb484086d726ea315ca038cbd1a664fec6a08f4929161cd42c094a324de298cb79918114fe25ac67596cf1fee16948db955118c933ae7429003092a4dd462b94071a823d24a51926f1a6648149868fed21021b5c65e96f3230225ac53f93fb14c6522c2c087351ea61af48db91012aa2306aa51cb2729455bce7429003092a4dd462b94071a823d2439a8d3327f6481411f96f319d644047684d41a40a3a148018495261a3fb484086d726ea315ca03901d197a4fec6a08d431ba23d146248e85200612549ba8c57280e40746e88f451a6614ec902930d1fda420436b8cbd27f63224643924f24de298cb3e8e85200612549ba8c57280e40746e88f45190e493c9378d33191248149868fed21021b5c65e93fb23f64fec6998e85200612549ba8c57280e40746e88f45190e493c9379205261a3fb484086d7197a58848c08c8719124dd4a03901d1ba23d1429d96ed19f23cb453196cf12d606f482f95f11fe6075461e8d0728e947ee7a98a4d0d7a47ec531853b14fe25ac8d88ddf1f263b22b3ecbc11ea626a435e967d230229fc4b591af23623564aa88e3318362e7c8768ff2989331247378c931916320c7388bc11fe658bc70e92151df236b48fd4c4998923a928fdd1812cfb2e544608cfe9d934f9c812524f9d362c9c70a4e85a40a4a9665e8f1d0dae42047f6930c9da3298c9ba940718364c3480e83931fe63d1482f8f531da134ce69992a5092a403462b82b718aa3124a608e851cfa493a952d205261a3fb484086d7200632f478e501f9afe3b8c56396089a6734cca2490810dae4fec65e8f1d2006125480690d72a5646049378fcd1782067c85a87bb203e306a699d2051fda4c327abcf571fd936b69ba90d127b236b2697cd2f1a663b047e392a51d9258228d2cfef28e553866988d2f29c134ee69d921ca07b2e7cb01903d23494c8e991931ca45b573496d55259b1254949164c359fbe4c2a7abd04f21013d468128e08a06b047c81a530bab4e4c2c7a88f5728e630d424a90032cfa2f048fd96891c1249ac9ce91ed219a2ff4727930b1ea23d5ca39967d1782569c7a18c3f186a067cb6790b525f23c9c3dd8bb1223a460c3ee80e1205d43f688e907f0bb64be261fd30b1ea23d5ca398ca92cfa2f0461f91ed21fa37749354f57a3da3d5c0b1939c9eaf59f47ab86df1782569c62291ed273a070c98595ef24d624f46c38c35092a362469b9643109a3004009822521fe4a3481b8f6722163db479b8ecb1d9a3b3c77395cd27ba3d745e08c451cc63f2c19c96a31e52378c91d9269013633ea9eecf7b22c64f7404d959ea2c7176c264926899f733ec8b14f57acfa2f0498595ef24d630d424a90032a3238229eed2f9223a1f748b35163a5f244748809032abdf59f444e91ed2bde4e7261ad30b186a49ac8b1930b1ea251cc654967d178230fc9ee81cb1e7930d69858f512cfa2f0461a91ed1eae40346c38f0126ea4e5ca038cf12652070c9ce4c35a8e630fc6548ddc9eaf54acad35329a6163d44a3991ed25360ea49948f571869458eb3e91ed113a57bc9ce53dda72e31c49ba940723da59f45e08e6f26163d446238cdd27ba49ac772916328e632a40e595eb1e2a10bc49390b31c3a41848138dcd223a32ac7a5839329a63bd492292af1e5e53dc3fc9058abd759f45e08c472bd6409a8b1d30b27ba49acb3e889d23da57bc9ce4d5f97ee249c83053dd9e124c2c7a893dd28e659f45e08e63188e48bcb3e8bc1085e569470e8f1523da361c8fd939718e24dd4a038d3717ee)))) (q (q (q (ReplayFast.packedGroup 6 0x4b468395db18e2333490491991fda3ab48409025209d39ee0968d06a46b409494d8e1a9feb3bac70e8ce5240e40346088cf6a40f3374903515f9c3a457c7fa915f19ca390c74e8f0d1c3a571465e8f2f004e460436b812d210252047068d7d1a0e48d462b8c709feb306c5ed8ff52809481e38789312c96331499a4ff59c3a3f1c7fa4e439d3a38746088cdd0fba04b466c95db267e583478f8ccd1e1240346e6934d220e196443e8e42a2bf339470e95c522be3cbc5ed8027183638240968e9d204a3374aed8ead240d457e5e08c4719ca33748af8ce51c3a39ec64b8bc11c3a58bc60895c5197a36cc7049181204a1b5c007929b21023fb46be93732192386a8afcc1b0fba04b466c95db17ee33348af922e9cf73bac5e08c472b8a32f4498823f138e40348198db318e238248c08caf204a1b5c0078e7b210230647d68fed039636149c694729b673bd46d94e7b9dea373460888551cf643ec7938e1b19663cfa94dc23f29c93e0e3b78e1e99cb30d464d8f0d1c3a3e54ae29375197a329c654919f21be422ca248dcd2302304c7f68027261a48146128fc310aa33947f2902529f2315ca3b92089f8730d470e8c13261a48146128c1b0fba1d740138dcd28d633b47da9209226e140c63887e50b5240bc98e8f271d9e3f0a612c75d004e373477596ab2c2221546124c11986a4c2c7ca95c5197a32c48218c111f06387464d8ca71952516486f908b28922f6c7758dcd2302304c7f696ab0eba4c3442a9611240a30927c1ccb11e6e3e0c64b4c25a63a1f9489b50439962534c8218d28982332fc8e152499f2a30d264fcc9f26ea12548018cbd1e39327e36b90809843314c80184952b8a308464f8c1298a7304c36b8c211e39304e62c90811fd9316662c8c1318a64922742ce851c99307e6da86d7183e45cc80184952b8a4602708ce1118222f04612925e9b6b31548408feca2e745cc8ae8db498ab304462a4c97a01a5834662964a99634c2c79b95c5197a306c3ee8cb11e3a382436b90811fda325c904938d19ba5204a3991ad20223a84651915728eb3344a3a4c97986a31c46588c1b0fba3cdc6838c97233d32c660d87dd1e6e571465e8cb118e2337494d9181192e33a49858c351e6e1f746388d0728923fb4986920521165204a2c90d122661c4417191c3201244ac7da8dcd0eba44dc28185a90fca4d2a899d30b28b2434464d8f370fba31c46af93f11c3a37343ae91330462440470d90331bbe3f948aa8389262a4c3c9ec8edd10aa3c9c5268d2f22563efc676921523321f9469f8ead22ba40946548ca7263251ca899d3f11c3a3cdc8998d71281a44ac8128efd1db933a699a95db046244041e89032a53730d479b87dd18e2341c6948f9525364dd4674870f22654a6e86f929b2019341e66e8ca7187a3364aed82311a0e44048194cb1983632c48068c352752317462b87dd1e6e57147ca8cbd19ba52047c087dd1e6e52049d48c5714fe484c78694d7194e51249d594771fda3182a6bd21321a21f7479b948119ba315c72693352bb62fdc51593f11c3a33346e6875d22be535c3ae8dcd21a23c34a3b85c91d3a4d2aa6bd2091fda512474e934b0fca48bca3994bb29ad3e068c086d721be42046538fed2bb648249c694731b02334488f9234a4274c2c3ee8f3729023374a2c93352bb62fdc51f93f11c4e38746668cd10eba441c88f8f271fe648249c6814f242651ca658ccaf18ae32c460d87dd1e6e571465e8f81204a5204387960d19b244448868c8f1936328c79380a71e1230646b28f152102512436b918118ce32bc79b8cb10e1e444405387dd2c1a328ca408c9b1aca317466c8cf318ae44348f1826d24fe4d14a248fb129263e048128ee3196e4f546688e1d1c4e3bf473b913c98cf3fcc9869209271a4f1c63394731dca467273bc503233239dc71a560d99ba1c3c99a4edd9dba009c6be82e32c1a5822a49cf370fba3e048128e8d1d3a3a8c74b8ea1292632fc8e154939c3a4f5477e8e27290244f66578cb11e6e3374387910d1f624cd47848f3119363594a24913d1b123734a4982d3001a37cc96682d907ca35a26b2d30b18ae3fb480892091aca4f1a8c3c2e3230d3e066578cb31d5a28c47c08e7d238940d681a952b1c3d4e2e1a482b7246a387a9a6cefd2699571698595c52716435ca248b9519ba2304a2c8cff266a08fc8198c71229a4d3c9c48e991fe54e2e8e188c12716306c23395c521ae512466cccdd194e04b499a538b997a571484086d71e3a435c7758bdb28922e5466e88c1194e41a499a8ccf1e6e24c48068cf7204a2bfc88d4f97a1f6532aae2d5c51e4e3e5c7f6930d240a2f048048c552b96263c5ca88c1219557169858c351f2e3fb498692051782402462a95cb271231c44c795c526ea470c77a8d29203a4e2c86b95b920223bac5ed8b9519ba230466c8f3718fe4cd41e88ca720663d148cf94e5238133665ed8eeb1dea4abc78a911aaa274c349028bc120123154ae5952b2492047ca894f979f2e58bc66c8e892a413e5e9858c35229a31c4ae295192b723e5c80890d723862f6c9318f371f0a40349b98cf71c3608fc8cf93e72049498e61a8ef5229a34a480e8c71172a230466e90d71f624cd41e88ccf194e40cc7a29263233e539479391c1a04a47049bd8852ab8b4c2c60d95c51c72546460d8fed18b6) (ReplayFast.packedGroup 6 0x460436b90811a522f046da8c1321023fb498692052b964fd46098db521023fb498692052b963b9c8218f512b8a39946bf90e5138630c48019117201d30c6704910f255e470a872ce9f1dce410c8e390e51862001ca338f2f2dd94fd69358cb727e934a67f69025261a4814ae58cb71c3a4fd467b883324d63cbca33508ba1be512484591811fda36d4609930d2712481469495cb2aa232dc8878e1d255e20cc7468ca326714fd670e8dcd10664fd464d804726a14fd67738d892b5e45f27a8d30b1ae2571465e8f27072626842c98f51183e3084704918120061b5c80790811fda4044986920527ea57149f38f50a7eb4fd4ae58e9f1cca210c8e34f5190d2164c7a851d78a82475a608d30b1ae2571465e8c111e5e443c8c086d7210245448084c11a61633746088f131ae25164ae28cbd19ca1b5c78e918122be3c7c985915f2b8a32f467286d7230230447898d7128b2011c7f98cc3196e38746e6875d255e3bd46d9930f1d1a3bb4951933f1c1a49049ff4f1fac1a4cd48068f1f147e389c8e185931ae24abcb558db320f63a347768c0116c23aec99f8d371e124f9262ad30b1ae23fcc62c8c551e2651646238ea526ee4e0c7338c471c1a39f49184e67a46e399c9184cc3a6163c4c6b89459240e40328afd5c5197a339436b91811ae224c4980900d18e2457c02384411fe630649048cc31c85457eae28cbd19ca1b5c8c08931260231c46b8900d22a23fcc9048cb71c8736cc70e4ce5a61635c48409011008e45426b8cc351f2a571465e8d7119ca460486f8e43186a35c47ca95c5197a33948c090df0dae42047f6915f241231c49808f2f2996341c60d4e43996e390a8afcc351ae23e54ae28cbd19ca460486f915f197e470a868cf3d23af12f470f4ce599ca475c60d90d11ae21f747218cd917ee4fc2672cd7128923fb46be90d119ca3f1c6769209238632fc84591d718361f747e181cb2902207c6fe4ce5986a470c3ae8dcd1ae235f48cf8ce523ae4fbc53f90d10a224c3c82890b11d9e4094793896b263a44a46cc4ce58fca2e7c2e48d71238632fc6728e1128923fb47c1926a9c2332fc8688d711c85475e60893ef21a23bac95791c29f2f2a844099062a7df30d48068d711f2a571465e93ef1e5e4344a658f96a7df30448068d71197a4fbc42a905d10a6475c7088f1d1e1a51247f68cc529f63e1477596ab2dda31c470e93a5271133166b8900d0e1e33146728cbf2385331666e964b198a4cd2786cd711c8632fc8e14e11986a4fbc806870f10aa38446b88f950dae437c8408f0d1c86329c7f691532c1a39c466f8c430b9a330c7528c6318324e0c92651d7986a40346b88f952b8a32f48c090df1e1a454c2e68c352b8a32f48c086d721023fb46b88f9521be382480693ef0e1e41744298c1122a632948eb933f18363a3473e8e9b2dda5304a118f2702d652fc7be4f0d926240328a9cc3522a630d436b90811fda35c47ca90df201a35f43878f0d1e024e2c4988e43194e500cb068c63198640cc60c8c70a2a71b5c8408fed261a48146b88f9521be4034a3991531d7e4f0a9f7cc351afa40346b88f0d1f2a571465e946b27de3c049ef95111e4a460436b90df21023ed47f6938b1d224824a958d291c3e552c9a053efa7de3fb46b89449238632fc72153ef986a51ac6be900d1ae23e54ae28cbd27de4c349028c591afa40346b88ced1fea44dc6218aa1158632dc6728f3ca7df460436b90df1f6a3a449f78bc10e22457c6238fbf085e480a9f7d30d240a316489b9209194a17349f78fcf18e14d0612493409e4b54449ef8d371afa35c43f285a9263a3efc7928ecf158e36b4112856323e238a260ccc19188e4e227cbd18118361c3c66c90deaddb464477a91c29cd3518c4228e68a8073abcad14f8398b24c349028f829ae335c4a658ee31b06410c6c48ec12a5e500c8218d8926ea215482e800d20ee4bc493496ed1de64d6aa01d44d2806470c65f8ef51b9a56bc9788f9727814d6e8fe935b24c1532e5ed91c29ae335c465f91c29ae3387460d8ee31b06410cae29375197a35c436b8f1d230243443ae94cb1ee258b486a8855001a3f94a279268a997387460d904326ea34a480e94cb1ba2513ca7c800d26f64092a65ce1d1b9a532c7a28ef920f24c549b1870f27f535c660d8d711c3a306cae28fa321023fb49c68f0328e631745e08c470e22306c7718d832086362465487dd19ba072c6468c1920d253ec6148f31201a5b1c71f8f0920ba4b34a6a8fad2d623b0ab63d2712d8d3e8e6948d5f1f4632b49b9900c9ae342047f69209261a48146098e1d2c5e3b8c6c190431b1235c4118870f0396440480691371c3638eca6f4d71986a42047f692091a52407470e8ee31b06410c6c48dfd20f2207c7a28d71289e3a5c9b3952f1f693dc66e68ee31b063dc482e937b1ea6580c6e390249ee30504006932b289e070c7b88fe51cf6215429d960322d54dce38795591bf93e0e89b81cb18863cf46398f829feb580c676926aa4832c9c70f552baa5649049fa4e7b9df24d8a721cce5240e40348af8e1d1822390c60d8eeb255e457cae28cbd23021b5c8408fed241231c473d915f2b8a32f48c086d721023fb49048e0919ca481c8068e1d2c5e30447fa9373246939ee60d87dd1cf54abe77a8dcd0eba164c9574e4399ba32f474e8e430fba)) (q (ReplayFast.packedGroup 6 0x362497e8d371ff228e456a8bdb1c123f6c91694d51bca537c7848f03260617f45998ce11f0a333c7be89271edd33866708fb09ff3400c62991731a6e3b046bf8ee71cd23624ad794d525e23794a6f8f091ab6382478195192b963fe49818d9b1dea37349ad93c0a5fb400cae28e85227e3c7436b8d7f1dce39a47f7947329fe382497e8bdb1fb6420465483e31fda43c4a4093b90ff2333c7c290852606418c4db960b2796446c7848f2722fa2bfc7b393531ef5582e852960aa5fb400c62991732b8a53fc7048e85227e3c7436b8d7f1dce39a47f794731d8251fc6c4952f05be4b24ae592fd2006571470482df1d824174965931d1d723af47bd8aff131e446a97ec00d10a653547848e55185e432c88d8f2715fe4bf2916c00d245a2112781d003227e3c7436b8f0324d5356e69b8ec11dce35fc3f2931d1ab634e4a9255af9d82003442295af20ba5734a2692daa6a729ec9a952fda3223bdc7bd52c9ab8a4424a8c90891ef63af471155af9b9a56ba75ecef71d7a4b2497e863aa9ff400c6299173186a35fc7738e691d0a44fc78e86d7147254bc81e94ff1472463c82e944d2b8a3b046bf8ee71cd236249f38f7b26f63bdc96d93c11b864d6a8c7d5c51afe3b9c734903d14720504006885329aa463c2c991911dee52147bd54ffab9653fc8018e85227e3c7436b8fef28e6310c6bf903d14724174a2690f3108a44b493393cb193e3fb2879d4d51e12072c6548f3ca9ff0504006885329aa4bc4995918f1e22164ca7f90f324523ccc64f8fb51fda093c9ac841124d540f651c8ec11dce3624b0187bb173e215482e903b207a26a40068d3b22fa47f46e18dcd1b9e55646e78dcd1b862e7c11294e11a16158c1eb8ad724ce49a42b981d91b7a3704b0184211fd63cec2f688051c924d7c719555990aa580c51c93db28da3d24aac8ffa9e0742047f64c999932011c781523da03a375c91e8f44acf73bdc9644ef3a32243cc7798ef524d21a0496d4f039e0632647979003261634346858e85227e3c7436b8d7f2cf6136c0e1938f1e6e42047f690111dc61c447d690ad10aa108482e8feb001a5074b7290c522323cc483b8f09223a4be4a95964b278632a4a394e3d8b92053c2fc8e3cacf7400c742913f1e3a1b5ca328d2720ba59ea66dd0032b8a44747978cb7172a3f6c7048dcd269a1d747f28f7b262241fc7478cdb12d2494264ccc9919962f02b10cdc325b5561600694651dc6360cac24c99a616400c6bf8bc11a1a342c742913f1e3a1b5c781938f1e6e5204a398fef09b6070c8408fed20224c347718711215a49b4a8c8e092c1232642e48855084241747f5800d283a44646a6928ea71f400c6bf8bc11d0a44fc78e86d7271e4c2c8018e85227e3c7436b908120214e3e7718711271e5194a3f905d2bb25824b108e08a71f400c3888ee31afe2f04742913f1e3a1b5c0e190ad2656003482e90812c123fb4704930d2c435464b108e229e07400c9858e85227e3c7436b8f0321024042781d0031d0a44fc78e86d71e064e3c7f74c53a006314a8b9d1732007400cae2c4952616571465e937323021b5c8408d71202230448768c1aa6e7304460d8d7126e631c490490ed1fe531c66b88c712602341ca2d8ff326e63a146088c1b0fba31c4980948118b244dc2d48d37196235c465e8f7f24d640d48b3900d204a3044658937318e2306c74287dd2602520462c91370b5234dc7bf926b206a40349e28d71197a3aac70e8dcd2b4a445c8278d26a04b40940f685a91a6e30446588339091a1964aad91b10b4a21f4846925b25a6373ca455025a04a3c7436b90ed1a25341e9858c1118361f749808d0719ba35c4a2c94492bb640447508cd122ad516e66e8c1118361f747508ca322ae3344aed53c59afe518c42293c4a6e7304460d8d7126e643b47f95373a6164dcca2d8cf3195e317462b8cb31782304460d93750fba33746588d71271a512ca76930b1822306c3ee8eab1c3a1d746e68cb11ae232f4aca8c8d0396404409694fb18324204a24900d001e1b5c6bf93c51f5e3c745fe9025091a196495f54eda8e634dc2d486df1b0253b44268c01002608949468f5d1c9e40dc7b3910b28b23c64806942f2aba3f2cb678f270bba4f1c82694011ef651dc807812d241a32eca5553739822306c66e8d7118e24c049b9911f1fe54dce9858bc11822306c9b9900d1abe31c47378cb11ae251d40cf896b18aa35fc85a8ae72ada487262acc551822565460d4c5598aa4042a3ad30b1822306c3ee8eab26e640346af8c711c3a37347378d71197a43b480890810dae3c7488b8c54a23f328ca3a911ea603304460d881f0e2e40ca62ad4492602315288bd003261a31c46088c1b0fba32c46bf9117201e0384817823b0c0a4ffc71190252036557c85b537398224dcc60d510b8386442a608cc11238651247ca93892019470eae28cbd2386460436b90811f2a40349c4d30b1ae2404465180471fda58347c28c7119964e228e1d1c3221e410c65b962f1c3a3bd49e051c3a21e5aac8e153c1908a3b9c96a92f127813e569858c111ae2571465e8f9520224204a2486d720863b9c8c0910f255e470a7cacf95008e332e6518ccb26a239f46688c4719ba36e49174f95986a30447ca95c5197a422c5e095c5197a410c7738c1f1dce410c88792af2385307e60f8c211c12) (ReplayFast.packedGroup 6 0x57147358a9d1352170c7768e090c62215475f94791e12417c76b8f2707263ac47a693031e92373487d53ff9d0a44fc98586d7210240426fcd33b225b1c445e08e85227e4c2c36b9081186a44b47f684db1bf2402c9ff512d986a400c8968e092a32388c93695dd28e544b67758d7d2c122154210912d1fd65b8c6609266a6773a1489f930b0dae42048085507847e4eea776ceed0f7628e4a8351dda3ba4cec64c804719463c6497c4c99a676374c7fd8c99197e51b28cbd19720fd32668ee80472676330488e8fdb1afe3a1489f930b0dae42047f68dd323ba32646c491372d7e379477288451c7649a42f696472b723822b5fce851e06328cb5f51379d0a44dc65093511066332cae5533ba3ba4cec79b80470fde534c6518ee7197e58349ed4ee7994658347a6533ba3ba3264023933b2b72382299dce85267635fc7738f031d3e4f42773cee71bca0c0c1dd87bb001a2ff47278e58a6773a1489f930b0dae3b9c6bf8e691fde51cc650933b1cfa4d44a908e85227e4c2c36b8ee71afe39a47f7947319424cec74f8f031d264d447858d890f763edc8c2932b1d861c7c00692db259a37246e288aaaa433824621952105be572c61690b2a30b35fc7738fb71f6a4cac006884517fa4b348c290051c023bcc92f8d312135544ea8c8b332a25314e6298c24a007400c69952a5a0064a92726d0031c9a4f0c89f8f56a26f314c89b515da00645749c98c151e3a1b5c8408fed2b4e503c7ef94731fb2573c7cc5319a006457498c4c35a006467c61a5383a2e64e0aae2d5c51ef54c2e8018f1ca02340449855085ab8a4212704d0031c11572e8b98c532b953ed67da8c34a46f45cc62992369f6f3edc61a5603a0064c2c89f8f1d0dae420480851dda616400c64c8e85227e3c7436b8d7f23ba580c985900323ba3264742913f1e3a1b5c77394ff21021df43f794d31fda40446ad92cb197e3f326adcfef196e400c7978d7f1e9a2e547048d5b19523e5c81e8f029ab7356ca3954ffa0063b9c6bf8e85227e3c7436b8e6929fe349ab01d11d21023fb48088ee32c063cdc97c94cd1fde400c7978b951c124bc48018b951c1244fc78e86d721023fb47978ca91f2e3fd466d8854a5e351cc3f2931d19b62152b01cdd31ff6580c65f946cac07400c7979603172a3822a7fd0031e5e53fc9788b951c1153fe80194ff172a3822978cee71afe36246ad8d372b5e4bc28eed30b20063264742913f1e3a1b5c8ee90811fda404486c8cb72b8a400ca6987ef1dc63b047428f37227e3c7436b8f4d27aa42147ba8fef290251cc05f8fb117b651b440791ea9f63571479b93d5210a02fc3be86f329a63b043878fb107a2203c7a28f4129ca3dec8f5922926f651b286ccffb1ba6436465f946ca1b3571480190d91ff644747718ec11d0a44fc78e86d721023fb479b8d7f1b123f6c9658fef26e251cc87e93d5210a02fcad180271b6236bc704935b0bfa30042eb8fb11e620f447a28d37101e37ac80085231ad1568e80195c51e6e4f548428e85227e3c7436b8fef26e251cc86c8ee31d8236243878fb11e620f446e6880f275e3d14ad194e50f6a37a47478f7b1be64d6c04290d3117e4c4c7848c1724363df47938fbca1fb3fec87e8cf91e994776985900319323a1489f8f1d0dae47748018c5322e635fc6c48e85227e3c7436b8ee71cd2349c76092fd197e51fc51c8ad51c1235e4a6a932b1e123acc8248de529be3c0c9ed8b33282a398c4249045245e39fc9b75049a006314c8b98e85227e3c7436b8fef28e641241008c4305be3a2491795cb1caa30bc88d547fa006314c8b98c351afe3b9ca9792fd1d0a44fc78e86d71b1251fcae292fd197e35fc7738e691b1251349f48f7aa8ff3824a3f8d372b5e53549958de51e123c0ca8c90492b963a24619547fa006571462991731d823a1489f8f1d0dae3b9c734947f1fde3624a3993e92092080416f92c91ef639fc7448e8f2b963af48c68f02a3bb3fec84090111ba6477465f946ca3bb400c7fd91dd193235fc7718e6921b244746c48fdb004e3b0c704944f1e8a0f447168f4d29be33748b552f9a23a43f467c92f8a99b35fca3181c31eea211486292f899f333e426494cca6e33cdca4052cb9afe518c0e18f75108a43147a64fcd9eea4f6a8f5cd371afe3624ae68c010bae47ac47b96e49eeb314c9868f751f9a3584936913719523e5a8eeccb720063a1489f8f1d0dae32646bf8ee31cd23fbc86c8ffb2c0638248ee90031c12330488e8fdb1afe3b8ca978d89001a211471d905d25964dc483f931d1d72544478195c51b9a4d347bd892d1cca550275cd5c518a645cc8018e091b1251cc75c93991ef64424ae5898f07c6432a8eed44f1e8a0f448788e2d195247747a6516ba0063a1489f8f1d0dae3fbca398ca9039633fa6e9cdd31bae5332865d11b1226432ab01d11d1fb632646bf8ee31cd23b046c4960320063a1489f8f1d0dae32646bf8ee31cd23fbc8408fed001a417498e8ff50fca51cc6548f82ac07513ca668ef91b964d6c34188552c0645ac29d875d21315056ae58411282a4512759d003186a44fc78e86d71f6d35e6ae28cbf108a48b46bc935b1dee3acc7bd4c33ac2e3eda8c6d11b231a30cc79391f523223c248bc8006a89b3b0477b86a92322214c31d905d26b65134b1052fda0063b047428d7f1dce))) (q (q (ReplayFast.packedGroup 6 0x43fc7278d62a1bb4c342338e852a32131c86e95caa4d34174006944f24d2372c77c935a9d474c345ab8e85227e4c2c36b8ea3098e441c8e291cd1e663a2478491c71e0a10448c38fb4a5ab36247718d8325aa4d9ca9750c7a5aa0b8c863800caa371d7401385a90fca546a903cee3240d4c36742930d227e4c2c8ee92491ed2437a986ce8523ba4c348689603194a44fc985924921be3cdc7fd913f2616492486f8f371dd6514c65390aa9ff73fec6e98dff1c293296742913f26164774868924921be580c9868f371fde310c652913f26161b5c8408fed23ae31cc99f933d1c123a347488f111f6a35f4171960910aa35ac2105511932e40eca884dff9e5e37fc7048ca72ba542ae2108feb2156215489f930b0dae42047f68d851d363c0c4cb903b1e124cfc99e8e911e223ed41718e009d373a6c920933ea8a7514c6538f37239135ae8558feb1c0338046b5925ea07741747b9903b1352004c6b150d1a61a3a1486891dd2b3630d47fd92a51ba62f046238e6f1a1a342c79b8d7d0e22576442a842124c23fac26d8f310e2235f42e48d569e63321470455d399ba230499a4c85994e337475288c1190a574c79884c4abb335f45e095d9211238246ff8cecab37566c61a51c999ba3cbc51c933511823822acdcd0b1a1a3bac5e09003240e215493084db20ba26a42108feb21561c446be8c471cde3cdc742913f26161b5cacd8a9d0b8647247da8e91266d566e6858d0d1dd62f04801920710aa498421087111afa422470485c91aad4cde6538ea5266e321478882bea3930f748e48a832b35355e26d8feb1782311c7378ea5190a131415f8de71aae4a3a903c7111afa2f04aec960921123822868d13f26161b5c8409010a61b4774742913f26164c34924960321be43449038e85227e4c2c8ee924921be544c91e8f2f1472382480e8ca719ba230499a8cff28d948f6742913f2616544c8ee924921be44fc98586d721023fb491e8eeb1b0a329cabc905d1ee640ec4d480132a1a3ed474893b31e12490478189971ac5481e7fd8dd3240e3cbc6ff8e3ca40f580c70ad13f26161b5c8408fed1ff636146538e151e063ba44cb951120ba3dcc81d89a90026358c39992071e9938566538e9b248238549d7933ea8a744fc98586d721023fb47758d852a22514c98e946b1e063c2c3f28fb51d36490470495192b961044b0b8e751cc2517c8ca550da0ba214c21090ab10aa3bac9b4950ca767329c80e8e1528da4cfaabcd13f26161b5c8408fed1b0a544498e946b1e061f947da8e092a32572c92095792c2e09249d95241944e49029d9ce611c3d358e6b193b3242951b611f8daaaa273a1489f930b23ba492486f95131e5e28e45ed8e0928da2304a838ca719dd544e742913f2616477436b951321023fb2a89d51320ba214c21092911fd62154a318d371d0a3bac6c28ec1227e4c2c92490df194e33046e48dc51b46375ca8395cd1da646448c9892f210e0b8c4558f112a0a4cdcb388e9b1e9a0e4c7814cc19d0a44fc985924921be329ca89905d10a621547758d851e0233049338ef51b9a314c98891911c123c5479388c121e22e546678f6ea8bf092470f55139d0a44fc98586d721023bac6c28f012492437ca359511263a3ed478187e51d223824a8c95132b963d3420895c30752517cae28ef710d2196467b919110a6001c96e946d259a4a8453d932712fa46c2a82ceeb267a55e44988f031e9a265ca88905d1352214ca824f4d9e9a32fc9ed550587261ccca8250d1a61a3fbc0e58e85227e4c2c8ee924921be3fbc36b90811fda310c652917721a131ce65282df18e60b7c65294ba98e731cc70f53699afa3bac760946b10aa417442993689fdf3a1489f930b0dae51cc7f7923f270952ee25e8f3c98873a1489f930b0dae311c62194bb2349543693389431dc254329b4d4631dea37349b4935b1dde49a2a83c9c72a0d4c3665b930caa1b5434934530da61a3a1489f930b0dae44748409011127a3d645ca8e08a23b4c3479791dd1d0a44fc98586d7223a4c347978bc11a1a342c8ee933b280a215482e92611352214c8968a9d0b8659ec77695c5186a39ac8ae511da23a42047ed9011186a36046be8ced0eba21547e390511fca571494d907e9b032e54704530da61a24f48ee8e85227e4c2c36b8d812102404461a8f591c794c365e08e85227e4c2c36b930d1782343468591dd1bf24ffc6be8711153a576442a842120ba49847f589a910a6136c2e196e31dda5404704967b2b8a4fa48849473263239ac726530da102404498695d910aa485c9f4954f2b8a3a3c7579196a42f1c446858d0d261a576442a92612076136c90b8f1720ba26a454e8ee923ba30d46be8e85227e4c2c36b90811fda3fec88e8bc11fb63efc6e68e09223651cc9e18ebf1e9a298ca6895c920fe4a6cae24e3d9c1233744608ca719fe4cd49d7c23f275d360669b8d81127a34346858e3d1dd61c449fe82b31f4221542108fc71ee649847f580131a9a3544b719001184635a455184bf1b7a58449134e3d9d0a44fc98586d72102404288dc63105be446a986d1dd186a1c446be8e85227e4c2c36b90811fda4c346e98ffb178242247048fbf197e51b2844d5192112388a7dfcca7223a3f6c2e4875d004e3efc42a8fc71fca144483f8e3d210a1fe4a034e6b9782576482e88532cf6) (ReplayFast.packedGroup 5 0x3ba44cb903b2be6570cabc884d1f163facb728dfea0072f047f7930d200624f4aeb91ad1c1254647118ebf1f5232147f7893d261a575c5e091ad1c1254648018e231d7e3ea46238e6f1e8d321601181d520393ea61598d851e9a3ea44268feb025a46b470487111782311c7378d8519093fbe9868fef261a04b46214fef9fde04b49b64f479e8e4c3474e8ca71d4a33747069383246e5af43ee901d07a2576a621cbc11cde310c9868e85227e4c2c36b8ca71d4a33749c190810fba3fb4a408cd92bb651cc11883d1271a5374926536da61a3a1489f930b0dae4db48408fec996f32dc924501d9b564072924ce852492404461a958520ba481a808ce85227e4c2c36b908120214926b018e85227e4c2c92490df218e3cdc6928d7f1dc63a1489f930b0dae42047f68f831b363f6c3f28d371e6e3624760930d203e16a469b8f371b1235fc9868e8510aa3dccae6801322c657a480093031e120c0c05f870f2a563c0c8428e1f014e0d14720501fa03e581c98e922d1e160b8c7978fb51d2e140c73b91991e223aa4862903326061c3c83c4d259c1234947f78d371dc636246bf8ec1261a3a1489f930b0dae2d5ca888e852a323a8cae555119e060c0c4cb951120764e449ca8fb51e163a5c9908d611a6e36246bf8dcd1b624d9c9ad911918022f448f35321a64248b4a8d9118a18f3a1489f930b2492437c8638e092ac6379486e8f02aac73a1489f930b2492437c8638e09261a3fbcab18e85227e4c2c92490df218e382436b92d51f6a3fbc16f8c431d0a44fc98586d721023fb4904930d19ba32a45ab950b19fe4cd4ae5881f049e58742819177216630ac07a89b0985730ac9a29358aac73f6c16f8cdd19522d5c67f95632669546e7888e76aa233b8c18195109a4b4c3479b8b572901366e3f285a91a6e366c013875d1a4a546c99184211ee6272c94580132a464d527c1cfef1e6e4c343ee9480a18f3b8c6c48d7f1d824c34742913f26161b5c8638fb51f06379469b85a90fca3c0c7348fdb1f8e4c7480f8f2f245a140ca6f9303014e40ba7c1cfef1d0a44fc98586d721023fb47718d7f261a33740e58ca91f063c0c5cf8e6929aa3fbc65481cb18863c2479e54d5a9aa00345fe908d20ba393c98e901f21523cbc91395c519fe50349dd4fc79a6e36246bf885520ba3f1c7b995cd001a004c995944f200248ac56596569cd335fc7718e691b123b046ce8027263a49a442a5585ab0a51940068ee31b062f046868d0b2006481c42a84210e2242b40e184db1fd6507484491191bce38246a685c9251d481e5e09003240d34960138d249bcb3b8c6c18de50606265c0068bfd1ece)) (q (ReplayFast.packedGroup 2 0x3a148018fef1d3a329c89f930b0dae42047f68e9b21563ba47814e9d9b0a400c7f78ca71d0a44fc98586d721023fb49868e9d187a383474d8e1f1e065af487b901d05c619e47da4d85a61a04b48018fef1d0a44fc98586d721023fb46c28f01261a3a746538c3d1c1a4cfc74d8f111c3e3c2415b8f031e9a) (ReplayFast.packedGroup 0 0x4c34876930d196e3a146c28c8520053a167429602a007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080001000000000020480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080001000000000020480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,113,156,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
