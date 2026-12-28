import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56515293)) (leaf 141304224555201)) (.fork (leaf 53795217) (leaf 29140078338053))) (.fork (.fork (leaf 123710025097375) (leaf 4227441)) (.fork (leaf 871577492225609516479488393248) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 4227357)) (.fork (leaf 137997098901619) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 56122029) (leaf 442032743119)) (.fork (leaf 99509627953173) (leaf 55040553))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4473257)) (leaf 4571537)) (.fork (leaf 141304358969569) (leaf 679))) (.fork (.fork (leaf 476933612333) (leaf 132505178579089)) (.fork (leaf 767577834835439090877182820374) (leaf 141304224686305)))) (.fork (.fork (.fork (leaf 58384713) (leaf 476799378221)) (.fork (leaf 473577759523) (leaf 55531042054213))) (.fork (.fork (leaf 58384665) (leaf 58384657)) (.fork (leaf 4440573) (leaf 456932729593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(endC h 7 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(incC true 17 35 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1030033818471898054197563752480)) (leaf 53942691)) (.fork (leaf 1247920940039705221736103870584) (leaf 124808731320451))) (.fork (.fork (leaf 51809779796) (leaf 55777923)) (.fork (leaf 106114751783085) (leaf 87421577420827)))) (.fork (.fork (.fork (leaf 4489677) (leaf 24740957888517)) (.fork (leaf 132505178595533) (leaf 85214097530899))) (.fork (.fork (leaf 4424177) (leaf 64328208916533)) (.fork (leaf 965653078595662189055595044870) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 53331750412365)) (.fork (leaf 55761537) (leaf 66524816023605))) (.fork (.fork (leaf 4571561) (leaf 4227345)) (.fork (leaf 99517413531813) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 673) (leaf 48185458718)) (.fork (leaf 4555201) (leaf 57072417))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 851768033450251791294456725528)) (.fork (leaf 120407194820635) (leaf 737863646672391243276268879882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 136904835899561)) (leaf 58383297)) (.fork (leaf 4530727) (leaf 4505987))) (.fork (.fork (leaf 99509627953203) (leaf 460288582399)) (.fork (leaf 52883652708) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 4260183) (leaf 132505178595473)) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250849))) (.fork (.fork (leaf 96210421899303) (leaf 1193447346517305449837751713954)) (.fork (leaf 137997233119347) (leaf 5021876))))) (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 70926889394241)) (.fork (leaf 443643552467) (leaf 4465183))) (.fork (.fork (leaf 123708011454609) (leaf 4522461)) (.fork (leaf 68726792233005) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 601) (leaf 472369652513)) (.fork (leaf 55073325) (leaf 4358523))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 41743278143)) (.fork (leaf 123705863954577) (leaf 53332555702301))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4276581)) (leaf 42336097181701)) (.fork (leaf 50601672770) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 62125695672337) (leaf 4440451)) (.fork (leaf 54532587) (leaf 625)))) (.fork (.fork (.fork (leaf 56728311) (leaf 812149115899509319876720771140)) (.fork (leaf 119307280507029) (leaf 57809787))) (.fork (.fork (leaf 130307497500845) (leaf 62129856700463)) (.fork (leaf 45501833335) (leaf 113810124972175))))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 455590388467)) (.fork (leaf 136904298930329) (leaf 56695539))) (.fork (.fork (leaf 134702591025205) (leaf 4407751)) (.fork (leaf 4456887) (leaf 141303956119769)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 172)) (.fork (leaf 1223161534459014884902752075886) (leaf 443375084243))) (.fork (.fork (leaf 100617059377319) (leaf 1242968575345848894931856703606)) (.fork (leaf 4358525) (leaf 437468783299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54499815)) (leaf 985462536780692576485103419406)) (.fork (leaf 136905641205941) (leaf 472235418401))) (.fork (.fork (leaf 106113677910161) (leaf 26941189365777)) (.fork (leaf 141302345244833) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 689) (leaf 46440415236)) (.fork (leaf 95117218521101) (leaf 4260151))) (.fork (.fork (leaf 44964896879) (leaf 134702322065461)) (.fork (leaf 464718308107) (leaf 72018481422339))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 112707257376845)) (.fork (leaf 56187573) (leaf 62127843434569))) (.fork (.fork (leaf 43756789853) (leaf 70927023825007)) (.fork (leaf 132507192074449) (leaf 673482905652448238364382052364)))) (.fork (.fork (.fork (leaf 4391291) (leaf 43488321625)) (.fork (leaf 56908557) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 47834058006599) (leaf 4440549)) (.fork (leaf 35737953542169) (leaf 4440525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4227381)) (leaf 52231030431771)) (.fork (leaf 140204578660475) (leaf 4972590))) (.fork (.fork (leaf 114912723574861) (leaf 61028197523471)) (.fork (leaf 56531679) (leaf 72019286745091)))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 822053845287149898848545570828)) (.fork (leaf 53332287348809) (leaf 101717107974297))) (.fork (.fork (leaf 123709622493337) (leaf 97318524526737)) (.fork (leaf 57088803) (leaf 56302275))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4440493)) (.fork (leaf 57613155) (leaf 4489729))) (.fork (.fork (leaf 49796268086) (leaf 114912858316945)) (.fork (leaf 136905372803303) (leaf 139104664461493)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4309291)) (.fork (leaf 101716973494325) (leaf 56154801))) (.fork (.fork (leaf 42686259806) (leaf 56335047)) (.fork (leaf 4588001) (leaf 70927023824991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(monoC true 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 657)) (leaf 136905372803301)) (.fork (leaf 48051224604) (leaf 132506252353681))) (.fork (.fork (leaf 28039358603267) (leaf 124805778268291)) (.fork (leaf 35737953558581) (leaf 107212249784323)))) (.fork (.fork (.fork (leaf 4407735) (leaf 4309293)) (.fork (leaf 123709622509721) (leaf 127004935774343))) (.fork (.fork (leaf 55614063) (leaf 4522489)) (.fork (leaf 124808194449539) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 871577492225609516479488393296)) (.fork (leaf 4235779) (leaf 53689057392))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 141303956119745)) (.fork (leaf 96217938911367) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 4506095) (leaf 4538755)) (.fork (leaf 58384761) (leaf 52642485))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 53328528777233)) (.fork (leaf 4456961) (leaf 29139004465157))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 95115071037483)) (leaf 250)) (.fork (leaf 53330676293663) (leaf 62129722662957))) (.fork (.fork (leaf 54352341) (leaf 46732801155093)) (.fork (leaf 55401045) (leaf 67627817787491)))) (.fork (.fork (.fork (leaf 54860307) (leaf 54335955)) (.fork (leaf 4522463) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 7194383321030331514884) (leaf 734096635537178628)) (.fork (leaf 136905775440087) (leaf 58039191))))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 470758843163)) (.fork (leaf 464449839883) (leaf 54712833))) (.fork (.fork (leaf 4407791) (leaf 106115288703145)) (.fork (leaf 4506061) (leaf 56875785)))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 14844413698051)) (.fork (leaf 70926889525345) (leaf 76424849481731))) (.fork (.fork (leaf 132506789404841) (leaf 54628696190)) (.fork (leaf 67627683438675) (leaf 99517815234611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1105924)) (leaf 461765157637)) (.fork (leaf 4587981) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 8246941245443)) (.fork (leaf 35738356211759) (leaf 127008828350631)))) (.fork (.fork (.fork (leaf 56318661) (leaf 87421577486363)) (.fork (leaf 70927023825015) (leaf 135805324288227))) (.fork (.fork (leaf 136901614280873) (leaf 57826173)) (.fork (leaf 52229017165851) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 123709890928845)) (.fork (leaf 4407767) (leaf 54155709))) (.fork (.fork (leaf 70927023808577) (leaf 72022508003331)) (.fork (leaf 35736342732817) (leaf 16084304263614980227)))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 15976151900248694787)) (.fork (leaf 583) (leaf 451026428647))) (.fork (.fork (leaf 4292909) (leaf 4260119)) (.fork (leaf 1084509830362490931464203714614) (leaf 66524279119897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 44535120011273)) (leaf 99513654485013)) (.fork (leaf 58384725) (leaf 134702322327605))) (.fork (.fork (leaf 42145980485) (leaf 53746059)) (.fork (leaf 69826572574767) (leaf 4538849)))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 435857973953)) (.fork (leaf 58399683) (leaf 55974555))) (.fork (.fork (leaf 132503030849709) (leaf 470624609051)) (.fork (leaf 35736342749201) (leaf 1208304440598833875863278780520))))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 473980461859)) (.fork (leaf 439213826761) (leaf 4555249))) (.fork (.fork (leaf 4292987) (leaf 1188499817268455153417690808416)) (.fork (leaf 4301323) (leaf 131405666967751)))) (.fork (.fork (.fork (leaf 54139323) (leaf 990414902064898750246649135120)) (.fork (leaf 4506001) (leaf 66526963769429))) (.fork (.fork (leaf 106115691372719) (leaf 950815326183454880137596502112)) (.fork (leaf 46843117578) (leaf 141304224768237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 106115288703129)) (leaf 70927023743073)) (.fork (leaf 464852542219) (leaf 54893079))) (.fork (.fork (leaf 107213323526147) (leaf 4342113)) (.fork (leaf 455456154355) (leaf 1267728283084220674327277469824)))) (.fork (.fork (.fork (leaf 55794309) (leaf 58384669)) (.fork (leaf 4227417) (leaf 123709085573325))) (.fork (.fork (leaf 53017886822) (leaf 451160662759)) (.fork (leaf 58384717) (leaf 35736342732825))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 26939175854089)) (.fork (leaf 124805644050563) (leaf 122610110881991))) (.fork (.fork (leaf 48453926946) (leaf 66528306044981)) (.fork (leaf 139100905971885) (leaf 4366867)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 38655893521)) (.fork (leaf 4497955) (leaf 55237185))) (.fork (.fork (leaf 53330676293661) (leaf 1178595087880760525202285363292)) (.fork (leaf 106114751766673) (leaf 120406926254107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 6 (by decide)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4407779)) (leaf 4456953)) (.fork (leaf 53332689936415) (leaf 48933972287513))) (.fork (.fork (leaf 4456857) (leaf 102814740209691)) (.fork (leaf 4227373) (leaf 53221707)))) (.fork (.fork (.fork (leaf 4399639) (leaf 124801348558915)) (.fork (leaf 136901614297269) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 4374801) (leaf 463107498759)) (.fork (leaf 443509318355) (leaf 53331750412305))))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53582199)) (.fork (leaf 4374813) (leaf 4211043))) (.fork (.fork (leaf 40132468775) (leaf 57730333745223)) (.fork (leaf 1183547452611514839355532492894) (leaf 34636696870927)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 742796666782183246296282071052)) (.fork (leaf 48934106505241) (leaf 4489633))) (.fork (.fork (leaf 4334095) (leaf 476665144109)) (.fork (leaf 629) (leaf 1228113899115955198962762645616))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 7129)) (leaf 62128917192777)) (.fork (leaf 57662313) (leaf 38521659407))) (.fork (.fork (leaf 40133852209159) (leaf 57730333745161)) (.fork (leaf 1059748007188411278803332268172) (leaf 1138976170440675999679115264076)))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 4522465)) (.fork (leaf 437334549187) (leaf 53385567))) (.fork (.fork (leaf 141302345490653) (leaf 4456897)) (.fork (leaf 54876693) (leaf 4440501))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 96218475782191)) (.fork (leaf 45636067449) (leaf 475188568873))) (.fork (.fork (leaf 53926305) (leaf 128108608643239)) (.fork (leaf 66526426767385) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 136905641074869)) (.fork (leaf 4227429) (leaf 26))) (.fork (.fork (leaf 42334217707533) (leaf 24740957921293)) (.fork (leaf 1138976170883411369896697167948) (leaf 61029271330831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 56924943)) (leaf 56892171)) (.fork (leaf 70926889607261) (leaf 432904823479))) (.fork (.fork (leaf 4407727) (leaf 68725987057741)) (.fork (leaf 80814775779332) (leaf 454113813233)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 1064700371882249584611865968782)) (.fork (leaf 85214097530891) (leaf 441898509007))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 136904298930389)) (.fork (leaf 56171187) (leaf 4366867))))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4473301)) (.fork (leaf 132503030833297) (leaf 4342045))) (.fork (.fork (leaf 4538769) (leaf 478410187567)) (.fork (leaf 457066963705) (leaf 577)))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 1247920940039705221737177612408)) (.fork (leaf 4276533) (leaf 45099130993))) (.fork (.fork (leaf 113811198697607) (leaf 54319569)) (.fork (leaf 72022507970563) (leaf 118207768879239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 23 9 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 980510172086854270676569718796)) (leaf 101717107974313)) (.fork (leaf 990414902064898750246514917392) (leaf 226))) (.fork (.fork (leaf 4563499) (leaf 4522493)) (.fork (leaf 4342093) (leaf 4211019)))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1119161876109595754168954421316)) (.fork (leaf 56482521) (leaf 7147429601283))) (.fork (.fork (leaf 42682916941) (leaf 58384765)) (.fork (leaf 40669405231) (leaf 53332287234073))))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 69823350956087)) (.fork (leaf 693292364427837485998026178580) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 58384741) (leaf 80823165411331)) (.fork (leaf 4407759) (leaf 15971647750865510403)))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 56859399)) (.fork (leaf 4555177) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4227457) (leaf 57252663)) (.fork (leaf 4325661) (leaf 125909316690019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 841863304062557166928214392852)) (leaf 4325755)) (.fork (leaf 57105189) (leaf 460154348287))) (.fork (.fork (leaf 62127843418129) (leaf 47245819920)) (.fork (leaf 4522421) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 62128917192781)) (.fork (leaf 53959077) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 54663675) (leaf 4456929)) (.fork (leaf 107211175518211) (leaf 4260167))))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 106114751766697)) (.fork (leaf 4325697) (leaf 137997233135739))) (.fork (.fork (leaf 70926889525313) (leaf 44025258081)) (.fork (leaf 40134925950981) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 5021748)) (.fork (leaf 458812007165) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4522423) (leaf 43354087511)) (.fork (leaf 469282267927) (leaf 51129505521691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4260113)) (leaf 4473241)) (.fork (leaf 55528894341157) (leaf 4538829))) (.fork (.fork (leaf 53598585) (leaf 467805692693)) (.fork (leaf 665) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 139104127393965)) (.fork (leaf 58384693) (leaf 4391293))) (.fork (.fork (leaf 18143082831881) (leaf 4260175)) (.fork (leaf 4497955) (leaf 1247920940039705221737177874552))))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 599)) (.fork (leaf 35737416622125) (leaf 96216999387271))) (.fork (.fork (leaf 96214717030447) (leaf 58384695)) (.fork (leaf 434515632827) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 154) (leaf 1124119076506712518494186946630)) (.fork (leaf 861672762837928402911926845516) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 72022507954179) (leaf 4243757)) (.fork (leaf 69827243532351) (leaf 643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 473711993635)) (leaf 134705544077493)) (.fork (leaf 1049843277800734667185862017064) (leaf 50467438656))) (.fork (.fork (leaf 42334217805837) (leaf 43085619283)) (.fork (leaf 80823433846787) (leaf 46574649350)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 41877512257)) (.fork (leaf 100617059360903) (leaf 16084238292916330507))) (.fork (.fork (leaf 22541129293831) (leaf 1228113899115955198964373520496)) (.fork (leaf 52822711) (leaf 68726792429613))))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 140204444672231)) (.fork (leaf 641) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 95111044505613) (leaf 133)) (.fork (leaf 58186665) (leaf 649)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 127008828055651)) (.fork (leaf 55530505150469) (leaf 131403384938543))) (.fork (.fork (leaf 461496689413) (leaf 141304224751857)) (.fork (leaf 464315605771) (leaf 58384705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 5 (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 458677773053)) (leaf 96214716899343)) (.fork (leaf 140203907735727) (leaf 47782756376))) (.fork (.fork (leaf 136903762026649) (leaf 138001260044443)) (.fork (leaf 131407143526567) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 54225993848) (leaf 4301323)) (.fork (leaf 4506031) (leaf 4522393))) (.fork (.fork (leaf 4440533) (leaf 4424081)) (.fork (leaf 1247920940039705215139034103928) (leaf 53025075))))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 56138415)) (.fork (leaf 136905775308983) (leaf 96210421899279))) (.fork (.fork (leaf 52228882915343) (leaf 53401953)) (.fork (leaf 44533509398537) (leaf 58219437)))) (.fork (.fork (.fork (leaf 52828443) (leaf 68725718491165)) (.fork (leaf 935920755438411884356153589818) (leaf 124807791796355))) (.fork (.fork (leaf 53205321) (leaf 767577834835439091427274178582)) (.fork (leaf 40134925950983) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 55531042086981)) (leaf 55056939)) (.fork (leaf 1079557465668652625655670014100) (leaf 467671458581))) (.fork (.fork (leaf 16079800114231795843) (leaf 4588013)) (.fork (leaf 72019286728707) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 56351433)) (.fork (leaf 458543538941) (leaf 39058595863))) (.fork (.fork (leaf 56548065) (leaf 817101480593356630685620125706)) (.fork (leaf 69823350956063) (leaf 443777786579))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 5218380)) (.fork (leaf 4432411) (leaf 29139004497941))) (.fork (.fork (leaf 4342109) (leaf 4227433)) (.fork (leaf 645) (leaf 4563499)))) (.fork (.fork (.fork (leaf 4538837) (leaf 140204578398331)) (.fork (leaf 105015105871919) (leaf 62127843434573))) (.fork (.fork (leaf 58203051) (leaf 125906229502117)) (.fork (leaf 51944013910) (leaf 66528305913909))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 127005338427527)) (leaf 931005867666333555936184696888)) (.fork (leaf 106113677861009) (leaf 51132995575837))) (.fork (.fork (leaf 470893077275) (leaf 62129722466349)) (.fork (leaf 473846227747) (leaf 438945358537)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 792339655980340863884071403552)) (.fork (leaf 631) (leaf 4440541))) (.fork (.fork (leaf 35738356211743) (leaf 466194883345)) (.fork (leaf 46732801122309) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 467402990357)) (.fork (leaf 138001260109979) (leaf 136905775440055))) (.fork (.fork (leaf 4407775) (leaf 4440517)) (.fork (leaf 1064700371365736244199323451438) (leaf 2163392811492445440261135065858036871672676356)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 440690401997)) (.fork (leaf 4424129) (leaf 58384753))) (.fork (.fork (leaf 453979579121) (leaf 55417431)) (.fork (leaf 439079592649) (leaf 69827109511223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 138003542139035)) (leaf 131407143362735)) (.fork (leaf 95115071037453) (leaf 4407687))) (.fork (.fork (leaf 57285435) (leaf 40133315338245)) (.fork (leaf 124802288083011) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4473219) (leaf 57269049)) (.fork (leaf 70927023611969) (leaf 43891023967))) (.fork (.fork (leaf 107211712913411) (leaf 4276531)) (.fork (leaf 123710025179351) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 139105067180253)) (.fork (leaf 22541129293829) (leaf 4407683))) (.fork (.fork (leaf 55531042021381) (leaf 62128917192721)) (.fork (leaf 4407703) (leaf 123708011454617)))) (.fork (.fork (.fork (leaf 4522401) (leaf 4276563)) (.fork (leaf 593) (leaf 44531361898505))) (.fork (.fork (leaf 70927023349823) (leaf 5014111)) (.fork (leaf 58384685) (leaf 135805726941411))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 33, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 33538661785629)) (leaf 55958169)) (.fork (leaf 127008828317795) (leaf 58384719))) (.fork (.fork (leaf 4227393) (leaf 475322802985)) (.fork (leaf 437603017411) (leaf 4243741)))) (.fork (.fork (.fork (leaf 43219853397) (leaf 4268551)) (.fork (leaf 76425118900227) (leaf 478275953455))) (.fork (.fork (leaf 17043571204103) (leaf 4456873)) (.fork (leaf 55253571) (leaf 12644987756547))))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 671)) (.fork (leaf 96214716899371) (leaf 43433863553039))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 757673105447744466510940487698)) (.fork (leaf 54303183) (leaf 891386950410702958152473182248)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132507191861423)) (.fork (leaf 130) (leaf 35736342749209))) (.fork (.fork (leaf 141304224751841) (leaf 4334095)) (.fork (leaf 955748349207967563039883952259) (leaf 47380054034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140204577906811)) (leaf 95115071070253)) (.fork (leaf 911196409186092210184164016208) (leaf 48933703852041))) (.fork (.fork (leaf 4587983) (leaf 4276579)) (.fork (leaf 24740152582149) (leaf 822053844696854088489839919116)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4506063)) (.fork (leaf 112711552868493) (leaf 466060649233))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339658304644129070137147424)) (.fork (leaf 58006419) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 40133315338247)) (.fork (leaf 29138736029701) (leaf 132506252353741))) (.fork (.fork (leaf 57056031) (leaf 871577492225609515379708264480)) (.fork (leaf 57645927) (leaf 1109271653573455062323789299776)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 69825498701855)) (.fork (leaf 85214231748619) (leaf 4489645))) (.fork (.fork (leaf 457201197817) (leaf 55810695)) (.fork (leaf 822024830477183337389646970892) (leaf 89619258433539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407695)) (leaf 1188499817268446144018875940960)) (.fork (leaf 827006209980988204657079271438) (leaf 139104933028021))) (.fork (.fork (leaf 4506097) (leaf 66526963769417)) (.fork (leaf 4440461) (leaf 5218508)))) (.fork (.fork (.fork (leaf 4391265) (leaf 125909315919971)) (.fork (leaf 52212482138) (leaf 42280214599))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 39192829977)) (.fork (leaf 132507192058031) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 911196409186092209084383756336)) (.fork (leaf 68727060930605) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 55941783) (leaf 1158778375661147563935220793428)) (.fork (leaf 822053845287203943693542785036) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 4555191)) (.fork (leaf 101716972740661) (leaf 4473337))) (.fork (.fork (leaf 51407077454) (leaf 51272843340)) (.fork (leaf 639) (leaf 53762445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 585)) (leaf 4596271)) (.fork (leaf 44) (leaf 69825498701903))) (.fork (.fork (leaf 435992208065) (leaf 4424141)) (.fork (leaf 132507057627309) (leaf 58384671)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 35736342700049)) (.fork (leaf 11545476112387) (leaf 4260111))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 13745036271623)) (.fork (leaf 911196408632676376074215096368) (leaf 1010224360840251973481320742936))))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 74225826193411)) (.fork (leaf 4588017) (leaf 13745036271621))) (.fork (.fork (leaf 4571585) (leaf 54483429)) (.fork (leaf 54494462076) (leaf 827006209981051255601953849414)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 55024167)) (.fork (leaf 55204413) (leaf 70926621089889))) (.fork (.fork (leaf 124802288099427) (leaf 1010224359954776731096469012504)) (.fork (leaf 4260161) (leaf 1158785629363652716749034913876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 871577492225609516479219892256)) (leaf 85214231765019)) (.fork (leaf 99515801968661) (leaf 4243755))) (.fork (.fork (leaf 102815008776219) (leaf 681)) (.fork (leaf 635) (leaf 4374835)))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 72018749874179)) (.fork (leaf 141303956250817) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 139105066262651)) (.fork (leaf 98) (leaf 4260209))))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 136901614280857)) (.fork (leaf 58022805) (leaf 66527500738633))) (.fork (.fork (leaf 55530505183301) (leaf 1228113899115955196763739390064)) (.fork (leaf 5014110) (leaf 96211495673871)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1168690358751333830316596461656)) (.fork (leaf 4424105) (leaf 40266702889))) (.fork (.fork (leaf 469013799703) (leaf 53188935)) (.fork (leaf 53332555767885) (leaf 464584073995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4456849)) (leaf 1049843277800734667185996464168)) (.fork (leaf 53008689) (leaf 70926084087873))) (.fork (.fork (leaf 56367819) (leaf 56711925)) (.fork (leaf 940910596906454227163330347068) (leaf 130306155323469)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 5218911)) (.fork (leaf 655) (leaf 4473305))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4342033)) (.fork (leaf 1143928535060736335292688089166) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4456945)) (.fork (leaf 120406926319643) (leaf 127008962797667))) (.fork (.fork (leaf 112706183635021) (leaf 55990941)) (.fork (leaf 53778831) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 117110136316053)) (.fork (leaf 4432411) (leaf 57990033))) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 141304358985967)) (.fork (leaf 436126442177) (leaf 141303419248833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 22 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 70926889590881)) (leaf 4407799)) (.fork (leaf 575) (leaf 99513654517813))) (.fork (.fork (leaf 132503030833321) (leaf 1010224360840251973481186525208)) (.fork (leaf 4424149) (leaf 4489713)))) (.fork (.fork (.fork (leaf 475457037097) (leaf 54680061)) (.fork (leaf 68727597867061) (leaf 67627683438643))) (.fork (.fork (leaf 44535523156041) (leaf 55530236715013)) (.fork (leaf 4210987) (leaf 69825364418639))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 53332287332425)) (.fork (leaf 69823216672815) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 139104664330421) (leaf 100615582834823)) (.fork (leaf 141304358772929) (leaf 1242968575382764907675556167798)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 123705863905425)) (.fork (leaf 123709085196433) (leaf 139105067032699))) (.fork (.fork (leaf 623) (leaf 4555189)) (.fork (leaf 4530727) (leaf 57629541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4489665)) (leaf 1109271653573455062324326301760)) (.fork (leaf 688339998553290462583100424198) (leaf 53328528793617))) (.fork (.fork (leaf 141304224686273) (leaf 99513654485043)) (.fork (leaf 792339658304644129070137081888) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 120409073868827) (leaf 35737416605713)) (.fork (leaf 16079734143533146123) (leaf 1238016210762704572061983604852))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 89619526868995)) (.fork (leaf 138001394393243) (leaf 46173003905))))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 135805190037671)) (.fork (leaf 53332555767837) (leaf 102814740275227))) (.fork (.fork (leaf 55220799) (leaf 37933755179011)) (.fork (leaf 668530540958600925356459376646) (leaf 99509359386645)))) (.fork (.fork (.fork (leaf 4424189) (leaf 1049843277800734667185996234792)) (.fork (leaf 4342047) (leaf 35738356146207))) (.fork (.fork (leaf 44535388905489) (leaf 62127843418185)) (.fork (leaf 130304007577645) (leaf 455321920243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53975463)) (leaf 653)) (.fork (leaf 4292907) (leaf 688339999733882083300511727622))) (.fork (.fork (leaf 54696447) (leaf 4235779)) (.fork (leaf 1228113899115955198964373258352) (leaf 1218209169838954549289179250796)))) (.fork (.fork (.fork (leaf 440421933773) (leaf 55433817)) (.fork (leaf 1188499817268455153417153937504) (leaf 70927023743041))) (.fork (.fork (leaf 53565813) (leaf 70925010083873)) (.fork (leaf 139103322218701) (leaf 141304358904033))))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 54122937)) (.fork (leaf 53823291506) (leaf 42951385169))) (.fork (.fork (leaf 122) (leaf 56498907)) (.fork (leaf 53331750395977) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1109271653573446052925511303232)) (.fork (leaf 140204713140347) (leaf 112705378295821))) (.fork (.fork (leaf 4473321) (leaf 1064700371882249584611865968686)) (.fork (leaf 4440557) (leaf 54843921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4555257)) (leaf 4555235)) (.fork (leaf 131403384741935) (leaf 138001528610971))) (.fork (.fork (leaf 100616656707719) (leaf 4358465)) (.fork (leaf 615) (leaf 469148033815)))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 96218610196615)) (.fork (leaf 4211023) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 123709085573265) (leaf 132506252353743)) (.fork (leaf 4555181) (leaf 119311441272983))))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 89620063739907)) (.fork (leaf 123709085556881) (leaf 72019286777859))) (.fork (.fork (leaf 136905372803241) (leaf 35738221977645)) (.fork (leaf 68725718556749) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 53002939)) (.fork (leaf 101716973658265) (leaf 4522453))) (.fork (.fork (leaf 647) (leaf 440556167885)) (.fork (leaf 4456879) (leaf 132507057823917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2632511c98f0be613c2510c98f06c213c250fc4f7131d28762b1881c9437158c1ed82da943316844c64a178082263250ac7f31319284e2aa898c94230a3c4c64a0f931a009411348ad915a2632506c98d0afe089a505c7c513192826330898c940f0f244c64a058e122632501c319131928064c78589131927fe4c782c7131927f635a898c93f72634212898e93f326343b7898e93ef2634307898e93eb263c1c0898c93e72634054898e93e32634297898e93df26343fc898e93db2634101822693d72634300822693d3263410b898e93cf0e2c4c649e5816626324f1c7d91319278629c898c93bf09ec4c649dd8ce626324edc7c30a4602f24ecc5e90dd21a941b6806293af267408149d59226245c48e49d3931e0bfc361850f13a3002c4e7c2d50805260e4c1897f101a00b4232825704be07cc0a0856d1309264631b898d115a22a44c849bb857a23dc47988ed120617fc3ed847510a226bc2a989bb07c927264d989ad08421ab43e3809f08ea1fc44c449cd8e0614dc21689c1129a252423c837b139a25fc4068983129a07cc0a0856d050e26141c4825f059211941d4820d021627224e6c257005a0c2c106825f0216272e45789a5862226940ca49c987fa06524e0c6e1129a27024e3c17b129e075c0ca49c5929e270e37089c18e7e06524dfc849109e214c42a85b8937b1f1c23a87f093771cd41a14903935a0af404f85ff0b0211d427087f11206074c4da49b9895611e41bd88af0616097a4dbc76d09aa08724dac793136a210c422872307ca01bc1d149b592fa1b64069862d00de1c8c42583e4936714944d6c19f13631a340e98793135e26c4422884b135926c64d882370bae1a3414681d30fb601bc47783e49363034c1d186d912fa210c39188e711d20f943ed84ff051a175a4d7c847109a26b6402897d0e4626ae31686d8935322443f049a784ae0c2c1bd49a587fa18ca4d1c1bb0c452686424884f0b7205524cdc905133526761bb86d508660e34482811f00ae12e4322899c933f1b84255873f0c66264a4cec81f004e132c4cdc4e110f208624ccc849109e20144be872300a61b64316899786860f924cac12b0752140c1fe89938622251c0ca499183aa01524c7c7911315263627e898b8bd60d5a4c4c98910f208624c4c4e11202086443d87da930f0d9c46585f8930b2334467836712da17e24c1c7b913031d4c4bfc80d054925f62b1848892f717dc21c497988d610e24bbc7e5087125d621c84f302bd25ce21c822902bd25c621c80c702bd25be21c86cf02bd25b621c82df02bd25ae24184f092d306c42784967864e13c24b2c04f09e1258e3ff84f092c31c1430e495f88de18724aec3130c39256e01c861c92b31fac30e49578a9a18724aac6850c39254e066861c92a3164430e494f8c3a138c1cb494d8c3a086c1cb494b8c3a02dc1cb49498c3a1f741cb49478c3a19dc1cb4945887200440614943887220ac06149418c3a188416d493f8c3a0e6416d493d8c3a032c16d493b8c3a1b4c16d49398f5613c249bc0c30a2610e249ac0c3049610e2499c0c30c7e10e2498c0c3075e10e2497c26d09e124b61ea84f09257043c27849298e2613c2493c47d09e124960d284f0924716a42784921864213c248fc04909e1247618684f0923713c40188226923313c41f78226922f0b6c3db861c922b0b6c28c861c92270b6c12a861c9223030c05786cc921f030c3ea86cc921b030c29a86cc9217030c13b86cc9213030c33786cc920f030c1f086cc920b030c08b86cc9207030c39086cc9203030c24286cc91ff030c06782da91fb0aec27848fb80260b6a47cc2db022a000247bc2db0e32000247ac2db08fe0002479c2db03560002478c2db0b5e0002477c2db06460002476c2db00960002475c2db0ff60002474c2db0aba0002473c2db05360002472c3c302bd238e07a815e91c300d40af48df8fd2057a46ec54902bd236e142815e91b3017c0af48d7845a057a46ac15f107610e2469c15f0b2e10e2468c2d302bd233e0af8391087123360af82810871232e0af867d087123260af868f072d231e0af83f9072d23160af8739072d230e1a882269183020411348bf8f46089a45ec50b044d22ee1238226917318e411348b7872e121c30e48b5836e0e5a459c39706561872458c397096a1872457c39703ce1872456c81b044d22ae098822691531d0c11348a7895e089a452c7a1044d228e28482269143090c113489f844e0174278489d844e1e2c278489b89ea089a44cc227045613c244bc227087613c244ac22702c613c2449c227107213c2448c227017613c2447c4290d9922360a986cc91171dd43664889870a1b32443c0ad0d9922163fe86cc91071b3403f80c291031b3417d80c290ff1b3400d80c290fb1b3415680c290f71b3435080c290f31b3420b80c290ef1b3408c800090eb089c14484f090e7048c11348718e5e089a437c4a1044d21b60e6822690d7173411348698676089a433c00109f21b32432c79b0001218e282800090c315bc000485f854e000242ec69d0001216e00083bd05b5216600086f905b5215e000846705b52156000802f05b5214e000854505b52146000867f05b5213e00083ed05b52136000872905b5212e000849705b5212600081c305b5211e000833305b52116000805b05b5210e000878905b5) (ReplayFast.packedGroup 6 0xe3c12c811b0fa229d45678b2f09a6260c12f820d162a04ac11e882d1656268c07d8b31036602c410a82c9050e0ea44d384aa965718a44c5870712ce24944488a210446166c42087d3070611a43878669008a0c7c33d812916562472567c231129a0654381898304be083458a83fd0752288448882870fae10b42c589c1006e11e433d837b008a0c2c23b870f04ae1f4c1c1897f078221041b3822314821d045674b3f90022cb259ec659167208c423880950d4a1ba42f48801130613445868911050e1f5c216875113852cee48f8849108a22443f0821f06ca14ec4f5885f115a1f4430588430c2e1eec2e28a5510f2211c117861f00c2231c45a88b7112621841c78259059a29c404884eb13b6193c14a8a730bc2284c35f8a7b069604b413982d7167628940ad4b3b825a09cc16b84ee967325340ca87031306097c2688b0d138210b454c880116592cde3f38a2b0a8d2a6633887d70ef20a1c0bd896f03ae0d9c2d2897f153218224d1c8ad0e5a28d44d14b35871a047c02b4b3385ee04b2598c137049200743b08062934f25bc1b3870312fe269c23c4b2f897e2b82596c03b0bd21ba4352836d00c52cae5208939034d231e53886170f7602441c78259052a20a446288c7119227f43278a0514e61782594c0db0ef12c3e1648949046211c4488828707122c3a551c8af1306083458a89950ce21de406d8aa3059211c4488828707120ca425983ad0aee07ec0314aa3846225340ca870307fa1cfc23c863315460dea593cb050b96072c56e89110c4626c4143893915a2184a592ca7b0eb52c8e2f486e90d4a2c842e5803b06da018a590cb05067217a437486a515c223b4118831506da018a58fc12d05ee068258ec5ed0172123c4044b1b885a1f5a58cc28707fa1f5c58bc63308592c560858702962704b417b82ca95a31f5c2c580370cf61dac3fb8ad109bd2c462168537161f0ca425983ad0aee07ec0314b0d88f21c0a585c8491292252c584c23102aa11c42e58ae0960b21e40b787810172241424784e110122a242f683b4960f260c26888af0ce21de458386710ef205ec4c184d1115e075c5828702960f1c0c0ca8b05128e177406d8310960b11e42d2899f0c122a8e21685850fae0eec143896f12e62a8a581ca7f074d2c063838473115a1c6c2e18aff835a1e6444d49c980ce0b9c27387df037a159c1ad89c895fb20143914afb8242018c3a3836d15f31ba43524af7884e058257ac32f0c452bce16a870e958f23f45634af194261afa577ca2102b52bb64b8897515470d9c2fc8a8b09812b86570884715ba11d4484890d15452bae469833695cf14dc21686e10bba16943e7882307762b9c2fc8a8b152213042558367075225bc1648389050d2ba636e889704752b9e4b6897306ce0a1c4bf838904ae0b2418583a906f611e42554901873616540b44903935a240c2c087db12021382572c0450cb12b8e45689e30fa206b2570cadd08ea267408186d508660e3408f8057097209444c48735100a242448689af15452b7e4d987da95bb1b54219838d023e015c25c8251057a1f1c2ff858113352b6e47383e495b311d42ff821895af108454489ad13352aae555884095ab1dcc3014ad385ee0b5a568c29f05c204743924acf94521bf2566ca7f0e82136c3fa499794761b224d7c851132e26ba565ca0d047218dc1974989857a154c18d84750f8e17fc2c08988959312fc3644ac78a820562562c70713152b0e47688f313692b0616a8840956b248c47e893f12761dfc55a870c957f19443e44abd8b262aee17b835c957311cc4c54ab78ee60b8255ac7c90ca220da559c42708812ac62a08662955f18a44c54aad8ca2064a555c2d500152aa642082d5105d26ee01d85cb0daa10cc1c6811f00ae12e418a823111da23cc47b88f9136a05540e98251057a24144de82190bfe26ec23a887f0fe21f6a4dec87910f613843ed858113792a9e3e38474954b039415e89ad0bfe10842c08475076a13840aa887f11d62a8e3ed89b513671fc40e949c988be2724378814d136527264e4815503a62a8647588f113692a7e4a4894d153b0c440ca873f01b52a6e1b3825f12fe2a6612b830a952f2a2c2fc4a9584622a4e4a4894d13492a460f9825706160dec23c8702951f0eec2608366951b066404a86a50dd217a440087d7085a12ac4e083a905920e2419484b3075a15dc2fd80fb046222c44cf4a8b901a15b24bfc97f028126064c0808e95131ab44d949ad813e26b24d8c70b13612a1e2b1874a931707a44c54a8581121eba541c51704992a0632083b094ff03843764a7d88b6062253dc303004529e640c857c94ef0adc3554a75883e0522539c763099129c60ff85fc94df0dcc04d4a6d84c6197a535c3c701fd29a618b803c94cf0a2c3434a6587ea0492531c731094529860e785d094bf0cfc0354a5d81a21b5a52dc44302e92966175800e94af209c2c34a55858a1aca529c76d09a92946107860c949f108c4c74a4d829e263a525c769131d2926266898e948f08244c74a458c0e263a521c563093929064c7835509e124e649c898e947f115c4c74a3d830a263a51dc2ff131d28e600f898e946f20544c74a358af2263a519c2b5131d28c6354898e945f10744c74a2d8466263a515c98f0c4a2632514c98f02e22632513c98f05d22632512c98f001a)) (q (ReplayFast.packedGroup 6 0x24c1b689810d4a0c2c374837b0bd211e440089c1163527c6118847115ca0a1c4d389c3085a2c2a589cb131306083458a8afb046211c4488828715ca0ea438189b904ae25fc4b883669627212442288910fc2087c1b2853b116a22dc27481f5087a234446a891502aa2cbc2e58a5f0c2e1eec344838f04b21404166862913161c1c449886113d62c4c53d89570d7e2c0c0ca89f113ee19643998a6108ba2ce42e5803b0a42106c229889112762504381898304be134423c89c1085a2a6440085e903c61ba409086a5166e0254187819904e61cb409681790c460bc44908078967308c423880950d4a1ba42f48801130613444888b0d050e270c58d4b13965e172c4498983041a2c54589825f1126253459c8b2d0e0619644008b0301ae1c045428911050e1f5c21689c108f20dec1858257130225fc0498367148a29044b586fd01de0f0413987d3081e10d42f88782962708c42388911050e242c1d484ab07fa06544af8703137211e412b898109a225fc32c83671606035c520896b0e022a140498a450f062c4c37e4b0f915e260c1068b15132a233c59785cb161e2a8c1884b25915e252418888cf165e172c01d8aa3100217a437486a506da018a57dc8f7129a2b0c48887db032a074c14389cd07fa1fc419483a915ca066424f899b0796184c4ec88010fae162c01b81a915f5266e1cd82d10c2a19e419881390f66207c4cd4b13886a19441e0490b85920e2419484b3075a15dc0fd8062961714dc5854b3d909224540aa8b2f0b96260c1068b1504be249401d8b3d12ba1c0c0ca83fd0752242c488828716261f5c40089d8921708c42388ae512220a1a59ec925116e24540aa8b2f0b9600ec424898304be083458a8b3d129a065438183fd07522444143890b12ce29fc216858b138200dc23c867b06f6011418584770e1e095c3e9838312fe0f04420836714821d045108b2492171f5c40085e90dd21a941b68062967b08c42388b3d12ce249453f89a7121612ac13983a90342011433d803700c6162c58c81fa967b0a1c57283a90e0626e412b897f12e20d9a59dc4b301f60eb446ec5770bf5266e1bb84cb004e266a589ca2112ce29fc216858b138200dc23c867b06f60c2c12b897f06ce29043a0829108ee1c3c3e98383078221045924b1f802a00da572c2c907122c2e19484b3075a15dc5854b198a6e2c462bb832915a312cc1d64b09885a14dc19484b3075a15dc585c1fb00c52c8e4e186bb006d2c8659785cb08e2260c1068b1507fa0ea41648911050e0e2419484b3075a15dc583c1fb00c527263b98664921f12cc1d6857703f6018a485c8350cd62454485890f1436202c4a84b258dfa28a411148c784d61bac26986530c52262c3838777108a22443f086170f76160c27481f5087a210c52888790d4e0dbc52a85c50cce211c30f822f00c229c4535821f06ca14ec2758091071e096416682950c161f4444988ad08aa14ac42f886113d62124463826b0dd6134c329862913161c1c42288910fc2185c3dd84e903ea10f44218a5110f21a9c1b78a550b8a199c423861f045e0e3c12c85010ae620a43e88a75112622b422a852b10be27ac4248a770f1e1f3446888af118a23244c189fd13fe280c5028b251606272448a8155160e24540aa88af1306083458a8995109224945908b0f06222a8c4008b229643172c593880116412c1e32c84d1160e2c3440085e916421ba42e586a5007602542908471083608c42298949129a02144888311032a157c143873f165209e24e4c9c9108a22443f084e903ea10f426988d11086185c3dd85c514aa21e4423822f10be23244f588ad071e096441488c513fa281450189ff0a0218a44c587070fa2224c4248b03161624945848ad1108a22443f084e903ea10f446888af1306083458a8995059219c4583877901b62c4458c85dd0c52262c3838967124a22444b7897306ce17e43818a8b0b4a13043e783bb0d621614326837b012611e44cf873f0d76065401b838706d219ec1a58b1f15c92c661438389065212cc1d6857703f6018a588c849162211c4118894d032a244458c4b119622172c5828add039626c431189110c260a1c3eb842d0c6624e4492899507fa162c0ca8037070e1dac3fb834b1626137a588c155129e244458c819495a32004591815511f2253c11881950e061fbc488828715a21de406d873f08f20dec2c28aed07752b4613c855f010a114c20d87c100c52c264578849062225244a5823102aa2c2445787030622252c0aa8b05115e260c106810b132a1f4453a8ad1115e134c588899f08f20dec2c28aed07752b4623885cb03962b7431189b11272184c4888ad1050d2c265828801067217a418a86e90d4a0db40314b0b908a22443f084e903ea10f426988d1115e212432c8b07100217a437486a5012a2c2c2f486e90d4a212447588ed02aa08c45828339062a0db40314b0b96160c44584884911ba23e40aa8ae10b9600ec1b6806291bb08c438189c90fde09840a381810f520a74488828707c6137422581d70b4a18242c28aed07752c260ca894d129e2c22463c76714fa231c4ed88d10c9e238c02688dd14e622d42f088b71506284c50286bf14f62cec48a8155165e172c59e891502aa2cbc2e58b3f0c52262c3838967124a24540aa8849108a22443f084e903ea10f426988d111aa) (q (ReplayFast.packedGroup 6 0x2bee548825e9627182432c4961962a258447c81550a56217c0c1885d115a211444886530fc20e3c12c8481035a182c4768ae10b9600ec5898667108e2b8c57d4961962a217c0c1885d115a211444886530fc20e3c12c8481035a134c333826b0a56294442482311642258445788cf132a2b94143896f12e60d9c2fc8703151613041dd858506f611e44cf842d16152586528826b0cce060c4488653108a1f841c7825910be21744568481035a134c10f83650a7614ac42488b504622c844b089a7050e2b941d487031372095c4bf897106cd258625583a915ca244414349cb84a21602590c4711642172c48a8b2f02a9269e4d3825e96272c54329885f03062174456884511221f841c78259090206b4269852b162623b447c8949129a055457085cb0076263c4e5870311f205544768ae10b9600ec4c789c108f20dec12f830b04ae25fc4b8836696272c5442482311626211444886530fc2294442f818310ba22b41c78259090206b4269866704d614ac4b08893115e233c4ca8b0f12ba0a1a449c8451122194c3f0821f06ca14ec449838f04b221740c1848115c6294442f88ad035a134c589852b04d6199c1668b2d12220a1c42288910ca61f8427481f5087a217c0c1885d115a0e3c12c8481035a134c468884314a221e430b87bb0d4e0dbc295890b009a196458c84ab07522572485c983050e212442288910ca61f8410f83650a7622d442f818310ba22b41c78259090206b4269862913161c1c53a850111261bac22a852b12ba0ea42558b190cb22c0c53d890a92c3247c4b04b2188e2247c2e5899d108e2c842e58b3915a62bc2583c577160d2bc656e89b1132e184a587c96f12e62c3c1b385f90e06267c4abca8b08f213041bd83bb0b0925761648389065212cc1d6857703f6018a587c42d0a6e0ca44874a998dc2296e2d285dc965b2c544248231124a258459688af119e265452d896f12e6243c1b385f90e060ca45458537098210b41dd899f0b0a2c3252dca5b050d2cb642488b50c52262c383886113d62cb445b89250c52262c383896f121e0d9c12f8703065225fc4d38537085a1b844e185dd070e16941a587cf025a208c139851b15322c3a596c287165a25741d48a5a961b0dec23c4961908e11c42e5899d12c22c860aa88eb11e223d44da87db1672074c13987f105ae0f2c4cb861292bb2c5445b862913161c1c4b3892514fe0ff40ca83870e060d2c4dc812d130209cc0d08a990089296e16483890652296a54cca7b06d21afc509809292c3247c4b04b39825a24cc0ec4b2d93e219ec01b8063002a07ec588c3891621276e52086fc92c32b744d8861312c209cc16b899692c304b449981d8932f28844cb4a5b89660eb42bb81fb00c52c4e58a852b109224540aa8b2f0b962c4c118847114b625844888287032a0ff41d482c907120ca425983ad0aee07ec0314a5b9626194c314898b0e0e217c0c1885d115a211444887e1071e096424081ad0eee182c2698ae314b62c5448a8155165e172c424823108e214ac4ed88af132a0b24488828707120ca425983ad0aee07ec03149db930624540aa8b2f0b9621241188471012a1a9437485e91002210c5288879108a194c44887e10c2e1eec353836f10be060c42e88ad071e096424081ad14ea13a40fa843d043e0d9429d84eb0122160c3de8501059a0a54314898b0e0e224c37584550cce14ac42389db11a222d448882870fae10b45968983165e172c23880950d4a1ba42f48801050e1f5c2168a5114fa013454c8b38965b2cb448a8155109208c453f8b2f12222a644ae8b2103292cb659688db01ae19642688b0d1216255c4e14b2d9306025435286e90bd220043eb842d116e29ac449886113d621244218b2d0ece065c538890b01da29ec57885e09633260c2688b0c95470bdc1224b2d9306237c06b8b398cb21344586875113852a6614385cb08e22a641c4832916712a664f88b150c52262c3838967124a0b2400a83a9006e0ff433d819512ae01140d08273025a24cc03c4b3989660eb42bb81fb00c5263652f898c9627211432988910fc2217c0c1885d115a0e3c12c8481035a134c2958b150e0624540aa8b2f0b9600ec4c789c108f20dec4a68949032a0ff43198311115e097c185825712fe25c41b348c78fae20024c7c42d12220a1c3eb88010bd21ba4352836d00c526361a085d3131a04444c74a5b94b6210c5288879108a194c44887e10c2e1eec353836f14d6217c0c1885d115a0e3c12c8481035a1bac22a88c70a522c4a530c82d13e308f459ec12b162b2c544c1820c964b280c245490b9126242c1d484ab0e0626e423c8257130213444bf865906ce2c0c06b8a4112d61c045428093148a1bf41e087d3086a28f405f4b0f89560ea44b3892514fe068448783290a6e10b42c589c3006e0e1c33d80449627134c2958849122a055459785cb16262c3c40085e90dd21a9404a8471164a08c2589c91502aa2cbc2e5803b1086211444887e10c2e1eec2e2866714aa21e4423822f0c3e0184538821f06ca14ec30587d109a629d42958849116a2c4c424884511221f8410f83650a7622d41c78259059a18a44c587070fa2134c53a88b704d624540aa8b2f0b9600ec449852b10c227ac424898304be083458a8b3d14f6255c35f819514260ff41d489f112221c0c143817f00c6) (ReplayFast.packedGroup 6 0x1d442f486c9100221045a583830cb21c3c15081f900892db62088b51065212cc31e86a506da018a5b5c41115f61a9437485e910021f5c4e1842c96d32d4c1bd84790e052d9e45780950d4a1ba42f48801133e10b43eb8911050d269e4e2842d0fae24441434b6596ca0b2429b8389085a0a1c4d389c496cb253c1d48add032925be537883c969710445a986710ef205ec03b8609169625bc1b3825f0e06130402383bb16c52d2e14387d7085a1b845a585dc96c7208c0514b61916a234429d849302c92d7e213816696ab24ec49e893f162a2d541db4b5d938210b259dcb3b04612d6e53081b3026e14442bb81fb00c52d66259863d038d2c36586870296af1fdc3b58406921f024c1b3897f0a352b3e2c2837b159d25761b3897f04ad25ce4b98062943b25fc50e8366949b173c5164973850e29840d981370492007442481fb0ec215dc1d685110966071c19489cd071208c416480fb075212ac58c89730542196445c899492e70eb4259832907120b241d484ab16322b7453081b3080a048409b8511038e278c43788ad092a06b453a87e3113e25cc45c81950cb210ac492870304be26e45738257130229324b9c3ad09660ca41c48995059129364bf8367148229344b984770e1e1f4c1c183c110821bf42f1812f0126257442e497383f2011259cca41124a1d0459c8acc96ab2aec2934b1b938a10b259fc6710ef2271c2088993167e2bec14389c516352d3e5a788cb119a2d4c1bd8b5512e617e412f87030d360d8c1dd88230f9e16942ee86e1085a14dc194890e96ab0a1c5aa84790e052d5625583a905920e2419484b3075a15dc0fd8062969f104404a86a50dd217a4400899315f612ac1d482c9169e0a1c1c4832909660eb42bb81fb00c5224e2d2836311252d4e20881f304ae0c2c12f4b5195f612ac1d482c90a6e0e2421682870dc22cfc2ee4b4f967e1774370842d0a6e0ca44874b15879a246c08249f193e200524c1c98309a1265658a899494c3298410a4b3d967a140a56ecb1507f9266e0cc849f1336212442389b107962b742e58471046223dc56f8ac2953b252c4a78a9c969b11e43814b4996921bda54fc8af153d2a4e58a88af15252d16457894b129e2bfc188819506721cfc5a289ba963f1f3c411825e9497208c2ee87cf0b492b9625583a8968308c454ac4710b95269616a846c92171a4c590c3cf00052bfe47888eb136a074c47a816f0f0202e4482848f137a20242f680e4937721244dd4b2d94f215ec46f818690bb188c0a2832e90c322b442f886110ba212442288c309a62cb40d64b0b84be1c0c1858b0c9613218442e8849108a2b8c3e88b2d89020f7412c81f50e3a010c59683fa967f25bc1b3825f0e0613042d288938776208c3e74b3b86522cea5a5c5a50e05258658a86eb08aa199c1358a5310ba21244b08b4b11262d2c4f5885d10be11540c18961167e199c135852b14a2067425b839d16120554582833916162bfc4c9880112ad2c2e4f5885d10be2c2c12c867510922c8446088b4964327ac42e819d096e0e74584815512220a1c582833912ae20043eb842d115a212444d83eb08222a4411889371641224e383898b0c52196c449889f1182242c21689a502aa2a5423885cb1681269658a894b129e26924eac6a506d928760978af4921714ac424890b0cce09ac529885d108e11c42e5899d1682055447588f111ea24544da87db03a61fc41e58613123e265c2cd87d312620c1c2348a1d13a9242e11888f902aa2c144888339050e231c4ab4aff915a2bfa548c9c11522097a4abc84912ae276418a4957846223b457085cb13b200ea584c84911f2245c590823096972c544f5885d10be11540c18961167e1bac2958b4b0e0e262c314865b112623045848957167a2d2c383898b0c52196c4f5885d10be11540c18961167e1bac295890b112629d43e8889f118222f45728b09134e267a572c28715ca0ea428184ab06222c6432c870308f20dec525857703f6018a4abc995133e2b944ab8286949729844f88215036604dc1d685110966071c1948a4b163e0e225a5c0950d4a1ba42f4880113d6217442f84550306258459f88ad0a562d2c4c98aff892a0fac57f4b4b93d6217442f8b0b04b219d44568849169621241f5841103e6095c45a8911050e2b941d489b90e052d2e44d88c111692d262fc869b0be92d1e08e82dc9217060c375890a968b036c2908779083609e4229855f01092d0e21687d7100217a437486a506da018a5a0cae1165e2b7447389b10c26288448f89970b361f4c1838469143a24c449b891c96630e7425b819c92af233c4b7897306ce17e44ab8702932719c43bc88af1326233c595842d0fae0a1c4b7897306ce17e4381869b0b4a268e2fa87cf0dee1ac24c9c17b0bba075c06d8992965726141dd858506f622bc4cf8acf88f21c0a4c2c41106c6130434d8984967f22b446184d315a7226c0d684990bb60f72485c7071216262c32d8628949716fc492825f0616095c4bf836714822b343a08a4b1673041c37e82110a39242e456885f10c221744248845035a12041ee825903ea1c74021873b165b29a42d9495d8e5a2c3e5978af0912722b4430885d13d6226c449872b14d21d5418e84a8912722b4430885d13d62124422889b066a1cac12c87550e3a0c742d984a8961722b4240833515fd)))) (q (q (ReplayFast.packedGroup 6 0x66439681cb15c211c4476823096972c542e34b25964a188a5a8c9d902aa2b844888b05067226ec143852b16a207b40e3895d09560ea41648389065212cc31e86a506da018a5a8c26b0cce27640aa891f161e0b5c1398099122224cc5708b2f0daa266c3098a3b050e14ac43c870316a22dbc2f488010fae10b437085dd0b4a1f3c482893509c2097c5448823076a0eec2f68aed1012093c24780b90d8a22fa5a8c95d13b21c0c2958b5104d6199c4ec8155123e2c3c16b8273025a2cbc4998841070620bc498893712e212b41b3825f12fe095c18584ab07521c0c43788ad12c2294c2e087490fc627640aa86671336184c51d891f12220a1c2958b550bd220043eb842d0b161b845a585dd0b4a182432c838713852d460aa8911050e2bb412f83bb16aa208c2f487cf100216943eb85dd11692d9e12c800511a122d6370842c917f05a42a788be964b0c1459248bf8cba05a25a7caed07752716383847314a622b42e08495168b1d240bb81ac93b31c0c29589d912221c0c5a2825f12222bfc143833913761c0c295897106ce25fc12b830b06f611e44e2842d0fae20042f486e90d4a0db403149d9919a097c46589d908f20dec185825712ea2d3a5a2c287119e2d1423c837b0b0a2bb41dd4b4b8ad62d2a557c473155d269e12b8b4f8bf22a2c0f9495d92e225745854b4b806e2cfc5a58af4967f298c3b586bc92c32584239898b0c521d5c32984130cb6060c375845514a2199c135852b10de278c45689eb10922cfc4b08473131618a43ab865b03061154333826b0a5621bc4f188ad10922d3c4d388cd117e23640d6848104b219d445a49a7934e233c5b38acf15da0eea4d3c9a716a224441438a61036604dc1248b69050e278c43788ad092a06b44b9826f11262d6c0e3869500c600dc0fd89f11621224e4b9889f112622e45a1806313c621bc4568495035a09bc1438a61036604dc124801d14ea1f8c42481fb0ec215dc1d684b3065227341c48231059227c407d83a9006e12ac58c8659124a1c0c12f89b915ce095c4c0897f06ce290459c8acd0e8228a4522870f020e024c1c182111082001c587872d10ba298c499842e96870a1c53081b3026e071c288857703f6018a449c287012a1a9437485e910021f5c449870308f20dec12f830b04ae25fc4b883669127267c2164b698b8e0bf40fd806296a310445a8832909660eb42bb81fb00c5269e0aa80950d4a1ba42f4880104be1c0c4d3847906f60c2c12b897f12e20d9a5a7c86f13d622b422a896108e6262c314865311360fac2958b4e967f24441438b3f119623345b488cd10de278c4568849117e23640d6848104b219d445a4b699136170c24c83eb0f7607d45b483e707ba06b405388d713b20554582899b0672184c4dd891f1476148420d8453010a157c13c889308e208c44e08b4291272c1445685cb03962c3c57a88411272298c1c1882f12661af43b58703006e25d435d85f904be1b8434d88930bb92cfe59f899516e22dca4cac99502aa2dac4888b05050e22e450e83391376018c1b686a50dd217a440087d716ca10b259fc911050e21bc45689eb11360cd42e183eb04b21eec0028797167e264c4c28801077617a42c286e906f61a945a68b4502aa2c1419c89bb06da018a59fc8d1167e104457d8911050e2124582899b0672184c4dd8a21123e28ec5b68a7f1606035c53d8a85082a1a7c1118841070620bc5ba84ab075210b42c589c1006e08c423881cb0c4624e43b584de96eb1f5c40085e90dd21a941b68062967f055457f8b3f067220044dd85e90dd21a941b6806293b324441438aff138a0ce421689bb0fae20044ec4b7382aa233c4578911050e2dbc2f488010fae10b44cf8acf15da0eea5b7cb0506722dbc4dd4b71919e24441438b450e0611e41bd858515da0eea5b7c6e90d4a0db40314b558dd22d525a5c69f0c452d56582833913761a941b6806296cb2c2c4cf499596d6244457f83391376148412f8703050e106c22980850abe09e43bc88b9143a0c2c1bd84791539287612b897f14392dae4888849108e2dac44f8b05067226ec4ca836d00c52dae0aa88eb11e223d447c8aff136a1f6c118833903a611c44dd87f10b9626741e5861314762dac5b28329096618f4352836d00c52dae0e38b6b123e245448986c905ae09cc0968917050e1a9437485e910021f5c21689c51632196426d893309592dae1b68062943b25c41b34995909224444ca83290966247c14386a50dd217a440087d7085a1b8431e81c7143a278c43788ad12220a1c424899b0c2628ec3528995065212cc31e81c716d612540d68a750fc60eb440985c70dd217a440087d7085a247c58282a109b62d5411884710b96072c587884107061c3c3fa8045150a07e457a89c3025e0d9c4bf82571615287632c8b1913821cfc11884710b962cbc58782d704e604b40ca842b126624dc2564b5589b60a845aa4995923e2c1414388ad16a20e244e68411059208c43f183a908e212ac56e85cb03962c64587865910820e0c3878995032a0e1c0fc8703063e26e45428a1d04ad2db64888287160a0ce44dd899b0c262db45a5836d00c52db651d8b6d038e2dac1b68062969710445a8832909660eb435288130dd2171c2f4896710022d2c32c4b6b923e28842088b51065212cc1d686a510262dac37485c70856) (ReplayFast.packedGroup 6 0x188c3f8893912420f2c3098a370d922cae4208383105e24cc35e49d992c2199c135852b13b205545958897114622ac453835313162a4c4c7498b8c52262c3838473109205545828a610c4624e44cd86131476247c11884710b962cbc5708b0f05ae21041398383025a20bc499842f167e24dc0ec85df03da25d4542884902aa2c14530862312220a1c19c89bb0a42106c22980850abe09e43bc817b00ee21bc4f188ad0e06011c13488611326232c46684d30bf2097c0d682c10cda12543aa869b07e20d8c57583bb0c9a2844411809301460a5c32c499392220a1c0aa8b05067226ec381897106ce264c4b8836712fe095c3818a7d02aa2124118847112220a1c58283391376148420d8453010a157c13c886f13c622b424a861b035a2b8c53a8777006e181435d8a770dc2267c2ee825f1616169418584ab0c120ea432c8b271002255a4c9c41109820eec4c988010bd21ba4352836d00c521864b88453010a157c13c8861038e2c241b380df006e25fc2f486bb04ae20044cf87d716162b942c54b2b909227640aa8b2b16022bb24c7cb050672263c4dd4b2b91ce23cc5954b0191d223dc595cb4115c12bb64ec815510922bb425f8b2f0b9611c411889b503a607c45958b0514c22444143833913761484333899b0c2628ec48f8199093e0e6c4b0886f13c62c041798905126226f412884b900ae047c1c6859502d22a4c5488a53115a170424a87e30e9206b45928a6d01d21ed453a893f1276106c22980850abe09e421686bb0fae00dc4008b3f0bd2163437487d305661f245a54a9392ea2a4c4e0895d1616232c4d34a918a562a4421687d7100217a437486a506da018a576cb2b14d609ac4ec81550cce266c3098a3b123e28844b08a530d920b5c139880715da22fc4768905081122fe576826b109227640aa86671336184c51d891f14421b2416b8273013219ac59588790462286c23883590b96138436a8a89126624d41da85ed1012123c05c86c5117e25d44b889d902aa2c144888287067226ec48f852b0e062a7c4b08b0112ea24cc4988841070620bc4248b0514c20ce44dd86671336184c51d8911050e14ac529886f115a17043f18749164a1ed459f8037139a232c46685f9151607cc12b8b0b09560ea42c589c4939b148420d8453010a157c13c86bb133e257425583a90b161f5c40085e90dd2273254fca9f119623342fc825f0d360d8c1dd88230f9e16942ee86e1085a1f5c40085e90dd2273254fc4110a560d9c26083bb132620042f486e90d4a0db403149cd8d4a0db40314aed92222bb44e6832909660eb413589d902aa199c4cd86131476247c51086c916560a1c58283391376148420d8453010a157c13c877912c214ac43789e312e225d454f893f1276166c3e987c914a622b42e084950e9206b453680e914ea2c542e3881306da018a54fc411153e261e1dd836309821a6c4c34a9f8e0625340bd858506f611e454f4aed909208c423885cb0daa276413581550cce266c3098a3b123e288436482d704e619ac50d8099025a2cac5828911050e0ce44dd852b10f224144998935126e25c44ba84e1095a1c0c54483b50bda202424780b90d8a22fc576870312ea24cc4988961160221041c1882f109227640aa8b0514c2244414383391376148420d8453010a157c13c86671336184c51d891f14a621bc45685c10fc61d2404687b5164a2cfc01b86bb0dc217742d28acf119623342fc825f151607cc12b8b0b0616182432c838713852b3e48882870a42106c22980850abe09e435d899f12e20d9c4bf82570e061b842ee85a512ba097c4e1830b070e2c4a576caed119623342fc825f0d360d8c1dd88230f9e16942ee86e1085a1f5c40085e90dd21a941b6806295db10443818155160a0ce44dd852b06ce13041dd8993100217a437486a506da018a534ca69035d267e45788cf133e2bb41dd8ace938b1f5c40089569657276459589c50a5623344658911050e25d42fc825f0e062dbc34d85e906c620041dd87d7104610b43e78a98965727644e2841112220a1c295870312e20d9c26083bb132620042f48b6e952310445958a909603294c43789e3115a27ac4228629131611cc3838b0113520e3c12c856109022d12580c70708e6294c4568b010f76200c3a4817708922b4a54fca9f04be208c0ca87cf149716940eb4b6f96de05524c9c7d7132610b412f8a4b0dc1271642489d902aa2c14530826b0cce244414389610a5621bc4f188ad13d612541f587e3138a06b44c5862916a2232c46688d9014e235c44d889101e22bd44bd875116aa17a440087d7085a25cc4e1497b922224cc49c828702aa2c1419c89bb0a42106c22980850abe09e44cd86131476247c51086c905ae210413983830cd620bc59f897b006e25d435d85f9151607cc12b8b0b095627041d48a1b0b1607b43eb81c710022da24bdc99b0c2628ec48f8a210d9221041c1882f05ae09cc0968a631272244414384ad16aa2cfc2f4842f006e20044bd87d70bf2162c54583a903e612ac12b8b0a96a321244ec81550a562d442e5847104622444143889312220a1c549842d0fae20042f48b54912725744e0842d0fae20042f48b5496a32d443818911050e27640aa88af119e14ac57683bb0b0a0dec23c899f085a1f5c40085e916a925ce4ba89a716152da62f480de94c3)) (q (ReplayFast.packedGroup 6 0x6d2468c7ad0da22342575c7ad07e22baa5e7c7ad0a7d215e17b862b10ad2f3617b840e97970bdc0bc4bc985ee052a5e3c2f70ae12f1617b836a9787147c15f4bc18a3e1c725dfc49b0e36271a5dec613040209925ddc61306ee0f2a5dcc6130f8e26c2584c7db0a7a0c6c0934adb8fb614f45848ada976f19440048950945b19443c68a2c976b1944234891c976719442988a1a976319443454baf8ca2152a5d6c68315d52eae2ce8aea975303244684ba7905227f25d2c28313f92e8e0e2889a97430fac44d488385de220a5cfc72711052e7633689c6973712044e34b99892a271a5cbc33d14592e5637d891c972701b442b4b9189b2286a5c7c17b0ef12e36352809497170e6c1684b898daa10ca5c3c0e505792e161bb810297030fdc5c04b838e6a2e061a1897c937b29fc4de4b5794f22d5a55aca531569218653f886096ff29fc3fa4b7d94fe168a5bdca7f0aad2de653c829e94d729ac1db4b7794d6191a5baca530efd2db652984e495f7294c3614b4d913e1c7a5b2ca59005529c65388016943b2a0c2054b6b94f215925b8ca5701052dce53c8406932b29c406e485d94ae143a42bc85707412b3654184ec96732a0c05f4a4194b220824c0ca7309ad2b9e53c88169373295c12e4b1994f2061a5a1ca7908b127c653c8300962328043574b5b94fe035a449ca7f088d2d56542871492f729e42bd4af594f200825a8ca7f0c612b4e45b86be968b294c3a4488391061ae24d4ca6b0ecd2a6653582069447288c0324b6f94fe01124e1ca5302b12a7e5068a9e938324e44e0499f94c6267a4e3c8ad0359265e52e89969323298c4c84b3794de2cda514ca831451289e52b8a2695d7283c57549039506240a574ca7f15d12c2e4948b0a9333271c4cc495d92e625725a9cb5306592b3e49c8a371381271653f8290951704843a386e8939b0f3c25d4a9f94c601540f5848a964b287c5924a5f94be197242cc92f0a8223f44db485394be0f1257fc92f14a60d2411f84e49593288452e8ac89087259c3864afd8dde2284587484b94d6039a56dc4ff046e0e8c56d884b108a2bf256dcadb1085266e30a86790662266a56bcad702de1e0405c848f101217b407282bd06ee2bfa56bc15502de1e0405c848f101217b41da8ad691cf0b241c449938abe2a560428ae188a6267620d884f8a4226ae4d58339109e00ec2e5899d15ff040c57f484f82aa26ac19c816f0f0202e424788090bda0ed456b49ab8076172c18a89aa934326842e5847111ee213c11849a1934223a457049a191ea05524d5c9ab134221244028ae09357262411849858b0a26141dd48f391e62a544d548f391e6264c11849ab9356239c57049ab91e205524bec9ab12f9215642a884f9092213c429832c932721244278052917f22fc42c8992936722fc4d98859108a2a7245fc85116a61f6a54ec805136926664df88f90461262647c898896a72d4c4cc80c30e8a0b6a4ccc9990d9a1a8c061499980021d7416d4b5396a6266400084c505b5266636682af01852d4e061813305b52156429885516a626624d0c85310aa26824e3c58506f6244457f8703050e0ce423c8315138e14842d2841b0f9e114c411808504be157c4578a9c934f2a0c11049af9586074c47b88f30aa61fc439a89af0fb52ae653d87a4969708e4453832f0dde223c3148b4b1571270653184de956324fc49d8ab0969718bc3a68020964b29bc4a0893b022629243404aab8c8612fc52e8a2114a62aac3614a9191d623c44da81d311ea1f6c3f88915133a0f2c4cb8612937b24bc529800b0e1e139411f804496032a142f249ad935a0862576ca5703c1267e50680e3114206ea578c8ed100a212411884710b96295c4758af102a92b8e47c89bf046223c447589b511ea11c457185cb0c4626744968103133e14f2572c9c902d92a364888973151a0a1a4b9c8cd119625ca513c5e7144e1e9a584c7f10949255e3dd85c311352d4e5a98734953b09e454e8778964f17a43744af9812a17a457c4b0b94ba265a558c9671561264e36a8433071a047c02b84b910fa22044828219132613824cfc03f07ee049c4d78b5386361f6a56ac91d0cc62b541df484381a60e8c36c8723108625f24c2c98516a52b8e0cc872d15c226740aa810311f22bfc118897f88e2072a59acb350971268e1b385f90d36268a4c9c9ad0b02191412880270bfe11d43f881d3136a23ac0aa486191760be406b49bb9272298c35e498991da2b840aa49c791f226fc4e382310ef20c5413c85210abe106c042845295ff2bfc4c4490380b227dc34b498982de1e0405c848f043220242f68988954b0f3c1724989935a108407283b51312055439a88eb11e223d44d78aa51106240a555caab0d9128a61c98a290f052c3e5318a0d161d2cfe53f896704261e7c3fa4b0f8db6281c245498f94421b2455589b690cb295c432825c958b18a45624b2b8e5a188a530c1f30a352cbe139883512a1266e09c87b2960b298c49c86bd061210ba579caf30d8d2a261da8a8909c12a4e17b809893170c2c0f9825693b309ac424866713b229641a2898b08e208c401d8911050e14ac549842d0fae20042f486e90d4a0db4031498b9092211c2e5898b02aa2c144cd8b2f14c2184c311891f132e28d449c8b2a9317172c4ce88eb11e223d4489891515fe26d43ed81cb03a6) (q (ReplayFast.packedGroup 6 0x1e1c3f188730fa22e6457a89fb13ea239460b8a97112e30745474c7b955e22840718c17152e27dc4fa8c79951e22660538b9911322eaa538c3b31595303e45086ef18292d364ab87870fc62bd427d888f152e305460c8a8f112e27dc5d5495788a20aac531ca97151d28ce51982531492269a604c94d12923022425c93f1276259c331488b8a5611ec5c14bd1958a220443688a7141a2f44562888110fe21b44538a0d111622340cd8c150372046c13e8bcf13d6224444d851510952f465a285610b6e200c5e88bcf010e305c53189f30f32255a425c79915e92be64638af90331218e4318b8291ff220443f88f711da14ac23d8b82930324fc49d89670cf6198a540c8f7158623b4615cb09108e21344288b80981322bc56e8b16978b231c5704aa38b4e2e0a5e6c8a301fa2d1261bcc49129a252461b4945989225345f38be293c3220443f86db140e27844e9c865178f02940dc4965971e2534525497783e22ffa4bcc947162d3076296845117552f4e3a88bfe932b0c146094953923228ec48d89b700162b04600895315660fa45ea883717622aac4c781f10b262b143718751089a24544ca893f17a630744a9897912ee25945b982711571307660e873d178e294c5118a1f0066274a5e3c97517922aec5e3890512892f4e4ba893f157624f44a0891914762b04600895317a6273c5e68bc915462f1c5e28c09120a30ac5768971183a05fc5408941127e05fc4c04c09957629ac5e68bc915462f1c5e28a27120a254c60488ff10962a040bf89711699265648c8a3b158230044a98b2e9097212c60789949303287c158898114e219545358c0894e3212c6078a70928b2dcc5bc829914ee25145354af396722bcc4e24c7789b62dfa63ac9d5164e24444634c7398c231aa638cbf7126624d4627854f14bd31be4828c6d939626b2485c91f097e28ec603890b15d931ae58f8a5a98d32a2c4ea4957958a2abc448807512ad2fee5fd8ad898cf22f45d04c33920a0e941a28c6292e725d44b8897318662572632c90510f621fc631cbef15b131864ba8971130d26c65fd89b098bf28f46014c5d920a316e5448bf910f226b2627cb89166a2fec48289b19362313c5dc4c59920a21544cd8c57970a207c5f7887917e53156423884d100a290a629cc4b15b6211c4024c5197122cd45fd8905154e2b64627c8791395312e48689b51212275c62588471611312e48689b5121222fc4eb8b81109a2c22626c97512e231344ba88cb119a2a5c52d898b162531366268a8f152e233c54d8c4a989b16145898a5a98972c4c52d4c499222264a623c701184531164828bee95d7134c5754c439432308a620c60b10e60d1a61fcb2716d2213c0c789d4987b022c5ba4c3b85f22eaa4c3c411130d30e64a7894b186f22bc61acbe7165130ce54788cf152d30b647589b3185a211c4268a4298632f8c4a78be6985f2e3c4a78a4a91df26bc6168bb692db25b454d48e994c2243c4b6c96d152d30b647a8c2c95b72b6c474853d0aa6049a474c8e911de26d2616cadf154130ae3df88fe985328d448f81f103ca2aa66038aa913752a1e0dc8a86969723f42b489b694c7298c53c8b4a950f20140298a8693a724a452b89d2931f24a452e898e9707014c1f287230fb60c6c5c14b8180a60f94391853d007e2e02613ca0d14c60c142454ad393da124c4188ad293df27bc24985ab0ab530964f780b50e2e156a448c8910a3e0e3c3f049db91a619441e089da969b19441ef8b4c984727b40ae8ad29843224410f87e0983f234c28e89da962300a45884c1d8a662d3259fc67b124a2cfa47fc8ff14aa03e24a2ca67127a07da565c8a914c62b2a53bca77128a027260dca75058530665068a630b75305e5068a6300a930565068a63065d304e5068a63037530465068a6309152a06540874e981f24f453384c29273298c49c842e981b298c49c877a981729f41784c0994ee25141ba4c07944229743644aef94ba2bba602ca2114ba1e12601ca5d1442088a600ca5d1442088a5ffca5d144210da563c92f14a62b1a5feca7512860742511c94314ea1752521c05307ca1c8c2a98b8294cb299449d8a4292fb2014391879312f922de45b86510b92288a4e5c15513961382544ca8902a9266e4cd815497f7055412882bc97f305541da842097ef05a436a86c497eb086430984cb079526c610c86130bfe26c25f9c2190996040a5b1c25f16c619624c5c98b04bd2b5e12f82c104d12cf618880370c661aea473c311050e2cf44734b17962e0c42594cb2906212a5614383f3152a1f5c028499d850e0ea447348c7918e0a1a4c9c99304f20a1a570cae103c604825b4c1c716d226724bfc2310c4625fc56b48dd8462237407d4bf189c203942c04bef804e13825a4cb4906cd2986530809297db16d41f949ab8b8e018c4d5881306d92fae2e388130129213e42782b30b8d275603189d51355292e3818a4b0329260e3818659130611e252dca5b0e052fa6381804700ed2f9e39f819495bb2b740ca4be5806e0ea42c54be3806e1b8435d489b8bb6126444d49fd89260bb44fe4951823a10fc4a84a4d823a293248ec11d077e24725f0c11d107d2f7e08e84c694370f3c3088a1a97bb0f3c06c4bdb879e0a4a5ecc3cf06f12f5e16a80ab14352f5616a81de97a70b5435b49c7816a09d44e34bd1816a) (ReplayFast.packedGroup 6 0x24444634abd94e2328463c89dd10f621f46248965192a2c7c63081c1111e25746458c7f128a05444c48a0710ca06e40528c7498f332844478c8b1892259463e8ad51312325458f895d18c225143f1895718f232844478c8b15aa26246248965192a2c7c63e895d128a255c63087870fc629c463f87d113ea25ec60b8a6d08c2228456288fd157a329263ccaaf1142305c60a89f713ea038c4b88975152e31e2652c911194d223e5ae8c0912b92b5662289af0212082c5dd4ca19916311440f89af19422b6456a89890212082c5f78bf518ea220443f810d014a06e263dc41505f2298a64fc07d025e0a5c6434af99716127c4888af8944b24cc496884f11fa15044b38843192208145128c9e9597220443f810d014a06e256ac9af192a257456a894515b229c456589af15b2311463d890517dd2b2e4828c4912ca325458f8c610f0e1f8c6228bef1536255c5898c0f15962abc44784bd15cd31ee6508c9512ba2b544a28c4912ca2c7c6308787191629c463d8ca511422b1455788fd1222255c55e89e1194d329664a895d15aa25146248965163e31843c387e314e232946248965192a2c7c63087e312ae303a652cac5155e255c60a888f15ce05dc4f849e1846a11845734c7b992a257456a89451892259458f8c610fc6322c2a08ac512ae303a56acc951942322c624896502a2262456a8c7b11522a6c5894c7b9942322c6248965192a2c7c6308c7d02a2262456a87e3140e25c44ba8c7a95ab26bc6248965192a2c7c63087e3191631f465081511312311456c83d117de2bf45628967125e23f416781c114e224fc49d8911126e24c45108ad5088a2f144f08c74994f231c5b44aa382362f3c28a8ae712f613ec2968b6699432d74604895c991f24f449f808b191d2af6497893d127e022c26d89c3157a29aa4b0c8a1140e305a421c8fd127e24ec2a08842991724146458aaf188a258443c8bef170a2a044518c4912ca325458f8c610b82218c650882518e929065828a4092af25c44ba895692c324146508ca3150231144d78ad917de327463a4c8b920a322a44ec9e50c162e62645cc8b10fa21e443d8ca1188a26bc5f78b85150232544ae889d191621e46228bef170a2a04650896103de31d244ec989113a1d344a2876b15462eea44ec879135e31244b28c95163e31842e08c4517de2e1443e887b10c622746538c4912ca325458f8c610f0e2574538876b146e251463f87d113ca25ec5968a8512222f14499897112ea24e454b858d151e2ab44078ca4994f2a8c5dd4ca5964a2982645c9051942328c5408c45135e319456c8bef110228cc63a498993122cac0cc8b8d19162c9a651cc45103e2fca650cb5d1812257264fcb5f12712a8e47b88ed1545327643f8881146531f66228c7d135d326e53a8445173227945704c9993922dfa640c7e3114e21ac6408c16992f2afc2de4c45988a30dc4b985851619325661b8b0d12e61612538ca71186e2c344b9858494e325745ae8a710c7631d2649c17d14c532464988937127e24ec386891d0c052586624896512c22c7c54088a710c617046304c4591f2266c5c5849f122225740cc8b5d171a212e4638b2694e329c44b088f91096066424f8b8b13363114540895d16ba324443d887d146631d2648ca7112c2212c0cc849f12ba2d7447c8b8b1336311454089af15b224146328bef110231d4519c47b0a5606e2622c81f170a2fcc43c8c4490972e345938c8b12c225745ae4aa38cce2a8a647c4db14d523a620a82f90dce23a25f0c5b116b5258661b8b0d12e61612431c86b10fa21ec47b88ed168a25844314a7194e22c344b98584934b02845e289a5166d2f66269889498fb133c1e88bba94e32d7461b8a7116ba31244b28c37163e26244d788f918fa250c53a8905118e2c9c5c68199093e2e2c4cd897112ea31845a68b2b04162eec3ce8c7494e3251416784cf02a20f445388c8d166a31244b28b1f131226bc47c891112e225d463088c70fc62c9c5c68199093e2cac5c5899b17762a6c63a8a07118e2c9c5c68199093e31244b28b1f14e6250449d834d0c6a0bd45e28a95166e1bfc0798bd917c2323c60b8c7b150a212c4508a9f184e2a5c4808a3314c1212e4258ac4991f31244b288a111522b14589884b91fa212a54dc97512e2321263dcc4912ca31ec58f4a7187a205442678c4912ca2c7c4c489af11f2250c53a88c7164e2e340cc849f16562e2c4cd8bbb18c21f8c63a8635178a1114562884f15fa2fbc56c889593ba21cc5cc4c7b982e2a7c54b898b151e05f45894b4d8fc6255c5a68bef15b231ec60a8c19112a32064fa8b9898fb31f40cc8b8d164e2d7448888c6990b32144c54c7d986e31f44c5897112ea321263ec49f16ba31f4084820b11f22e2c4cd881f135e32045f7887917ea1e7463a4c7d922223e424f8b8b133631244b28c37163e26244d78b2b120a25c44ba8c610fc6255c63e8c4912ca30dc58f89570fc62d74539894112762d340628bc5166e1bfc5ec8c0f158a2abc47e852d15622a3c5898a71152d31f65f78c7d15b132166428a9a991b26bc55388f91911322e48888c69913272c43c8bfa990f243c5308c8591962a5a5ddc81f17ea2eec641c87917dd32064d78bbb0f3a31d263fc8730fa22e6263ecc7b182a306444a88a113ea2e643e88aae98f7255c3f18c7b12ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c6468c610b82311443c8bef170a31e44318a6d127e24ec540886b12862c5455f85bd0c0627242938bc9153629c45428981192e2de458983ab124a259c59f8c7714ed320660b8c15190227cc07180f1174223645a74c799892259458f8c610fc632645cd884b13122abc4508a7111fa09fc63c8c99153631244b28b1f1736212c557898914e22a144c08843162531e660b8c1518f2038c24f8a8d169d2e766248965163e2e6c557895d18c22a6c3f18b9d128a241448e484b9222212a5cec9af188a207c5f98ad9120a31843f18b9b155e32644c48a71188a31244b28bef173a303c5898a8515ca210c64e8a8097372e6c46688cf186e2c345a7858497372e6c63e8c991312238c3c387e318fa31244b28b1f193226245bf8c7f0fa227ec4fa8957182e306444b8c1d169e239457a835f18e92e6e624896518c22c7a4e3c8731142305c60a89f713ea038c4e38b9b16ce230c5d64b7f96fe311440f8c4912ca26bc56c8bf315362c4c4828ac518fa32645388c4517de2f44536874d08c22a0447e8ca119492f4664c89891892259458f8c7d12ae2b143c38a7117a22a0447e85411942244447e8c99128224ec653823515ea2b9c53a83d714e626945584b7f8fc631f46248965163e32644c488a116fe31fc4fa8957182d2dfe6248965163e31f43f18905123b26bc56c8c99131231145f78957181d31f66248965163e318463e8c4912ca2c7c64c89890fc6247445e88a916fe326463e891d027a1bcc4c488a9117a1f8c5368c4912ca2c7c4ae8945120e260460b8c1515d6038c5a749078fc63264622881f135e24f449f8ad917e62a045ce8907194e1ec40808b7702762acc56a4b7f958a05dc36f8b7f173226044fc4b7f935e2b644828c99131222a43f18c4517de260460b8c1513ee0ecc5d58b4e93f327d460b4ad594e2248c5b64b9d993226246228bef1302303a48ecc7d14da32645388c451892259448e8c7d14da31244b28b1f15362c4c5ce890515aa2cc464c8905131222843f18a71188a26bc4fc8b4f01c62a7c60a89ff140e2a144de8bba95ab32645ce88790b8231145f78b8515aa31d248ecac512ba2a6c4a28b13123a21e44828bef170a2dfc64c81ef18e92dfe54088fd194231d40c78ca4923b31244b28a9b1626311440f8bf3123a32640f78c74923b24745404b9d94da311440f89af15b22fcc5ce8a81120a32644c488a10fc629c462289af17de1bbc57e8c0f18222eec54289ff166226f64978953137a2dfc6034b9d993207bc63a4c7d9892259458f8c6118fa31244b28b1f12ba1b2c64c8989115222f4624894d129226044498be7165203dc63a4aeb89a621cc4fb89f515d62e724c0c17d0d3e2d3a63ecc4912ca2c7c63089050b8231244b28b1f193226245388c45135e257454d8945162631f4562867b124a26046248965163e31f4622881f10f22fcc64e891d150126065f78b8515b221cc4a1886311fa26041028ab3136d326e1d58a7690c72a044538862923b24945388931126e2b1447e89670cf6288448e816d136d31e659a89ff140631e44804c9d9932327463a4c7d966232644c488a1135e31143f185c114e224945728bef170a2b6463e89f90c322d3c0718a9f182a27fc5048a07150a2eec4a989bd180205fc4b8890e9287250c4638c9a95cb249464c89890fc629c4622881f135e21e457e8c0f17e62fd45428c75193a2a0430c8953137a2c2c5bfc6e3089a2dfc5728b6c937b249457b8ac104ce002c4de8aff16fd212e425884e91c712f431b88a9117a31244b28b1f0fc61b2c60b8c1516b627dc4718c1d169d21962d88b9f186932665ae8c0912b92ad65528afa908724944b3854110862ad4301823f1931277629688c3101e28445d54c97927e24ec64b8b1495ab2a040f78c7c913b21cc44e4c7d9502228c43149f990e62b1445088ad0fc6134c4618b9913f227d45d080f11821218e4318a8098f307c44c74ca1925e323c470c08b02762acc5ba4b9f917203dc58148df91be23845cf4c97992e2dca645ca35138129c6624896514e2322c650887b10fa31e464a8b1f18c2070463e898915aa27744328ca118f231244b28c95163e223c54d8b1312ba322c63e898902a225144f88c6115aa27745108c7f155e229449686cb13ee262c4888b4f118e0c94593884f11fa25b46508c8b18f231f44c48ad513ba31244b28c95163e31844ae8151128a31fc48888c7164e213c4478a9b162627c44fb898b169e1e1c5388a6d0ad22b9c3138ca692db324444f8b5b081a31d2432c8650372029463a49f1882a0be45a74c7d989225946508c79192a2c7c63081c110fa21ec5388c7d13ba281c43281b9014a31d263ec88f189225946508c9515362c4c4548b1f18c21f8c4ae8c8b18fa25144ab89f11322305455789f701c62d3c4c5c0a711762eaa4f8cca11892259464a8b1f12ae31843c387e3111e29c463f87d113f627d44f889911832305c58988e5112e262c60e896c98f32d74604895c911f328443e887b191629c46248965111e31e44ee8c95163e31840e08abd144a2af45578c4912ca325458f8c610fc607046508c7913ba29fc43e887b115a29c450388a112c221946088c27153e255c0dc80f113d621bc5d08b9911b223445d48b6702e630940ee8ba7183628545804a25931231d45128c9f1416274a512ca25164e) (ReplayFast.packedGroup 6 0x66424f8b8b134223cc62c8b4118a231544ec8a9c94872fcc5214c8390fa21ec4454bdf8a9e0a8c4648bdf17252d5e4c28b0d16792b9e57884bf14e30b5c519cb3309592bc625f8af09193153c4644a43948631d25fcc17d169d290e42a8b4117122cd432288bf134214ac23d8805148631945c14b87923e12fc4cb485d943e06a442e4ba59406309a464c2a314bd2cf65f184ab17ce251c59e48c5918a23245d249ad935a2e1c5fc8ad9185932662cf8c129813248c51d8aaa98ab315456f4adb98aa2b6a540c84f164e24444634c45988a2a045ae8c0912b92a065c28a81193231d4440887f146532665f78c9918e92b3e2c6859b146e31244b28c95163e3184365889914b22b3c542889314f6300264cc9af15b221ec43e8a3296bf195c4608c2298f31df4461837f068d226644c88cd119e30dc5868b4f0b0927261378b989133241444c4c439182310a44cc899139231e45af8c991392212c55788991892259458f8a6d0a8215a46528c7512ba318454d86cb162616c45cd89f115d12d7e44c8c991392212c5578b5f18f3326442588fd18f224b45388a35136e2a940038c79125a29c449989ba96bf31244a6894914da09fc2a08569128a329463a8b0d130616c44c288a50d962e7c56e8b3c939332644e4895d16be25141af8c7496bf32644e48a9b189225945af8b130de632945368c79113224b45388ae7000e2a945ab4ae798f222644968a3514e224cc4dd4b5781162db25afcc4912ca2c7c6308b5716bd2e6e624894d129230d607b8c34939331244b28b1f18c231e444c892d1892259458f8a71188a26bc4e4895d15362e6c5738b1319062b1447e8acb113232646248965163e27244d78c4512ba2a6c5738b1319062b1447e89f117361e1c63c892d14e21f4463f89fb112a25ec4f48ca5177629cc0458a3710ba27445ba4acb95b22fbc5658007154a26da565cc99135e3114565889918f224b45388a37126626ea565cbbb159631d2641c8bd0d9631244a68949114a320c5a7852d18762f9c50b8b2895cf22645388ae710c6001c552885890c722644e4878718f224b46248965163e32645388c45135e218c64c89af188a27244e6878718f222644968c4912ca2c7c64c8a71159e327c4ee8b4f09f6328c63a49cd97762b2c63a486397de2b643e8889517762b3c5428c9f12f6141c63a4ae7973632644d78c4513921e1c44c8c7914e22b9c64c8c75193222645cd89c910c6001c4e68c8f194a20bc4e78b21154a16345628a7916312b9e5f78ad90fa222545dd8a3715ce163463a8c79146e2b1464c8a7114f225ec54289bc95cf24b449989ba90c732643c38c79113231244b28b1f14e2218c64f89dd169e13ec6518c749737326454d89af188a272436587870c3622646248965163e2e6c2a085691626329463a89f113f62b645f7823515ce2bd42968777169e01344d48ae89737326454d895d135e31144e486cb0f0e0e5444c8c4912ca2c7c4a68949158a2e6c45e89f112852e6e5898491194a31d45cd80070b1a20bc5528b21139e29e458c8bef15b21f444398b2d169e230c1a3815717ce2ca25cdcc99113231d44e4878718f224b46248965163e29c462289af173621e43c38c79113224b46248965163e32645388c45103e26bc2488ca518ea08d45658bf5159e2a145ce8c9e97372fbc56c87d1112a2eec5cd8ace935315d44d449fb93e222f43c387d118fe2bd44fd862718762d3a58cc78718f222644968c4912ca2c7c5388c45103e26bc43c8235012e2b2c5fa8a3715ce2c645428a750a5a2d3c65188df14aa320448d8aed180228ac0bf89db121d29e653c8a73089e24445d88aad128224ec5e28b3712e22ff24a1c8a5189225344a4889317ce2ca407b8c74978f04345e349c992ba251463c8899125a29c44e488fd04fe250c0038aa5136d250e44c8c79125a29c44998a351375272664c895d128a2a6c3658c79113224b46248965163e2b145af8b13117a22944e48943113a001c4e688d5160629bc63a4b7396e6326c5bc4b57913229c45ab8007154a21625abca7118f21fdc4968933181929be624894d129203dc61a48d5927a24fc53e85b1194a022c5354943914a31244a68949150a15641a784011126321c3808c34913b31e45388a351381272656288a5189225344a481bf18ea32942d88b9f18692d7e64c889918f229c462289af0c321fdc43180070b1a20bc1658b5f139a273c5e483e9191e272463c87f7113218644d78c451892259458f8a71113a250c5dd889517b229d45a78b7316f2235464d49c995b22fbc4e48a710c3231e43fb897512e22ec44a18a6f14462d5c5bc829914ed27265dd8acb18e9250e63c8c9914e228dc4888bc50352287c42e4863925a24cc6064c819616113457d4b85920a2e1244cc905113123fe0e48a94913332645c28c45135e226464c8b85150223fc63a489997de2b6463a887d10f628cc5404b9b950a327c283897a973b141c5734c83882a0c945ad4ca38a0e1d645734b85988a2e146418ca298f331e446688cf186e2c345a7858498f331e45ce8c4912ca2c7c64c898917362abc4508c6112ae1f8c60b8c1513ee27d40718899169d31e64828b9d10f231244b28b1f193226245cd8aaf114228346228c8d17de2e144ae8c61128a1f8c63c8a8110d6320464c8b9b109626245ce8c4912ca)) (q (ReplayFast.packedGroup 6 0x12c445b8bb693c722fc5938b8d18b221144f18ada91bb212445f8b27171a14dc1948ad111ba127c5c5899b103e2ef40528c74967b230c46b834698d7150c6358b3d169e236c4c648b794f622da5a4c90d1212316462a89b510922d0462e8b1d0fc62d245f44b3d83222cf44e3c8c11741262e45f8b27171a24344848c5918aa26d44988937126621145218b31131614ac63a498b908e2b6a5a4ca59041625fc56bc8a117492fa651d8a5717ee2fa409f81fd16422c2a5f4cbf7027e31c24f1c52b13a9268e3ca8c6e94c7321c5048c17153e298a544c8110ebe2eda5f0c8bd114a2f82477cb8f189223bc5448971134523be4868909117e23bc4da4b8f921a242445f88ef1539231e62a8a9c91df2c9c62a8b8d18b12a265448a4311de24cc49b8931108d2a264778a89118e31245c789e3148621c44248971117e31846398b2717d22e3456b8b4117122cd45a4898b12fe271c5ab88a118922e3c5f488bf164e2e3449b8933124629745788ac1001631d4625843116c5271e3e889c6969331245c78be915ae25c452c820b099e25fc5ab8b490fa22efa4e3cc6d16922efe5df83e7138d2a2645f853706522b4442488dd093e2e2c4cd881f164e2e345de80a518e92aa649184bf146a2aa2463c8c7171a22fc59348c7918e23cc4d08c5918aa26d452188ef126624dc49888478c86248c56288fd144212fc0ec83ff16662ed42c98737138531ae6358be2918f21245a08c49171e24444638b89166a23cc4d08c5918aa26d442388ef14862a24498893512e2318463789a317d231cc56b8c15189225c44d18b8f17d22b5c42488ef0416133c4bf8b57169224a4424820b12fe29646078935126223cc4d08c55136a24444638847148631d41af8a3b154629cc154844f152a2b843f68a1f149d30564c5897f11421bbc60a88a118922e3c5f48937126624444638a5d125231d42188b631896002c5608af0982b2d5c6368b49182a24a451d8c7506be2a8c53982a9089e2a5457087ed143e301c5134b63947624a453681bf0c322da45b1864315e22b9c2d888bd05ae2c845e58693181621744a38ae1165203dc5cf8a1915a601ca4c5c933146e24b44dd800716422bc41be8c7496930aac2288b48932322f425e8b5a9513212429b832915a2237424f8b8b1336207c5de80a518e9312e3218b6c91372b045204bdf94622f7a477c8ef171a22fc59348ef91e6268462c8c55153a211456d852b18e9293e5b88c0794421a4c09a8b21145a301c527869911dd224608d827d1122226a451c8a30dde30461d28c10915b230c5d04a638032298a4ebc97316c3161458648bb946a300a521ca43171a22fc5934987914a261c3658c7b081a224c57488bb11720c945b04c6d83aa08e46364bfb874a0d146364bf392ce292e1c38b6e9347233446789a3171e22bc5258a5b17e522fe48888c690a303540388c62984f2fbc3ca8ad899330c1464c8c2697db29cc59383290552113c5f68a8b0fda287c5b84adf91ba127a62acc5510a22b7a5f9c9471651290e0cc849f1716290c40f8645166a2e245a089bf1335290e4d088f314862fcc43d887d117e290c0528c74917f2a7462a8c590b72043463a4c598332127c5c58c5118b22d02520c6f5105e29025f9ca43134223cc5f98855168222fc5c48b350c8a2fec52180a518e92fee54e8c5517f631942dc810d18e9290652089ba950326145864bcf92ce2ed2521c199093e2e2c4828bbd14862f3c5408b41137e3162540cc4915022abc4eb8855126624dc49888ad11d624544898c2f1332312c4b9892311fa30e454d8a3b180e166c5608bb5001620bc4b38b81162630c4544897512e231ec4528c610fc626440ea89f7182a262c0718b4e951325fc10589ba915b24c449b893313ae215448888c710fa21e445689a111e62a045578a8918a22c746298c55124623f454e89b513d621bc3218c75158e2fdc57d897f1142280c1be8af115ce166c16b8ac1144212fc6048a7d00162ed452c89c3113e25a46138a6d0ad22cbc08d827d16d2256c5e08bc31136215c53486530fda23fc54c4bcf920a2ef452189a111e62fcc42a8b41117e2f3c47589b5161224444c9899912e630e454d8c610d9630b442a8b4117122cd43228c6512ea25c44988a8111fa248c6178913129e245c4a58aaf18ea2e0c548859b15822ed4005889f12ce2c4c4528b81186231ec2068c3511252f3e42a8b41117e26844798a81179e28dc490893318a2314c62a88fd041626d44dd864315692f3e42a8b4117122cd445f8911134223cc5408aaf12fe22844998937126231bc62e8c5110fe1bbc58e8c5318aa231c49188fd153a26d43218c7506fa2b9c5788a21147612fc604859b05ae2b045a38a59176a2a4c005896918e2270c4778a03184e15a44ad8bcf16d22e4c04b8a550fda220c0348a9495f7082c5308afa958f28c4151864311fa248c4ba8935126e24cc56388c896af2f8c5ab88af18e52e0647e827f099e26da5c1c8eb10aa2d0445f89a1170529865528a37000e26ea547ca8f003229825c1c3d306fa2e0a584cb09108e21345c04ab5956a001a563cbdf03fa2a945ed8bdd13862b1c256856912b6302a5decbbd177221545a08b89166a1914565887913962eec6164acb989e2fd46164a439342290c56589bf168231d44eb88eb10fa21ec4454acb90fa) (q (ReplayFast.packedGroup 6 0x275c5ae8851128a329455785b11922309a652cca50d2a24f4613c9051889324655788a5127e2e144eb8851128a09fc648889f13ae2d7458f8c610d962c0c5cd8c74992323f448f8a21192124fe4eb8b5d127e309c5368b8513ae21444a28b5d127a2414622493f994a192463a493d955e247c44c8a59135e24f449f893b011623f461e8593106e002c0b68abb157e2b0455b8a6b16ee2c543718101031a2c2c6454c2793ae2d742f78c7499172eec6458c26970b275c5ae884b170a17bc63a4b8593ae2d744258ac5114a247c4288945170a2c7c44c8a5911ee253456188ed10fe096c2d88325194a2f9c5948c61138e21d44368c2b037e238446a49c7938e283c5a74b6198c22d845ec487f93ae2d7442588bd158a229458f8c610d962c0c5cd8c7490f726bc43d887f15b224145f7485190a22414622485190a22b3c56288fd155e24a44eb8b5d163e259457d84bd117a22a431b88930d96318257dc98912662bec0458ca5097a22f44eb8b1f129a27c463086cb15d201345f38b4f142e2ca2428c90510a12b3e5678bbd163e318449489d716ba226452c8b4b13ae2d7463a840d12ca2c7c63086cb114a16c44308ae9082a2d3a5a5cca50ad22d2c61d8b5d18ea23f44948a7f113229644a68949136e20dc0058aad17aa2ae45928bc517162f9c5944c3b80162b044aa4acf920a21424b2cb5d173631d25decb1f18c21b2c45289d716ba212c45e84bd177a275c5ae884b097a22f458f8c610d962294494894d12ca2b3c5568c3b11d125964828850977b262431b8893173631d2474c89311d22c945de4c3b93ae2d745cd8c7490a322644d788511775285e50b8c3a90fb282460949c793da271a440c9af110221f44828c84977b2f145f38c431651296e4828c44990b2fbc56c4c0d913229644d7894d1376303451b87f7177621446244911922222bc6428a5a9647244452d4c6396c2318a428cb6110a1315e5b08c5698932c8c624499b93362ef25e2c91117892eee5b08bba91cf24444734b13962625925f7cb6117dd2676488899c97eb266c5fa4c3396c230ca58fcb1f12c9234e5b08bbb135d243e48788d312ea321a487c971121d2eae5d5888515b1309e4c48b611132309c4d74c439066310a50eca130cae28724e2c9671389291e523896315e527262ec89c8925f24bc4e1891b149530ee2968c3a938305444e04b8b943222e43608af981ee308a623c58f188d279e17189e707ae28644b74955947630024d3c9a712aa2ce256fc0a51361240e3ac890295b7248c25f8aee9897133c6254c479172284c6234a39947215644e049b393662b6a52dc99d161a12aa594cc49116a21244a48b2892cb31244b2884914b622d2632cb6118c9266e40f8b6196c22b7c4cd4b85970a212256fc8b306522b4456f8af913ae2d7256fc85b15be2e2a459c9d7095624444ce485b9162216c42488b5116625cc4ae894709562c5a4b9c8b312ba2f9a5b0cb6112e623e25b0cb6111f12c6e58688f991f22c6c42448c791e626844634add928e2b72424c905109223bc59a8645171e31246178c5d11e2245452188bf15021f8c1ca86cb12e225d44cc89d718722a6c5718bb1171e31244ba89d718722a6c62e899912e224c44998849185e23c44df8913129e245448b894b11fa31d44948b0b0b360b5c5608bb516662f2c005896717022c4c4d68c31186a261a5d8cac5124628ec585859b05ae2bdc5608b2117622f241f4826700161a4c4c788a113ae1f8c6168a59099e30c44ab8c17181e27d45f78c7f15b1263e63a898f114225d44eb8c39153625c436587e3185e30b44a7894b14da2194618895718c6303c4c58b4c931f263c4a98b6d10ea08fc0458b69187e2f844eb897112ae2dcc618885d14452f865f08c79162628245b7817f190d31e656288a113ae30b460b899f18c62d3c6188c7910ba2b82631c23903aa318a5b9c97513ae2a144ab8b73186126b60ec85df0116302a571cb8f117e2c9c5c68933109223c452989bf122a25fc571820b146e26ec0038b211615212648288ef166a19145c78c2d177623bc59a8645171e31d408680a51091262e5f787d115b1324e4548a9f1926305a613c6db184d2fe64548a9f17f2305a5ecc7e3140e228457e8bef15b21e545ec8a9f169d219653681bf0c322da44328b1297e330b45f88aa691e32414478499594062652478cb8f11e223ac4da88f518ba30ac4778b350c8a262c63a4bf197e221e44d64af5915631ec5a2888d15e9262e295847b1091317648288ef166a191462b4849985a21245f78ad910f621f42dc484990fe22042dc48ef971e26fc5c48b41171a22fc5934a81971e31246178a811872318458f4b8f92ea2e3a64cca0319312e3e4828b8e938b19ec4e24b8f971e23bc1ca80c10fc6275c521884913d621c44998937121a24c4484893512e222fc62e8b27163a31245c68c59168231545c489b5166a262c56288dd13c6248c3218b4913aa10c41be8ae715e2288451d8c0917d22aa42cd82d715ee2b04590891b12fe2ec45e48bcb07d2002c3498a0d11420c145d28a031896304c6368a6d150a217c4628baf14aa1fb459e87e3140622841828c13141a136c0df8be318d605f46264b3d94ee2cf4635861910ba302c511894716d60ac41388b1114592ebe5d784bf1216289c42b8a2b143e29cc533895b14ca) (ReplayFast.packedGroup 6 0x27664ec8c6e90d32c6c4488b0f11e6268462c8c55136a2a6c5f3880b120a315c42a8b4117122cd446389b310d22fc458e8b3b11660ca449b89331336295c4ec8c6f179a29b44be8a3b123e2e1c16b8b2115ee2a4c003826718e230444bf8b0517ca1d342b587b5189a07e41c38bf315ce213c0f68b5893372c6c4828c591336231c33389b2930f2c3c45384a714c522c645880f7130d22ae4488c1f12e225d463d8937126622ac434856b168a2d6c528841303b126165af8b1b12f216640fe898511ae288451e8a4511ce24c4482893510b62d441948ad114522a14348855916262fdc5c68b070b1e22e45c58c2314022a2c5c48b97166a287c56f4bf7961e2c6c4828bf1163a24d44848931121a24dc4998a3d11622d0462c897f171231544548b35136a1a644298bf71406265460b884717f626ca429c64b10a528a62cc88d7147a29144828bf1163a239c1948ad116a222c40038a29134e0ee4325895912be28045158a4917f2241449b8933091a0ae42a8800701d61a4c4958b0517fe166c16b8af7159a2ccc1338b7b138a18642df8a2314ee12b45b588fb16e22d925fccb1311722c1c5a08bf7161e2c6c486890918b231544da88b116822e2459a8905126e24cc48f8bd3160a0b5c4bf8b3314062fe42568bfb0c8626ca45ccb5f1172163c57c4a45948a076c59c4b51900a2b342cd88b491272c6c486890512122a745538c5498472d7c60f8b0f150a1a442ac8b13165622e407b88a91846224c5a889f70bde304c0a18aae930b28f45e9859b159a28f45e98ac100162bdc13382710b5a1dc44bc8b3b000e20144c289fd133a163c0b58c7318d126765af8805147a2f4c560800b15ee099c48f82710b5a22c44ce896b16822c8c5a183290c862d4c42789ab15162e2c5898619125d2616402891f11622b144c28b13133a22bc5a08b4311fa2332566cb1b121a24245d9496b96be16b43b88599171a2c1c5f5896b130a2c4c45c80f71716308c5458a0106522b34231891093fb27f413885ad0ee225e459d8b3111820b8c4ce8845171a22bc5838b13014a0e1c5bd8a6d0c322c8c1948a8b0a5631045fa89b2908b21dc58d82e310e2230442282710ee229cc45889ed16822c8c5c48c4f16860ca459a80a513be2704634897f1432228447a89e518dd2d0e58d8c51189e199c4d948af96be2e345838b8b151631ce5918328933b2b444ce832896a723f4466c64304fe270a467c2d916bd307e3658b5e96c31e1c5af4877844a2d7a4fec39516bd2c3e3f18b5e974707045af48918b822d7a473c91111cd30464538c1092fb25f44d94985924a2712424c71110912c6e54d8b1a91eb23d44c28a07141a22445d18b0f13fa062c43b4b1f963e24145b04bf997f22c7a547ca8f163d2bd658f862f0ad62bd2649cc93163d298e5318b1e930f2c7c47a8986990f321c58f4b4f969e2c7a4abc957163d31ee63d8b1e993f327c58f4a9b91ea2a6a4b5ca4512d60e7c60f4c85920a321258fcb1f11eb23d446788cd169d301634c8c0492fb25f40d1826b16a5235e2318241145126164c287e315f930865fb890518412e664c287e31142281c3ca8b9911ae305a56bc9850fc62b5a608ca03031630424c2c985115e31ca634c5ad18d125ee4bd888916852dee5bd891916f9212626788ea916b28f45e94a89946a2caa4f7c59b13dd296e52d8a8898b3296c62c499b94b6266a639cc7311692f5e52d8bd697cb2f94424495194b625425c8ca5b17212c5e58b88489437296c50d4bb394b62eca626cc4d11692d0652d8b4092ff296c4bf4b5f916a26144578c7292df1d7c5f34c21963a2fc2550c1f917cd303e11c8c0e92f325e442448f58b0a22bc58f48eb93662a9c62b88eb11ea30ac5504ba398422e8a457c849115e25e659d897917cd279630589e512dd25f64d98c5504d6068c4be4aab92462aaa509ca1302ae2d7a435c86b139132664508c9893df28ec4948c0090ef21dc4f74be7916a2c345f34b3b961a12aa42dca5b10b622cc59d4a5f926a24cc52f890098e323ac6384a478832291a423c847155d2fa64758be897e724945f94a31946223224e4c9e51391270649689c097a7247c5e94ac992522b224cac8a113292fc65f88c5a954f322455348e7933a2b7447348b5916a21264248a5b94b622045898983186e2a6a440c881120a3112504ca09028a267a440c88113ae30da440c8811096251448f889914b226bc4a68b1f126624144eb88bf18c232345ae8b2705b22cd463a8b8d0332127c6248905163e31843f189d716ba220451d884b128a2b1444c8a59135e18644de8a850fee1a444c4890f114228244cf8c13169e221c4618a1117de2eaa624cc4918c626246148c0d1202001c2c68b2114f2255453d817f121e27745a787cb120525de48f8a2f12ed22fe4eb8b5d117d22064408c9518ea2414469887b178d32564eb8b5c9097251442589d716b925164a28967192a214447e89291442226452c893712622ed441b89b6928b296c4c18b13186e2a6a64ac8510a823252428c9051889325664a8a5b15362c4a52dca5b13ae30da52dc9d716ba296c4288945184e247c5c28b8102da2adc44c8a5914fe002c5ea8949129a2b044aa8ab9147226244548c751736329445e893f163e260463086cb1125309e4eb8b5d18ea21ec44089af120a2f1c5dd4ca5970a)))) (q (q (ReplayFast.packedGroup 6 0x26d42cd858d07b231546288b2b146a24e45828b5512de30025c6cc4d15362f9c4bf8a9b1676251c58b86991582002c16b8b33125222cc1948ad112ea25c449889371266211c32184ad171a2fac5a98b0711622f925c6cb8d12fe22cc194842b16b2229454d8b3b128e2c5c56886f3160e307c53e8387173e2c4a495ca9b126e24cc4958be715420e1c3a88bd311362b6c3218a7091372a6c550892b119e241442d8933100a2d0c5958a3511352f4e58d8a9b15422f9c42d8909121a2b344da859b18aa2f4c5448c50954f2c6c4868909120a2a9c62a89b5126e24cc449880b070e12b432188ea91272c6c48288cf1362199c449489b9136300a5a7c69f02fa2d3a467c97f119e2124402887712e225d454d8905155e22cc1948ad1160e2cec48f8be5137631344928beb12ce24c449b8a21170e166c5da88fd0a5623aa467c97f171a2c3c467884910ee25c44ba8a9b155e22cc1948ad1160e2cec48f8be513763134492885b093e24cc59a8b8914762e1c59089350d26001c4808bed19322cac49c8a85193e281450e8978909325fc43b897112ea2a6c55788b306522b445838b3b123e2f944dd8c4d124a2b342cd8a3b1542300248fc91f10922e244b889751152321c4998a83126a2e1a541ca83146e2484582800716422e1a48fc849171225c44ba88a9190e24cc566859b0b1a28ec48f8997160a07c454148a992de22a249acb1b126a24244868933176521264bf8b1b11660ca45688b0710ee2fac4828909121a2cd44498aa70a5631544248c0911d525be54d896e91532c6c484890d11522c845c38a1a91532a6c4c28be6950725fc5878b1b150622cc1948ad110ee2fac557885b093e24144ba89711212243459588a114c626544548a5912022cd455388eb18aa302647e8c09136926565878a8312ea25c45048995152f2a5c547487792fe22cc1948ad110ee310c402852b160d310e5c68c4311660ca443b8a3b143e2a2c54d8b3b12662b342c68a1316be22445b08909121a26d462a8acd0b1a21b44ba897112661d3443583d7190a2bd44908c4d12722a1464f86e512f5284e5f289271609310e4548876943f2a6c50f894717cd287e58d897f16be287c459832915a22a6c59d897512e224d44848931121a2c5c6218a1b160e284c6438a4914422e5a621c97f11660ca45688805160e14ac43bcb8d12fe2d7c459832915a22a6c4ba897110ee2a2c6218be717162c6c51d8a21143e24d44848931121a29243af8a4d172e2e445908c049717321c5098b0698872a6c4bc487792fe2d7c43b8a9b12f2310c53d8be711660ca45688b3b12ea25c45838b8b142631346438a3b125627bc2868c0113ce2c844c28be493df241462b8909121a201454e8acd13de30aa454c97f11660ca4568885b121224344548b2b114e266c5838855186631542958a9c90ab224458d81ef10da241462b8855121224342958b45153a11ec4338c5518ca2a1a456cb4f01e222b24cdc97f10b622a459588b306522b444cd8b069767166c16b8bb3152628c24cdcb0f16362abc453885b093e241462b897512e224d4484890d1266266c59a852b100a2a745668b91190631542cd8371190a30cc60888a314c624044ff81f110a625dc4088950933714ac44948a992fe22cc1948ad117122cd4583852b11252e365c6897e98cf2d7c50688a918cd25fe58d8b0f12fe266c4d088f3126624dc498890518b2315c62a88c710aa26d45a08b89166a2fc46378afd12ae303c4234afd96362c3c5c48b3515fa313c54d8b3b12ea24d449b893314a62f944248bdf1842248c4ca8c4b11962d3a491c64312462b145a98593166607644058be697e324c449b8933108e2c6c5878afd189e2a6c59d8975126a24dc4998bf114b207545f28bdf1842265462588cb169d2fc64828bf1163a2b5c5f44c4b8c862a6c49b893312461a7c626861918962f9c2c9880b070e28ca465cb0f163630844ca8a8515362cec5f28afd189e25d44b8892311962a5c0be8a8f189a28fc1388619148e312c58b8be7106e2a9452d8a2897bf190c49182a314622f7c0fe8aa517b62f745b684ad0c32302a57ecb1b17122cd4498893712662bf46378b0f17122cd44d18a0713be24c449b893310de2e644234afd961e2bf44234b9991422e6454f8b4e93472c6c36d89a292ff2c6c4cd89a111e624cc49b8931120a316462b8c55118e21544da8b4112fe2aa45d18b1b17122cd4321890515362cec49b89331246276452c815104162f944d889df17f628d449c8c9f141601ec4dc8a55159212fc16b8b4717262ccc256895b17cd2aa64238c4d11660ca454d897512e224c449b8933146a307c45286431676248c5108aa9159212fc0a882d715822f94599800b18f612b453e8991137626ac47e8b951386227c5368b5a93572b444d549bb916225e25fdca35000e2c8456449d992662aa2605c95b0eca302a4cdcb1b133626844798933120a316462b8c55136621544da8b4117122cd44ec8a5917f625fc4908a371376001c590897d15e1276654d89791636241462b885516822e2459a8c59118e26cc4ec8b1b10d22abc4608a9b17ce31644d9899b16362c3c47989a118b231544da880b120a315c42a8b4117e22c744638a9b167624dc4998a571476247c5c382d716422a4c599800718e2177c608838712fe313458288ab17c9) (ReplayFast.packedGroup 4 0x24ac4d88a0718ae23f44ba8971121224c44868937144224a45eb897f100a26c4459832915a202945834bd797ae26d45ca8c5512ce313464986db0f2a32124caca9b06d22f9a480c901132a321a4d8cb1b161e315c47e892b119e241442d849f12ea25c4484890d13622eec59a8c55136a211c4868909120a233c5dd8c55136a315c4948a2111fa24c449b896f18be166c5e78b8c908f321c42388a1132a298c4808a59145e2aaa423c90d121224144678bbb18aa26d449889371266211a62bc92b119e241462b8a9b12ea25c4484890d159a25fc46788b306522b444828c2b12fe22cc1948ad1014a2c1a615cbbb136614ac5834acd900a2a745668c551856166c5dd898712de22d45f3492b92fe2d7c4958c4d119e22cc1948ad115362cec42d897512e22414499893915de20145828b1b15de201449c88cf10b6249c5958c51189e199c4d94b05960a251c58b8b43165628d45208ac1117625bc5838c47190d2d0e40288cf16852c1654d8be695df2c6c49c88cf10b62424482890d12662f5c4da8c5518a22cac51a8927148124e658d892b12e225d442d8909121a24cc494893912fe2d7c4958c4d11660ca45688a9b167625d44b8880515de25bc6438b05128e2c5c6238b06960b2a6c5f34aef925224ac54d8b8d15de1a645f34939959a)) (q (ReplayFast.packedGroup 3 0x2fac4868909119e315454e887113d624ac56288a1141a25d44b88c8710fa282445648cf92fe22cc1948ad116362fac562892b119e241458f8bba96772d7c4bf8b1b158a22cc1948ad117d62a6c59d8947162e230449588a113da28344028871174203c443e838718be2d7c4bf8b0f16362b14459832915a22fac54d8b3b128e2c5c460892b114227b4506880510e22e84078887d147a202c42d849f126e24cc45a82d716422a4c59984ad11f6297c64c898517c922d658d8ac51256216c24f897512e222d44bb890098bf317c59a82d716662a9a43ecb0f12562c6c56288a112ea25c46438a09152e21f258dcb1b161e) (q (ReplayFast.packedGroup 2 0x307c459832915a22c6c5f5890d1212233c62a8a9d10e227ac4da892b158a228462688bd18ce096c5ad8c1f12fe2c6c56288b306522b445f5890d1212233c62a8a9d13d624ac4388c6704b622f44508a7b160617bc5834b5b96b62d3c4954b5b96b604f44d98b8d15b52c3e4bf8b0f16be22cc1948ad11636) (ReplayFast.packedGroup 0 0x97f124a2c3c4ca890d1212233c62a89b515362cec5f3497f92fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000100080082001000010000000440040000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000100080082001000010000000440040000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
  have b93 : plus l z d 93 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  exact peel_all [9,34,58,90,102,106,136,156,169,175,187,200,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b45,b51,b53,b68,b78,b84,b87,b93,b100,b117,b121]) rfl
