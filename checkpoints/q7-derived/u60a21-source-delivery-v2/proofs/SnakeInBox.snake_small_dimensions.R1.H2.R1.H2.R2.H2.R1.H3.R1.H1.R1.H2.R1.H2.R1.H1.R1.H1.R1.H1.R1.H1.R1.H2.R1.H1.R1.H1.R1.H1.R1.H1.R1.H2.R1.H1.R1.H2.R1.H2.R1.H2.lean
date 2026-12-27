import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1267728283084220669928156954752)) (leaf 55530505150469)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 107212249784323)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 123708011454623)) (leaf 140204578857083)) (.fork (.fork (leaf 50601672770) (leaf 29139004465157)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4505987)) (leaf 55401045)) (.fork (.fork (leaf 4571573) (leaf 47437449)) (leaf 54680061))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 451026428647)) (leaf 58384685)) (.fork (.fork (leaf 130303739076653) (leaf 47832447000599)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 26941055115281)) (leaf 4391263)) (.fork (.fork (leaf 31339772813353) (leaf 51550335)) (leaf 4456865))) (.fork (.fork (.fork (leaf 4538837) (leaf 140200686117023)) (leaf 4440573)) (.fork (.fork (leaf 127007083520135) (leaf 132507057823917)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4342021)) (leaf 54494462076)) (.fork (.fork (leaf 53795217) (leaf 812149115899509319876720754696)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 476933612333) (leaf 56154801)) (leaf 58383297)) (.fork (leaf 70926621089897) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC false 3 2 (by decide))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4227453)) (leaf 136905372803273)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4292989)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4276485) (leaf 4555259)) (leaf 57088803)) (.fork (.fork (leaf 141304358969569) (leaf 135805726941411)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4506027)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 124802288099427) (leaf 48934106112023)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 40266702889)) (leaf 469282267927)) (.fork (leaf 141303956250817) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 54628696190)) (leaf 69826572574767)) (.fork (.fork (leaf 4374801) (leaf 457335431929)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 470893077275) (leaf 95118293082253)) (leaf 106114751766673)) (.fork (.fork (leaf 136904298930329) (leaf 657)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4465183)) (leaf 52229017165851)) (.fork (.fork (leaf 127008828317795) (leaf 53762445)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4440523) (leaf 66528037642341)) (leaf 1030033819615609697566438064160)) (.fork (leaf 56908557) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 1104319288916514748262167855166)) (leaf 4342047)) (.fork (.fork (leaf 4538769) (leaf 447939044063)) (leaf 4571537))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4456895)) (leaf 53332690001951)) (.fork (.fork (leaf 53330676293663) (leaf 836910939368709853920291733522)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 59930430972003)) (leaf 114912724033613)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 137996964618331)) (leaf 4325655))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4358523)) (leaf 87421443301511)) (.fork (.fork (leaf 631) (leaf 50042823)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54319569)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4325683) (leaf 445120127705)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 48934106603545)) (leaf 43432789811215)) (.fork (.fork (leaf 439213826761) (leaf 7129)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4292961)) (leaf 29140078370853)) (.fork (.fork (leaf 4530727) (leaf 4268551)) (leaf 4555191))) (.fork (.fork (.fork (leaf 43756789853) (leaf 57990033)) (leaf 4210959)) (.fork (leaf 473577759523) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 767577834835439091427274178582)) (leaf 65426780905495)) (.fork (.fork (leaf 44535523156041) (leaf 53328528744465)) (leaf 56138415))) (.fork (.fork (.fork (leaf 673) (leaf 53332555735117)) (leaf 87420906365063)) (.fork (.fork (leaf 443643552467) (leaf 4292941)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 452637237995)) (leaf 99517413531813)) (.fork (.fork (leaf 4391295) (leaf 112707257475149)) (leaf 4243739))) (.fork (.fork (.fork (leaf 56367819) (leaf 57072417)) (leaf 673482905652376172523805573128)) (.fork (leaf 931005867408065628105368862776) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 827006209981051255601953849358)) (leaf 54532587)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 577)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4243787) (leaf 708149458509379421723259224078)) (leaf 120407194820635)) (.fork (.fork (leaf 4325697) (leaf 585)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 43433863553039)) (leaf 4210987)) (.fork (.fork (leaf 4555179) (leaf 4588033)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4424185) (leaf 970595771292620742025836265480)) (leaf 30238650343447)) (.fork (leaf 4424105) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 62129856700463)) (leaf 4276533)) (.fork (.fork (leaf 4391269) (leaf 14844950634499)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4342045)) (leaf 124808194449539)) (.fork (.fork (leaf 53332689936415) (leaf 54843921)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 112705109844037)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 53205321) (leaf 46734412161093)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4374829) (leaf 26)) (leaf 4358525)) (.fork (.fork (leaf 413172409089) (leaf 55531042086981)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 812149115899473287231209766920)) (leaf 437603017411)) (.fork (.fork (leaf 88521357598865) (leaf 461630923525)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 53331750363153)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 4407695)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 70926084087873)) (leaf 645)) (.fork (.fork (leaf 106113677861009) (leaf 69823216607263)) (leaf 4325657))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 49125207)) (leaf 70927023743073)) (.fork (leaf 112711552868493) (leaf 4440565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 55417431)) (leaf 35738356211759)) (.fork (.fork (leaf 136901614280873) (leaf 42334217674757)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 42280214599)) (leaf 56171187)) (.fork (.fork (leaf 56187573) (leaf 110512261243017)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 70926889607277)) (leaf 4407759)) (.fork (.fork (leaf 70926621024345) (leaf 5021876)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 35736342749209)) (leaf 66527500640329)) (.fork (leaf 138004481728715) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 43354087511)) (leaf 4309265)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 85221748859011)) (leaf 4358451))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57809787)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 120406926319643) (leaf 1030033818471898054197563752480)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 66527500738633)) (leaf 46732801122309)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 138005287166179)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 55630449)) (leaf 4596271)) (.fork (leaf 123709085196433) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 132506252353743)) (leaf 4432411)) (.fork (.fork (leaf 109411004637315) (leaf 141303956299993)) (leaf 4358453))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 54712833)) (leaf 35736342749201)) (.fork (.fork (leaf 112707257344069) (leaf 34637770743847)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 132506252353681)) (leaf 141304358772929)) (.fork (.fork (leaf 4210971) (leaf 72018481422339)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4588003)) (leaf 110512261111943)) (.fork (leaf 68727597867061) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 125906229502117)) (leaf 123709622493385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 140204578889967)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 84122774184073)) (leaf 114912455172233)) (.fork (.fork (leaf 132503030833297) (leaf 85218258296859)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 136905775440055)) (leaf 57645927)) (.fork (.fork (leaf 99515801968661) (leaf 4260167)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4522453)) (leaf 53942691)) (.fork (leaf 83022322917507) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4334095)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 851768033450251791294591041560)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4374811)) (leaf 136905775440087)) (.fork (.fork (leaf 4235779) (leaf 141303419248833)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 53328528793617)) (leaf 50796579)) (.fork (.fork (leaf 4522423) (leaf 62125695688749)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 54352341) (leaf 1163730740281207899548793618518)) (leaf 114912858317001)) (.fork (leaf 53332287348809) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4440499)) (leaf 4227373)) (.fork (.fork (leaf 51407077454) (leaf 52271319)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4563499) (leaf 47830836387863)) (leaf 4260161)) (.fork (.fork (leaf 123709085556881) (leaf 52631811)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 140202699579599)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4522451) (leaf 47055545)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4571561) (leaf 97318390276241)) (leaf 55056939)) (.fork (leaf 140204713140347) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 136904298930389)) (leaf 101716973494325)) (.fork (.fork (leaf 47832447049751) (leaf 4211019)) (leaf 1054795642494563965795006758954))) (.fork (.fork (.fork (leaf 4407763) (leaf 123709622395033)) (leaf 4440531)) (.fork (.fork (leaf 14844279480323) (leaf 47380054034)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1134023806189564056888371396682)) (leaf 4522421)) (.fork (.fork (leaf 623) (leaf 4522395)) (leaf 4301323))) (.fork (.fork (.fork (leaf 58384681) (leaf 1049828770395719859609753681960)) (leaf 4522491)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4276581)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 950815326183454880137596502112)) (leaf 35737953558581)) (.fork (.fork (leaf 53565813) (leaf 53332287299657)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 123709085573325)) (leaf 4587989)) (.fork (.fork (leaf 53823291506) (leaf 56515293)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 141304358969585)) (leaf 457066963705)) (.fork (.fork (leaf 4587981) (leaf 4366867)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 35738356146207)) (leaf 66526426882133)) (.fork (leaf 136901614297269) (leaf 112711552966797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 1119166712108022117865006071876)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 70926889525313) (leaf 114912724066501)) (leaf 4456943))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4391293)) (leaf 66526426865737)) (.fork (.fork (leaf 4407767) (leaf 135802505322663)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 140204578791547)) (leaf 5014110)) (.fork (.fork (leaf 444985893593) (leaf 23641312026627)) (leaf 57269049))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 139103322218709)) (leaf 123709622509769)) (.fork (leaf 18143888236565) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 55810695)) (leaf 86322065793051)) (.fork (.fork (leaf 4489697) (leaf 4571575)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1238016210762704572061983604852)) (leaf 4456961)) (.fork (.fork (leaf 4374813) (leaf 4587999)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 693292364427837482149534138376)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 137997233119323) (leaf 69827109511223)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 48453926946) (leaf 127008828350631)) (leaf 861672762837928402911926845468)) (.fork (leaf 48856629288) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4456929)) (leaf 37934560485379)) (.fork (.fork (leaf 40132468775) (leaf 123709085556937)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4292929)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 58384705)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 133606166782051)) (leaf 122606352326811)) (.fork (.fork (leaf 62125695672361) (leaf 1049843277800703140339202981928)) (leaf 55433817))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 124807791796355)) (leaf 629)) (.fork (.fork (leaf 437334549187) (leaf 4555257)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 62127843418185)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 107211712913411) (leaf 58219437)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 417736368909)) (leaf 639)) (.fork (.fork (leaf 88521223381137) (leaf 1262776220732490710621275799678)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 34638307647519)) (leaf 138005018599603)) (.fork (.fork (leaf 4440475) (leaf 61027123585063)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1257824460501553204927940493436)) (leaf 653)) (.fork (leaf 583) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53188935)) (leaf 4424149)) (.fork (.fork (leaf 4440533) (leaf 67627817787491)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 141303956250849)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 136905775308983) (leaf 57432909)) (leaf 66528440295513)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 69825498701903)) (leaf 141304358985975)) (.fork (.fork (leaf 132506789404841) (leaf 53332287234073)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 66526963769429)) (leaf 4358463)) (.fork (leaf 4473335) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 123708011454621)) (leaf 72019286728707)) (.fork (.fork (leaf 4243837) (leaf 141303956119769)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 46708883464) (leaf 88521223397525)) (leaf 4407743)) (.fork (.fork (leaf 448207512287) (leaf 138003542139035)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 42951385169)) (leaf 137997233119347)) (.fork (.fork (leaf 140204578660475) (leaf 18144022454287)) (leaf 55024167))) (.fork (.fork (.fork (leaf 58384741) (leaf 4489713)) (leaf 48588161060)) (.fork (leaf 130) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 463107498759)) (leaf 91818818592899)) (.fork (.fork (leaf 55531042021381) (leaf 46574649350)) (leaf 4596271))) (.fork (.fork (.fork (leaf 50198970428) (leaf 56695539)) (leaf 55253571)) (.fork (.fork (leaf 4456839) (leaf 132506252353737)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4407707)) (leaf 4571527)) (.fork (.fork (leaf 4358513) (leaf 55040553)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4325757) (leaf 841863304062557166928214507588)) (leaf 51944013910)) (.fork (.fork (leaf 52212482138) (leaf 4456849)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 5014111)) (leaf 68727329169461)) (.fork (.fork (leaf 67626206978075) (leaf 140200686117047)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 455724622579) (leaf 127004935774343)) (leaf 62129454227497)) (.fork (.fork (leaf 31339638497305) (leaf 732911281978543932467369508872)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 119307817394313)) (leaf 4505993)) (.fork (.fork (leaf 575) (leaf 4260135)) (leaf 4522391))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 140204444672215)) (leaf 136905372803301)) (.fork (leaf 4211023) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 69825364353055)) (leaf 473846227747)) (.fork (.fork (leaf 44964896879) (leaf 767577834835439091427274276902)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 53385567)) (leaf 45501833335)) (.fork (.fork (leaf 45636067449) (leaf 112713163448397)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 50467438656)) (leaf 53331750395977)) (.fork (.fork (leaf 58203051) (leaf 35736342732825)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4325659) (leaf 391829185223)) (leaf 4473241)) (.fork (leaf 35738356228129) (leaf 405521064685))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 440556167885)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 123708011454617)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4292893) (leaf 762606125262424593148619816980)) (leaf 136904835801289)) (.fork (.fork (leaf 29138736029701) (leaf 103916265447477)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 48934106505287)) (leaf 129208120270947)) (.fork (.fork (leaf 58384725) (leaf 57629541)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 450892194535) (leaf 66524279136309)) (leaf 4571547)) (.fork (leaf 935920755438411884356153589818) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 58384657)) (leaf 70926889525345)) (.fork (.fork (leaf 4407791) (leaf 4440571)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 132506252353741)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4374789) (leaf 70927023824991)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1247918824308831417896466317432)) (leaf 4538839)) (.fork (.fork (leaf 461496689413) (leaf 138005018534011)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 435992208065) (leaf 55237185)) (leaf 67627683438675)) (.fork (leaf 1228113899115946189564484649072) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 141304358985967)) (leaf 51129237069845)) (.fork (.fork (leaf 120407060602907) (leaf 4342041)) (leaf 48568083))) (.fork (.fork (.fork (leaf 4506097) (leaf 101717107974297)) (leaf 4530727)) (.fork (.fork (leaf 4522497) (leaf 106115288703129)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 475188568873)) (leaf 68725718556749)) (.fork (.fork (leaf 64328477483107) (leaf 66524279119897)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4571523) (leaf 50616333)) (leaf 53332689952847)) (.fork (leaf 1223161534422098876556561989742) (leaf 121506840682651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57252663)) (leaf 100615985488007)) (.fork (.fork (leaf 55614063) (leaf 62126769446957)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4506029) (leaf 4522393)) (leaf 58006419)) (.fork (.fork (leaf 4211071) (leaf 51129505521691)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 911196409186092210184164016176)) (leaf 127008023044231)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 86322064891931)) (leaf 54335955))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 419347178255)) (leaf 62128917192777)) (.fork (leaf 70927023611969) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 38521659407)) (leaf 4210967)) (.fork (.fork (leaf 453979579121) (leaf 4407755)) (leaf 4522465))) (.fork (.fork (.fork (leaf 54696447) (leaf 55531042054213)) (leaf 4276521)) (.fork (.fork (leaf 4309329) (leaf 112705378295877)) (leaf 52346716252)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 1138976170883411369896697168012)) (leaf 98)) (.fork (.fork (leaf 411561599739) (leaf 120406926254107)) (leaf 4571563))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4374835)) (leaf 4391251)) (.fork (leaf 4243835) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4276531)) (leaf 4473315)) (.fork (.fork (leaf 4292987) (leaf 4243741)) (leaf 250))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 132504104607917)) (leaf 95111849811981)) (.fork (.fork (leaf 99516339658901) (leaf 4571583)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 17044242358287)) (leaf 24740152582149)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 112706183602251)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4358521) (leaf 4473337)) (leaf 130304007577645)) (.fork (.fork (leaf 4588027) (leaf 4489665)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4587991)) (leaf 635)) (.fork (.fork (leaf 140202833862871) (leaf 4292891)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 985452865374135659451705769998)) (leaf 61026049810447)) (.fork (.fork (leaf 66527500738601) (leaf 87421711769627)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 48933972287513)) (leaf 136905372803303)) (.fork (.fork (leaf 55528894341157) (leaf 106115557138605)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 45099130993)) (leaf 4399639)) (.fork (leaf 132506789388457) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4260119)) (leaf 101716973658265)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4342039)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1158785629216065251710269030484)) (leaf 4309253)) (.fork (.fork (leaf 35737416622125) (leaf 118207768879239)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4243797)) (leaf 139100905971885)) (.fork (.fork (leaf 70927023349823) (leaf 117110136348821)) (leaf 4391281))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374837)) (leaf 141304224555201)) (.fork (leaf 76425118900227) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 132506789404873)) (leaf 132507057627309)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 44535522664463)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 441898509007)) (leaf 53332555767885)) (.fork (.fork (leaf 4432411) (leaf 33538661785629)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 945862961526514563876414799934)) (leaf 4587977)) (.fork (.fork (leaf 4292907) (leaf 4440525)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4538779) (leaf 53286355050)) (leaf 103915996995637)) (.fork (leaf 4227429) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 792339658304644129070137147424)) (leaf 70926084153425)) (.fork (.fork (leaf 134702591025205) (leaf 4227369)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 46977351692)) (leaf 139103322218701)) (.fork (.fork (leaf 112713566101581) (leaf 4571559)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 47782756376)) (leaf 4309361)) (.fork (.fork (leaf 141304224751841) (leaf 1247920940039705221737177874552)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 55450203) (leaf 688339999733990172990103502854)) (leaf 454248047345)) (.fork (.fork (leaf 110511187435657) (leaf 841863304062557166928214392852)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4456911)) (leaf 57449295)) (.fork (.fork (leaf 123709622493337) (leaf 53331750395921)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70927023743041)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4588017) (leaf 53332287348761)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 679)) (leaf 4506061)) (.fork (.fork (leaf 34636696870935) (leaf 4555261)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4407775) (leaf 4489645)) (leaf 101717107974313)) (.fork (leaf 99517816021045) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 84122371432583)) (leaf 61026049810471)) (.fork (.fork (leaf 4424097) (leaf 130306155323469)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 70926620958809)) (leaf 443509318355)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 1228113899115955198962762645616)) (leaf 4210983)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 134702322327605)) (leaf 58186665)) (.fork (.fork (leaf 4276505) (leaf 88521357615247)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4243717)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 62127843385361) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 139104933028021)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 4292909) (leaf 99509359386645)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 51132727140421)) (leaf 45631544647683)) (.fork (.fork (leaf 129207986053219) (leaf 4227381)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1084492905179650891422031331382)) (leaf 132505178546321)) (.fork (.fork (leaf 4276565) (leaf 99509896421429)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 438945358537)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384761) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 817101480593356630685620125706)) (leaf 138003407855771)) (.fork (.fork (leaf 49796268086) (leaf 1104300550529394713165380698174)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4424137)) (leaf 98416693764227)) (.fork (.fork (leaf 139103322218653) (leaf 737863646672391243276268879882)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 140203907735759)) (leaf 139103053652125)) (.fork (.fork (leaf 53330676293661) (leaf 133606435217507)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4407723)) (leaf 121510330736837)) (.fork (.fork (leaf 4424133) (leaf 4407779)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56335047)) (leaf 121509793341517)) (.fork (.fork (leaf 57465681) (leaf 673482905652448238364382052364)) (leaf 4473301))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4456951)) (leaf 127008023060679)) (.fork (.fork (leaf 641) (leaf 54499815)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 62129722662957)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 57662313) (leaf 443777786579)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4571543) (leaf 62127843434573)) (leaf 85214231765019)) (.fork (leaf 53959077) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 24740957921293)) (leaf 141302345244833)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 625)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 460020114175) (leaf 92919001391241)) (leaf 4260193)) (.fork (.fork (leaf 4325729) (leaf 437468783299)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 124808731320451)) (leaf 49305453)) (.fork (.fork (leaf 44535388905489) (leaf 121510330736797)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 911196409186092210183895384112)) (leaf 138004616012003)) (.fork (leaf 4538777) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1183547452611514839356069363806)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 4276601) (leaf 30239724216359)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 51910827) (leaf 39058595863)) (leaf 4325661)) (.fork (.fork (leaf 464449839883) (leaf 473711993635)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53689057392)) (leaf 47648522262)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 123705863938201)) (leaf 4538755))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1084509830141125496230477217846)) (leaf 52231030431771)) (.fork (leaf 55073325) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4260217)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 112706183635021) (leaf 103915728511021)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4309289)) (leaf 121509793849421)) (.fork (.fork (leaf 57105189) (leaf 1158785629363652716749034913876)) (leaf 112705109794829)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4211027)) (leaf 35737416605737)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4342101)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 85222151577731)) (leaf 53330676293649)) (.fork (leaf 396393145045) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 476665144109)) (leaf 80823433846787)) (.fork (.fork (leaf 130307497500845) (leaf 70927023808609)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53598585) (leaf 55974555)) (leaf 439079592649)) (.fork (.fork (leaf 53332555767837) (leaf 136904835899561)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4571553)) (leaf 4407731)) (.fork (.fork (leaf 141300197695649) (leaf 643)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 69827243663455)) (leaf 400957104865)) (.fork (leaf 4210975) (leaf 1223161534459014884901141201006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC false 8 17 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 18 6 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 48191205)) (leaf 131407143526567)) (.fork (.fork (leaf 135805190037703) (leaf 141304224686305)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 4522401) (leaf 138004750229731)) (leaf 4538785)) (.fork (.fork (leaf 4489725) (leaf 99517815234611)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 130305886871629)) (leaf 4227353)) (.fork (.fork (leaf 647) (leaf 4473303)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4587983) (leaf 70926621089889)) (leaf 931005867666333555936184696888)) (.fork (leaf 140204578824383) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51132995575837)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 47834058006599) (leaf 34636696870927)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 881482221023039860632889884708)) (leaf 448073278175)) (.fork (.fork (leaf 137997098901619) (leaf 390218375877)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 119310501748873)) (leaf 58384717)) (.fork (.fork (leaf 70926889607261) (leaf 140203907735783)) (leaf 172))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 67626072694811)) (leaf 95111044505643)) (.fork (leaf 95111849844781) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC false 7 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1129071441200555326253214793800)) (leaf 593)) (.fork (.fork (leaf 4571585) (leaf 87421577420827)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 4391291) (leaf 4407683)) (leaf 70926889607285)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4374849)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 387130991293)) (leaf 615)) (.fork (.fork (leaf 92918464454791) (leaf 56875785)) (leaf 49682331))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 58384753)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 70927023825015) (leaf 49259331630)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 120406925860891)) (leaf 123710025162959)) (.fork (.fork (leaf 4424177) (leaf 4424089)) (leaf 4440493))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 931005867666333557035696324664)) (leaf 69827243532351)) (.fork (.fork (leaf 4473319) (leaf 4260113)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 26941189365801)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 136905641205941) (leaf 46173003905)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 443375084243)) (leaf 140204578889919)) (.fork (leaf 655) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(incC false 2 5 2 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4440469)) (leaf 665)) (.fork (.fork (leaf 136905372803241) (leaf 454113813233)) (leaf 4227333))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 135805324288227)) (leaf 70926620958785)) (.fork (.fork (leaf 68727060930605) (leaf 633)) (leaf 51370089)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4473299)) (leaf 54303183)) (.fork (.fork (leaf 4489679) (leaf 4440501)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 109411541508227)) (leaf 4342043)) (.fork (leaf 4260169) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4473271)) (leaf 56531679)) (.fork (.fork (leaf 54663675) (leaf 649)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1030033819615609698665949691936)) (leaf 136904298930377)) (.fork (.fork (leaf 4456905) (leaf 53975463)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 118210990497927)) (leaf 464718308107)) (.fork (.fork (leaf 4243795) (leaf 48748329)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 118209782145159)) (leaf 99513654485013)) (.fork (leaf 46734143692805) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 24 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC false 10 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 732911281978507899821858521096)) (leaf 48934106505241)) (.fork (.fork (leaf 138003407790235) (leaf 4325753)) (leaf 599))) (.fork (.fork (.fork (leaf 601) (leaf 127008962797667)) (leaf 52822711)) (.fork (.fork (leaf 48010959) (leaf 141304224768237)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 54893079)) (leaf 66526426767385)) (.fork (.fork (leaf 123709622509781) (leaf 58384737)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 42145980485) (leaf 50064736314)) (leaf 4210999)) (.fork (.fork (leaf 121509793800269) (leaf 4473257)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1242968575345848894931856703606)) (leaf 4243763)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332287348821)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 85214097530899)) (leaf 35737953542169)) (.fork (.fork (leaf 57613155) (leaf 70926889590881)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1143923699357457876775989264462)) (leaf 123705863938193)) (.fork (.fork (leaf 464852542219) (leaf 693292363247137775041065943048)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 53926305) (leaf 61027123585067)) (leaf 111610833232003)) (.fork (leaf 101716972740661) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC false 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53328528777233)) (leaf 69827243729007)) (.fork (.fork (leaf 53017886822) (leaf 469148033815)) (leaf 671))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904298930391)) (leaf 53331750412361)) (.fork (.fork (leaf 58022805) (leaf 4276569)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4407687)) (leaf 4325759)) (.fork (.fork (leaf 457201197817) (leaf 141304358904033)) (leaf 56351433))) (.fork (.fork (.fork (leaf 985462537371051437788683649038) (leaf 4260143)) (leaf 445254361817)) (.fork (leaf 58399683) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 472235418401)) (leaf 138004481663099)) (.fork (.fork (leaf 4276503) (leaf 4563499)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4227393) (leaf 466060649233)) (leaf 46843117578)) (.fork (.fork (leaf 4358441) (leaf 109410601984131)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 66524816023605)) (leaf 48934106603603)) (.fork (.fork (leaf 95115071037453) (leaf 4506057)) (leaf 4309291))) (.fork (.fork (.fork (leaf 122) (leaf 123705863954585)) (leaf 42336097181701)) (.fork (leaf 4555177) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4342033)) (leaf 6425)) (.fork (.fork (leaf 4506083) (leaf 4538849)) (leaf 4555235))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 29139004497941)) (leaf 134702322458677)) (.fork (.fork (leaf 53008689) (leaf 137997098901595)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 141300197744801)) (leaf 35736342732817)) (.fork (.fork (leaf 469013799703) (leaf 4358443)) (leaf 4268551))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 139105067032699)) (leaf 131407277777123)) (.fork (.fork (leaf 95117218521101) (leaf 140204577906811)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 113810124955783)) (leaf 4342093)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 985462537371051437238592258062)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 478275953455)) (leaf 4407783)) (.fork (.fork (leaf 128106594902153) (leaf 931005867666333557036501762104)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 460154348287)) (leaf 53778831)) (.fork (.fork (leaf 99509896388629) (leaf 58039191)) (leaf 55827081))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4489633)) (leaf 55958169)) (.fork (leaf 1030033819615609698666218127392) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(limitC h false)⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 41743278143)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 35738356211743) (leaf 92919001325703)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4227425) (leaf 67627683438643)) (leaf 69823350956063)) (.fork (.fork (leaf 113809185431687) (leaf 66528305913909)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 116008879808643)) (leaf 135805189939383)) (.fork (.fork (leaf 141304358985951) (leaf 4260209)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4456857) (leaf 112705378295821)) (leaf 461765157637)) (.fork (leaf 132505178595533) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 29140078338053)) (leaf 4424161)) (.fork (.fork (leaf 58384665) (leaf 4571571)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 52451565)) (leaf 4292939)) (.fork (.fork (leaf 4522431) (leaf 4243805)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 455858856691)) (leaf 54876693)) (.fork (.fork (leaf 44) (leaf 53332555702301)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4374827) (leaf 140202833862863)) (leaf 56892171)) (.fork (leaf 4497955) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4243757)) (leaf 85214231748619)) (.fork (.fork (leaf 57056031) (leaf 4358445)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 4506095) (leaf 137997233135739)) (leaf 4555247)) (.fork (.fork (leaf 66526426865689) (leaf 52480950366)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 226)) (leaf 68726792233005)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 97318389293101)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 134702859460661)) (leaf 822024830477183337389646970892)) (.fork (leaf 4227417) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4260121)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 56548065) (leaf 136904835915945)) (leaf 4456945))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 43891023967)) (leaf 123705863954577)) (.fork (.fork (leaf 99509359501333) (leaf 871577492225609516479219892256)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4571565)) (leaf 99509627953173)) (.fork (.fork (leaf 48051224604) (leaf 4456841)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 127007486189767)) (leaf 134705544077493)) (.fork (leaf 88521223397517) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 141304224751857)) (leaf 455456154355)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 136903762043093)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4424189) (leaf 673482904471784551806394269704)) (leaf 4555181)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 1129071441495734758279226654792)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 112706183602245)) (leaf 62129453998121)) (.fork (.fork (leaf 4571529) (leaf 68726792429613)) (leaf 4506063))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904835670185)) (leaf 127005875314855)) (.fork (leaf 85214097530891) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 99513654517813)) (leaf 51138609226)) (.fork (.fork (leaf 42334217707533) (leaf 70926084202601)) (leaf 4571535))) (.fork (.fork (.fork (leaf 4260137) (leaf 133605898084451)) (leaf 114912724066449)) (.fork (.fork (leaf 58384693) (leaf 56924943)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4555249)) (leaf 4489643)) (.fork (.fork (leaf 117111747322053) (leaf 464584073995)) (leaf 4325717))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 119311307448473)) (leaf 4456953)) (.fork (leaf 4358501) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec4348ce319ce26e26c9c28f046d36464d88d8d946e08da6c3cd5d16a2314462682ad03821ec46b24d8f9afa2f445e78bc91b1e2f3c5e48d8705be329c6558d8d0de5363e5828ca9195e0b7c37987c701a136366ba87c70512362e5708d898cb62caa6c3cd7d0796034443687c70cb61bcc5958cb1051235d26c2c6a50cc613646168041085a0b2c1a2816119ee168411b4d7597322e6c50685770126145a6b6cd5d16a20ab40e087b11ad5360e6bf8d7d1b061764570865b12c603446b68b2b0512024c6ba8577178632ac16f4d758e9e1764570865b01a2258c6ba4d839afa35fc4b185d901a22f1c5e68d8185be329c3794d7f8e9e35f61228d7b973a2e6c6bd830f106a24b41ca8289160a024c63c85769af7145c5cc8a0d18e631d42bb8b050e2a0e5441a4d79866e10b426c4d778de62f0c16f4d758de635b46588b2b0aee0a240494d73851601c26b7caa91add35c63878d6f909a12926b6cd6d17862f2c16f8ca9160935b63798ca7195e0b7c5e28b049ad734c469b8d69898231244304d679896313c6b2c4c11a5e21826b1cd6319f6278a6b1c3451896278c69984c09ac32b3c6afca551abb2d441db4d5b81c629e44b7840f16f135663da86029aaf0eec3014d558b8e180a6a9c1c50c05354652c86029a9f1b143014d4d855e180a6a5c85d0c05352625a86029a8f010c3014d45962e180a6a1c7750c05350613886029a7f180c23b81f69a7b180c54e81f69a77180c17a81f69a73180c45281f69a6f180c28081f69a6b180c4c781f69a67180c30481f69a63180c0fe81f69a5f180c1fc81f69a5b180c26a889e9a57180c06a889e9a53180c574889e9a4f180c3aa889e9a4b19c437d4d2384b61bea690c4630df5347e03486fa9a3b2d0437d4d1b913e1e6c3014d19913e0ea43014d17913e24ec3014d15913e16ac3014d1393ca227a688c64f113d343e11d889e9a1b10ec44f4d0b809a227a684cb21113d341e3bf889e9a0b249c44f4d038b1e227a680c7e7113d33fe44f897f09f933f644f81e909f933ee44f8a8b09f933e644f82e109f933de44f889509f933d644f84ed09f933ce44f837309f933c644f891709f933be301821701f933b6301840b01f933ae301801f01f933a63018b7501f9339e44f88ab07e9339644f850907e9338e44f810b07e9338644f899507e9337e56186fa99bb0d6437d4cdb92061bea66cc5610df5335e0b186fa99ab27e437d4cd38cca1bea668c42f0df5333e37d838105dd333637d858305dd332e37d818705dd332637d8a1b05dd331e24a80fc998b026c07e4cc3956603f2660c71d01f932fe3ee80fc997b0f7c07e4cbb92ea03f265cc4e501f932de07e8afd131132d607e8369131132ce07e8571131132c607e8a07131132be07e8673131132b607e825d131132ae07e8465131132a607e806b1311329e07e8b431311329607e88af07e9328e07e850b07e9328607e810f07e9327e07e899b07e932763e286fa99370f2437d4c9992c21bea64bc3f50bae03f264ac3f503aa03f2649c3f514d203f2648c3f50daa03f2647c11907e932364d383f4991718741fa4c8984320fd2643c40d07e9321601083f499072ddc1fa4c818fae0fd263fc3d907e931f61fa8a01000131ee1fa8255000131e61fa845b000131de1fa8061000131d61fa8797000131ce1fa83a3000131c62a381f698df050c0fb4c6d93b607da635c64d03ed31a621b81f698cf011c0fb4c65963a07da631c77903ed31861c381f698bf0bec0fb4c5d915207da62dc50703ed31660fb8b8f0c05315e0fb87ef0c0531561f681f698a707dc548860298a307dc1728602989f07dc27a8602989b07dc5878602989707dc1bd8602989307dc48f8602988f07dc49784fc988b07dc2ce84fc988707dc51a84fc9883127c1774c3f814e0bba61ecabf05dd30ee39582ee98730c9c1774c3791960bba61ac6f109f930ce16e84fc9863224427e4c2f89fa19e444f4c2d89fa0a8444f4c2b83ee05944c44c2983ee27ec4c44c2783ee199c4c44c2583ee09344c44c2396c60bba610c1a905dd307e51e82ee983b1aac1774c1b852a0bba60cc84105dd305e24d82ee982b2ae41774c138e460bba608c32305dd303e46382ee981b0bbc04286fa98170bbc54f86fa98131c041774c0785de0bdc37d4c0585de140c37d4c0385de040c37d4c0185de182c37d4bff85de07fc37d4bfd85de0fec37d4bfb85de002437d4bf985de1fb437d4bf785de17ec37d4bf585de03d437d4bf389a20bba5f8c5eb13112fbe0ef898897db29ec4c44beb8dda26225f4c2d313112f9e441898897cb13844c44be381ca26225f0caf513112f7e22e898897bb2cf44c44bdb874a26225ecc989108e03f25ebc989014a03f25eac989157a03f25e9c72913112f464c4812901f92f3e4c4862d01f92f364c4841f01f92f2e4c4802d01f92f264c48b5901f92f1e4c483bf01f92f164c4895701f92f0e4c485cb01f92f064c4857300012efe4c4817300012ef64c48a0900012eee4c4867700012ee6177838f0df52ede0ca82ee976b28a41774bb38d2e0bba5d8c27f05dd2ebe41582ee975b120c1774bab800202344c44ba980022a944c44ba780021c2c4c44ba580020c144c44ba3882a00025d0c02500012e7e000864507e92e76000847507e92e6e000808307e92e660008a9907e9) (q (ReplayFast.packedGroup 6 0x1d7a797cc4f1a6a34ec69f84c110c23cbc4f14d678b8212cc361894f1acd3d0629e8d6589661b0c4a78d649e7f2cd414782369e7b396c4054f2d87de2aea740ce81068a34c477286631e5a130279dc87711d53ce619887c69e6f064404485af056e14a43dd4ef99a7a3be41a24f358b5e14a2799c8e110293af63dd8f0a9d8b35fc7628d7b1d7a224a798c2d115ed3cbe73e86631e5b1b0c26c853d0f993cae3ff883c9e5313643314eb99d722a32793ce3313a93af67588ebd07c93ac66ff8eb09e4b10641924f23866205f4790c0770d793c7e0be8f1d80ee29426b8ce4f1ae135be57f8b449ae312244188d7102ce35ba78dcb7f1adb0c6c0d18d639ac60b2c6b0c0411ac235b419b4f07818e256c78389c09e331adc78bc14d0a523c563dd88649e27133c1e583311dfb3bf435e4f118f76119c787c6b70a513c3676c875e9b2336444bb804a9e170adc0444d5f885a357c0614f0994ee23fa783c6b7149214a40c887bb1e060adc17f80889e0b17a43ce4f03963638643bb4f01912e246277fcae10bb214cc5288efd80ee265c0be88b10bf213ba77dc4ef02fa01da77ccd351a7e13046bcc9e31aba35e43314ebb9d760a9277bce3319be093a77acca519ce33b469582009de72a34778c85101e61a045a54d63849605846b184d89ddf11fc17e8b909ddb39cc28e4eeb8dea3ba658482671dcf1e9c2538d7e9dcb33ec4f14ee39cf614cc4288b4b0d0203cc5468111105208f43288695116217e4277817d00ee1af419887c715c2196c5ce8b0516560a2475583009dc306440448a49098a3b7e4e0895a9dbb17a40fc4edb91c20d9a76cc3ef13e93b5e2ae815c9d5b326c7564ed59bfe07ca769c997041622c44c04ed19732283428b8d830a6621445a5868101e62a3408889969d9f315c23d4ecd9356300418a4ecb8c0232041754ec9975a390c1d98be183662f8414f4ec79d122c12762cae10bb214cc761c851132e2d2c0888681151a03ca760cc730aed3afe32d886d05bd3af61528ebb96961a040798a8d1d7304444cb4e919d222e5a75bce6305fe27fc6fc818a9d530fdc75481ea9d6b3a8c4fa4eb3819610641f84eb19c562612757cde1062223242364ead8ede07aa755cc7718f635d2754ca7704213a9e64d8d250a260de447e4ea59b4e2fec5db8c2317aa1a24040812d04ae22fc6cf4ea387de2e5a750c8e115c53a7e0ae855d0cf93a7620c84a89d3717a43084e998f5e0a7a74bc76f11f93a561b38e9391c208d2748c3ef002d3a3e63e8b9d1609362e5e18bc50de62c143e38d8a9d1b2b8432d4e8b9afa176429981e49d132cac1444d7f83ca271c0eb8d7e9ac7278c67d8d331a72358c73e88611892313c7434d638f9a14f415686c3066e10b46b14e8789820d146ae8e85866e10b2741ce7d10c13a061568337085a1364229866315da278c5b58d331cff14f436184c09cfb2d443d84d5d9aba07026afcd5f017539ee4b18d7e9afb03446be4d7b93e635ea73cc0b3158d39de398832c9ceb234c2964e738262270a738c637045939be21380389cdb2d843e04e6b878e257a734c5d503a1399e53386d29ccb0aec4344e638992033a730cadb0e95397e1a588f49cbb15540a94e5b8886014272ccb270f05395e1c889289cab16540cb4e5394561a62728c285105d393e24380909c9b045c4d04e4b8c2e0852724c4070035391e5b887d09c8b0f544b54e4394e21b92720c2cd10f938fe2ef8d6e9c7b07646b74e3b8db635ba71cc2c71add38de4398d6e9c6b1e8c4124e339ade128c37d4e319ade02bc37d4cdf99be35ba717c6331add38b61148d6e9c57108c6b74e29806a35ba713cb5d1add38963de8d6e9c470f146b74e2192ba35ba70fc5d31add38760e68d6e9c370c1c6b74e199ade22cc6b84e179ade143c6b84e159ade044c6b84e139ade267c6b84e119ade18546b84e0f9ade084c6b84e0d9ade10146b84e0b9ade00646b84e099ade2db46b84e079ade1f3c6b84e059ade0f4c6b84e039ade178c6b84e019ade216437d4dff9ade12c437d4dfd8f46022a6fdcaa31add37e63838d6e9bef0c0c6b74df58f4627c26f9c7a30cb137c63d1856907e937be3fc8d709bdb11346b84deb80a635c26f4cb2f1ae1379e3c58d709bcb0e646b84de39ae200ec1774c23984635c26f0cd710f860bba6efcadd1ae137763a68d709bb70d346b84dd991ee35c26ebc5571ae137560aa8d709ba727b46b84dd18caa35c26e7c2411ae137362228d709b9735bc3e98d709b9335bc1eb8d709b8f25b46b84dc59ae2179c6b74dc39ae229cc6b74dc19ae21b9c6b74dbf9ae20b3c6b74dbd9ae221fc6b74dbb9ade137c6b84db99ae2037c6b74db79ae22bcc6b74db59ae20d7c6b74db39ae22cec6b74db19ae20b0c1774daf9ae221bc1774bf397e635c26d6cd7105b235ba6d5c4e91ae136a60768d709b4f2c046b84da58eca35c26d1c36d1ae136864878d709b3f1e8c1104d9d8e92173c318884b053a27040c8895b13fe13140444d9b91de0c026cbc3ef0b5935866b08d5d16a201043218337068a0ab40e087b11acd35ce4648d711846307c6b94d9999fa278c3b185ef1b1a33fc33184d91b3235745a88d6119fe33e415681c11b0e1ec41c68d6709ce0d141f086430a420b2c0b08d969b330cdc2168c2d0689365e2d082369b1b26c467c8d8c9b2b) (ReplayFast.packedGroup 6 0x31f462484c1132e1b0c2e08a9703ca3c4c771815b0de63f8c386900b0ed2326474b500f90c239f480786c3188213026c9cd891052013c3a485cf0c6202b43cf8cad200e0e341b58cfd13c6357419b8fa312ee012c2f78aff168a212c4e0895b018e0a745438f8b0a7a33e46c987ff19fe35043458363086a40247b2900d10c13a5e6728ce11d2d3d9667f8e7d201e1b0c2608c4b18723d92808cce719c206446fd8e3b0b0d403e2598ce719c239f44a786c30fea13046f18ecf1b9637b40c88dfb0b0d40367c5853d19fa278c67c8d930ffe329c67f8c7d1892313c2608345132e1b0c21685c110ee2a5c47586c103ca3b8c379870d1c9200da805c8b914a600da804cd891052013c3a485cf0c6202b43cf8cad200e0e341b58cfd13c6357419b8fa312ee012c2f78aff168a212c4e0895b018e0a745438f8b0a7a33fc6a0868b06c610d46538ce719c231f43ac89310ac613040c886c31e06170473e8e67152e21844cb81e51dc61bcc3868e4916bd401e6538c4d09823624414804f0e92173c31880ad0f3e31444cb8861200e39f454386c30a7a3e2a803ccad195224341b58b45071a212c5e781e513821bcc4ad80c71dc536167318ce719c205a471d89229f6714847d98d8513c5401638483ea9fbb314c6288c4d1fb9400e5ce8b9b0f420ce414c8bd29aef393c5164e7b9cf221126becd7d05bd3fc66178daf1b7a3fc2762cde1026630441314ebb98ee0c0432888291c8e079475d8ec5145e0f927e3cfc703ca14cc2ec8e7b15c21bcc6bd8bc311261d5c16f4e8b83ca32cc65685331d1639ec6bb500188c214727ffcc111bc2254c23088bd04c63e9e7d384929dd304447744ffd9cee37146dd8b4e9ff7326c6908cdd0ede07ac1ce8f0904213fe65ea82569fef33a467788fc9feb30ac6128c3b0bee167a7f9cb2b0d393fc64bd8dbb0412367c2e1831c9fdf2b4440f8c089fdb1a142be4feb8afa1a1448a4fe9921a2d127f3c84b13813f565f982689abf357c1a24edf818e212c76f4d8f8ec6119c35b85290f76219469d8b9f060205340f286951da220a432880c712b627044258b4515fe0e346c78fd5132d3f962a48dbb0e813f167268fc49d2f348474b4fe3833a2e742248b049b1b1a9429083e101d6097c0d8832900661b3c4f488ef10ca0c043dd8d8d0a5217bc35b876308cd3f8628b8b9914193f7e6168fdd9d0235ae6bc8e829acf359c6b54fdb907211a27ecc65104f93f5e5a588509acb30bc7268daf169a05fc56889b30fc6367c6e2897a9b0f14f46128c29189a31446c38d650e6e0bb40618de903f53f5645883310bf23bee77d86bc9907396459f8c830cdd3d4e4e28fbe9b030f2c570886d0f8e36027d1cfa31ea636327e9cce519c2349438988fc9fa31a5411e80c712b627044258b4515fe0e34742cc531b0e3a141a24fcf847a1a526c4cc771da207926c5ccb5196632b41e58d8b05be2e744368d8916093f3603d8dbd128d35a669d8d351abb0ab46ae8e7d1ad13f2e721814f117224fa779c1111de53f2677589969d33308445c8e989f8f35f42ec853303c93f164958eb09f8713e47078a929f7f394c6f08fbe9f83239438181449f7f26a46eb867a9f7b391c0a24f339e6608d27ddce4b08e53ee651388ac9f6f0ab439b4fb58392253454a4fb38a42358c67a82369f63338467182589f5f07247d6c363171634027d5c1b915953c461f789829b370e3478d825f03620ca401986cf13d2366c4328d991e2135e66978d371a7213046bc83449f5311a47d3c83906e13b6676c89829f4b3cc449e4fa399fe30b41a24fa189de15ea7cfced700193e762998e7b0de53e6e0178705167d3b967728c491d013e6634282f29edf07247b74ef99a7e278c69e86631df2136278fc4ef1e3e0f927cbc41901953be669d8ef91892312c7cac861068a39f4797c42d055a0cda77ccf2f1df13e4e4ff8f069f2337b45c94d939b26087a7c6c5c11f193b6e76d8ae29f1f14f42598f8d8d86253c6b44f8b99fa278c67f8cf9043e30b41a28b6b046e2bb47c4c7ff051d3e1e425812a9f0b0ce40058c549ed726c42f74ee59ad61364229866315da3b944f18f6b06893e0e7318b929f032dac06c4f7f8bd2081a7bec59311593dee6c685ee9e333c641804f178d6e3c5c1804f799cea215a7bbc6b7119e09e2794cf2913c53dd64cb88b10bf13dce06184c11aba1cda7b8c42b00e53dbe1a080649edb192c1f780d29ed72dac69c8f698a7a21847b3c94f096535ae2e082ad066e1f34216853d068a12cc361894f1ad53d4674086a50a420f843b184e70bde0e344d88f5110793d267318f489dd7184c7754ee983da3ba2773ca111dcd35b66b680229ac3358436f4d7f854a35fa78dcf1b05ad358e6b185a09ecb0d14475842d10ed3a263af83ef04c935962e08d649e973d2c4e84eff95da2dac1a24ebb847a1a5475d8eff1052196c32883011d563a247474f63800615743f84f6186023d7e32888289ebb349c69583849eb738cc6928e3d13aa3adc19d8f5987de192a7abc93d1eab15740014f0b8f76159c7854c659cda1efc632822a9ea710b47944f519a6a34f469f84c1068a278c36187ff0a7a2dac5764f1988ce3c627a7c95b09893d362d788ce9e9721844a7885a9e93310c62280049e8f039c7a2c17907ed3bd67308ef49d773aec6bf4f4387de))) (q (ReplayFast.packedGroup 6 0x35ea7f9cb050ed211240ce4fe1960a1da47f98fe0a27f238450e8d40a27b238400a8d00a27723845538e1aa27323843238cd0a26f238416a8cb8a26b23843ae8df0a2672384282513191c20782897c8e10ef544b6158903ca25712dc81e5129924a3b3a893ca211d9d44960c68ecea247208476751218fea3b3a88fc10718a944761018c54a2372dcc6e3511986fe371a88bc2731811445623c8c08a2271604604511188224112887c16d1ff144362b58ff8a21724247fc51098cda3fe2883c6891ff144165218bd2a20706b45e951018b4e2f4a87fc8c11b3d43f63138d9ea1f702046cf50f98706350287bc5851a8143d6062814aa1e7266468050f1890a386a877c9d319a143b60f18cb8a1d71bbc65c50e9950a32e2873c30d173d43963758df0a1c725a457650e1966a20f286fc21f150d43764ad80c6a1b714341f550d9933a17e286bc4cf02b5435607b86869f23225c1ba4d7f969635fa6b2cff11ac9408e7269022a01739b48054f9b9cb23e6a7e0ce471f812f867218be09ee339b47b84e639cc63e42869ce63000943467398b32a19f39cc3fe50cd9ce61e3a865ce7308a1432673c824ea18f39b40394e5d9cba0cca862ce5d0a69430e72e88d6a183391c56b50bf9c921f2a85ece5f00f942ee73386a6a173399c51c50b79cce0a4285ace670349393e7278150a167390c49f50b19c921782857ce49007d42b672789eaa157393c11f50a99c9e194a853ce4711c9429673b85baa147398c2c350a19cee227284fce6312454276731818aa137398c1c250999c8e02aa84bce65083542567328124a127399411150919cb2117a847ce59167d423672c8258a117396403250899cb219ba5cfcb9f0a29421e73b8b4ea10b393c0cc50839cee1be2840ce7701f141fe7248b68a0fb39244b3507b9c920f3a83cce670dd141de7368b5ea0eb391c0a250739c8e0cfa838ce6d045541be7368634a0db39b4212506b9cee0ec2834ce770f55419e72c84a0a0cb396456050639cb20a6a830cdcb12c9417e739811ca0bb39cc310505b9cf2115282cce7900b5415e73c8800a0ab39b43df50539cda00da828ce43053d413e72c86b2a09b3964424504b9ce622f2824cc2f12f5411e7218a4aa08b2f5c4b850439c8616c2820ce430d7140fe72181b2a07b3164471503b9cba1b6281cce5d10e140de72c8806a06b39cc02a50339c8607aa818cc5916a940766f0901ca05f324c7208942a05b33ac735886a9d8b394c7624ff998463fe26c3ce631b0d3f567268fd49f6339647d84ef79cf23bda758ce4d1d613d767318f5c9ae7394c6b94f039cc63c0a7e1ce771f8537f664f8dfc9b3f36bc6cf4ecf9bc63b3a7e6ce771f993f967238fe4a057398c4c68dc50c0d3b367398ecc9d9330847644fc599aa3f127a8cc2d1ea140a672c84ad03ce2b02813ce63184a30a41f38dab0c0d4096739839ca0472fcc6ed8b4ca043064452489c0a03f157435f501d9ca601c4151867a9b0b37e46c24d81a00e196c6c0833103c93c8e72788f29b17393c2a94f5f9de620a44cb823d0ca21a547af88b1051217e46c584ef1e46079280dc3ef10cd40664e28c111f7d405e14983211b2540562c689c1101a212a809c11b02460512806cdf10832241a7b2c7e9171a1064470898b0c8e334464a8bf50c09403e72e81349d8332543024fe18e2a0c3c5cd8ec11fc13eae44b891908e23eaa7f1c033065235a60d88fb384be3c6e78d80eb07c23ecc19b8d690a423f8c3524eeb9dd6265a808c3e109cd3bce4cb8ef31d153d4e3cf8e8f815a366e3188fc98b9e1d246aecd5d09023f226c6c1931dc73b8c6c68fdd1b353f8e7ee838c9dc73be46c64d5d809e20a421f8d5c9da33b44414865118fa0c026c1c1e518ea360a768c1e518ea3b426aecd890601359e3e68d670a793d7e75583009e273c4c7af8d5c9e2731ec1804fa383ca31cc6c1cfe10a66360a6aec1e518e63b427c6cc0f1c9a2fcc5358dcf0d053e2e73b82e8a00f3aac1448c7d16562e745824d939b2621d46c98d891052013c3a485cf0c6202b43cf8cad200e0e341b58a871f1614f47c68b1519fa278c6ae83371f4617bc57f8b45109627044ad80c7047a1a546538c771fc2360c755828918fa265c0f285331e263b8c0ad86f31fc63a3c595855b0d2a265c45885f909de21445a5857b1b12289c7a988ac9cfb31dc7f08d830a6607927a9caeb09ae224c3b48c1d1ea62e1a6c9ccbf1b253e367c684b2a0130c4460e846d17e2402a6c9cd931b1220a402787490b9e18c4056879f195a401c1c6836b19fa278c6ae83371f4625dc02585ef15fe2d1442589c112b6031c11e8a270d2a0a745438f8b0e6e14f467f8d410d160d8c21a8eab051231f48048d89047a289c34a8f8b0a7a12cc6538eab051231f473e894f0d8609bc54b84c10eb218ac5ab8997115a030c8088e4901ae1d5c0f28f131dc6056c3798fe31d1e1da45958a530ab6224c0918da504562fac3a0500990c2312452d83bd0982030c45686c3202217042b18a971c92035c3ab81e51e26056c7f18e8f0ed22cac529855b18ca048c4494d939b1220a402787490b9e18c4056879f195a401c1c6836b19fa278c6ae83371f4625dc02585ef15fe2d1442589c112b6031c14e8a871f1614f467f8d410d160d8c21a87511b264024807823d0d2a3e2c29e8ca71d56) (q (ReplayFast.packedGroup 6 0x30ec2cf528d979e3e745e48ca723d635f2945c23d1ec21a54944cefd24e14a1e803913ca50b3cec797927da4fa3a1a941cbc91afa49e45e791e71d7e401c78a8f390d2a3bf293bd279179e479c8a091431e72401c77d8f1524ed4a066288c4d24ff3edc7b9927d9a5e3a0a93dc5271192357c79d4c799efa3dd477d8bcf17923a34937d26f1e713f867f08c790ed21e1c0ce4c7998ea31e46ba5279a00a3eaa93bc6951ee949d677e91ec99e733cc6918f64a4e738948fc5271979e2f246c0526fa3da329c75f526d98a231342e08f40a013394c7369008a4d71a7c7218c1d1f7e3ea449f52699bc2394c214867a9edf166472c8f6ea09336c441c800f2091499e5fa88390dee2c2a932cdb10d0a2e1482452639b661a1440187929e4f315c0bc8ad31e4d498668d855d11423b0292fcdb301e227f43c9525d97ea03c40f78b0aa4b736c456283ff209149666d98ac50cd21e4a92bcbf5158a2a3c58552559a5a183453780daa4a734b420c84db01b5494668d841913163b02927cdb30e7e01743c9524d97ea1cfc2788b0aa49736c434787e3209149266d9868f08ae1e4a923cc5711c2150479350619a4e23843e49060a48b34b4470887901b5490e68d88e101fe3b02920cdb10412412291fcdb107c6412291ecdb103ea412291dcdb304a21e4a91ccbf505c62c2a91bcc57027e3c9a91acc5706763c9a919cc57017a3c9a918cc570e763c9a917cd2d0dc2036a916cd1b09fe3b027fac855176a3fd2754ccd51c9a38b464d8dff1c861e142bf89bf1d520baa7dacdff1c9a16647da4f5b98ae1c4c7ad522b994239141a45229994239143a34f799a523de2913cbf31c9a205a912cbf31c9a2d32757cc1f1ca63aba5d3cba71c82131a79ecc2b1e79488e6128e690bc9488672b8238a43f395c21c521d9ca202d25dece45177a264a90dce45177a042290ccde11ca6204a90bcde11ca601c290acde11ca611b2909cbf31c9a2d32908cbf31c9a1a0a907cde11ca6098a906cde11ca619ea905ce4b04d94826725863aa40f394c66f85f2a40b394423552039ca22042900ce711a2e0f728ffce6b19d60af28fece6b19d6132a8fdce411926293a8fccdff1c9a261276ace4d1da947de6ff8e4d15293b2e7268dff1d9547d67268dff05d547ce7268dff0c013ab666e8e431d59396e6728e5b19de2212730ce6117822c426fecdad11c2209c6fe4e359caa338471a51f1821a1eb42554d7f802227242ed4f1d8efa255425c4d5b963e26f43938a4100c6356c0b54d8d932e082c6c687090fd53ba64cb8ee9041540164cb8d8d20093e465c383e51f223c727d0cb8707ca3e846bf4f21970e3e447904fd7970e3e847eb4ee7970e03cc7734f0187ca3c0423885b6a3df0f946bf80f30d013ce60f28f390de53e767ce81e49f573eac0f251ed83ca0cc41e551eb83ca14cc2ec51e985be224c36b855a9af70b7c449886d1af53f6616f86d702b53e061a28f8111d53cbe79783449f930d141e883569d1f0e342c68e8f15fe01b26b6c38d009635b42735011871a14848084d6f9ade0e327a9cf5306d60e327a6c19104f23ecc7a64d9b9b360a740c84f3583223ecc79a4d699ad21cb413c4f8784f23e1c7e44fe3860202247f18a6102993bae18088ad1fb23baa78ac3011e2a05328f3c03d0de5479626080c30d8623727a5cf4b09813d9e06188611ece23727dbcfb701853c6e78d86750b19478e406858c9e9f02247a78d5c9f13278c7c482369ac3278c4758d610cc53cae79589e2a3c3278c02b809ca3bf28dc11b4d639ac608da8eec04b0a421f7a771c04b136225da7becee31ef9302641c868d1811367e41c85231b3d476e41c837ca3b320e424951d79072246a6e3c6850812371a8eac6850242367a8e9c68504d547463428b36a39f1a143cc51cd8d0a0aca8e5c68504ed35060bc89211a8134060bc860f1a0133460bc853f19a147260bc8b94a38f05e43b351c582f21b428e1c55d041e34028e0c55d027a33426f8c55d110237c28dfc55d023d46f62ae8048a37715743b851b98aba13328dbc55d09a546d61f78347029546ce1f784031a01386e1f7808f1c3546c61f780e11be146be1f783b4a35b0fbc45351ab81e2268c6e351a981e206246044bd381e224e45e94ff981e20d947fc51a781e20c746cf51a581e22c1a8d1c0f10ed94686078826098ab2b144c88c54a33f2b1430c8dc6a33b2b1450f8c089d9f2b142c48ecea3372b141465199958a060a8cbcac50ed546565628376a32718341408e1aa323183446f8cd0997318342f68cb8973f18342468b9ea31f18340ee8df0a31b1834581518b8c1a2c4a8c4c60d11b5461e30681caa30b183433f51838c1a0afa8c0c60d14c940c620c8027206145fe20c854f029545f620c888d197145ee20c88b7173d45e620c821ca2ef10640e95175883204128b9c41914f945c620c8574a2df10645a4503d8e7e0cf481e50458e7e0f6c822516d8e7e0a645e9516b8e7e0f328b4c73f1409459e39f8744a2cb1cfc23e51638e7e17428b0c73f1135457e39f8596a2bb1cfc399515b8d1e0ff462a51598d1e00746e351578d1e1ac45e951558d1e09d476751538d1e280c7fc51518d1e26cc6cf514f8d1e2dba8a6c68f1145452e34782e6a2931a3c3c651478d1e05c28a2c89305820d428a1c893099e156a8a0c89315c2) (ReplayFast.packedGroup 6 0x307c80e9217044a3f7a6c9d143228a47b48f3933d1df64bac60e8d93267a33f47948d67103a46dc99893411d7a3b246b04d9393b219f478190211b263af429281c31d92478c6b08d21123a4d0499c82c51baa3c046ff8cd7262d364e6718ce118ee28546c982c501a6460c7a1932a9b2730746568d9908ce339467088fd1a4a2ec46c9904717da154490a8f771cf227bc863534199ca3384690891d11f94cfe6eb90dd1fce401467e8f29195a36642338f0f1cce338c6738ce519c23af450a933113b23c1c18f895123c64ce460f8c171ac23c04690862f11fa3b6c844533d98fa3aac99dcb9d1fe54ce633e8d67162a1f3480e92171cf2431c1218d931d0634947db8e3724612f2e7878c7d19ce3aac8f68d8121ae2f2c7f993351d7a4cc44ec8f07266f004c956533597624cce6d19310a663285499653239b12353634a8d4d1f71333e81086291d794c866568d89200e35bc94f8fe721ba08f434a8fb91a9a4c740919143265f47b47ba8efa9a9b2f548038c7d19fa3aac7948f751ace3bec40e8b1523da360486b914317963fcc60e8bb11f7e2fb48235327997a32ec65f88750eae035c9938e7d195a3f746a6932f19f235bc7f390dd047a1a547ba8bd51df636048f690d719fa3ca46b3881d1d5631f45e58ff326423f5a997ccfd1e52359c40e8cad1b322f547338cff18fa339c6708eab156a2d4c04f8c2d1abe4cbc7818e3b13b2333c8f18fe721ba3d3c11e932d0d2a3dd477d91ed1b02435c5e58ff30b7206045d89322a65f33f479481231ace20746568d9908ce2f5473e8c7d1d56408486e823d0d2a3dd477d91ed1b02435c5e58ff326423f5a991d3231f0d4c969928f029a9b3f746569007228647b477d8f750d2a08f486e8fe71ade33e46169007228647b477d8f750d2a08f486e8fe7200a3eac65391e716ce451467e8f29195a36642338f0f1cce33fc6738ce11a9a408478189d926523af41dc871f23c64c946af4cf999f24a92994ceab18fa2f2c7f993292659353667f8cfd1e523cbc803914323da3bec7ba8695047a43747f38eab200a3eac5b3914518fa329c8f38bcb1fe6359c54b8cad1b32119c7878e670c52040452b89b51d7a478c6af9329265a028c3f88d4d1c6e364c74389cd0e424c1c7e18e6b0842414c20e8d609a9b38a467e8f291ace2a5c6a689cd1b263a0c354870d2102414c21085c91ac14ca686e8bb126514cb679891b919c6338463b932b9f623a66844834f1be94ca667e8f291ace20742dc81811eee4c8e9918d60a64f32b46cc84671e1e329c8038f7b263a30b49938cff26324c3477f8cad1b32119c7878ca71cce36246738ce11e064ca4945927721ba2d4c04f8fe725024c948f153299cce33846738f0313b22f5465690071ade3f9c86e823d0d2a3dd477d91ed1b02435c8a18ab516a6027c7a78e8f264a3aac5e58c7d1fe646dc67f9319261a3bfc6728ce11abe3edc2e0881d17624ca498c930d1762348474c8f3aa65323f42dc81811f0e4c8c79d5327a53e048c93b91431ade47b47f38fcf9df643747e78f74a53f36642338d891b36408494f8d6ea64b38ec66753238aa2308482353219826053c820531f9826494e0a79046999f10d4792814123923d642a28e3118fa38a46a68335139a364c3549235199e494a6a6ce29260e3e2c6a686a91b254c7698c8cf923be3b8a98dcc1b097e417298ccd891fd23d4c7f3929ea62f464498acbf51a36183437e8ec0a627339c6708e3d21454c462fb90faa4a7464c6d99252a61f26a46eb8da520e94c3686f8cf919fa3e22985d0c12613473448a530799ce338c84a53058c3625148635303996232bc89a5301985a35e435252ff9fba1a9297ecc1b183e4bac78f52fb872e124486352c19c6e1c4c51f924725814be63ac862b22414bde71691f2a5eb34547948d251d0d4bce6558ca91be14bc667b8d62a5df2f245e78f391af94bb6214920ea5d73df47ba4d839a6a43a27d1ce7d1f46360c89a52e9a1023b6481252e7a3d63e748a08ca7155a35f2972c953044a35aa971c287145e450c7f052e19e9e3f9c3b18d6f08ce3d7c96fcf0f1d794b765d68b7d17c142de7c190d3216e13dc1cf91611cc142de7c190d309ee42da96dcf391af94b6630d8a1505fe423478188e71de93b868f58f9d1e6f329c6be4fb39f6608343f28f369abb357400985f71dc136766ce8d5ca52347b494852d79baa484296aceff1e554b4e7339098a54737b495152d1920a094c967d0211e9d4b36386906ca597375c83a52c99baa4842963d24d01323fba962d1ed1d7d4b0e61d9112a58317fc7c552bfa3ce3afa95bd1ed256d4af67168ecaa5773e748f58bc31af94ade6bd92b722814ae686b8b6723ce2f0c7ec52b797863ce27a9cfe91ea63f9c86e8f5ea56b278491e52b3962a31043ac859b224236f490b52b18dc63b3a957cdef24794ab65da92ab9b5643ea954c41d22413e3e2e08f8ea54f39fc6278e82a54b358c8ee52a3a1a6398c27b8e60a5433ae4778529fa1ba4a2a94ecb150b82469473f8fb700563794894529b9e2a401c93c8b67179247a46539276a1c34a646298c51189a43847958fc91a6634e47a55299a4da314c6288c4d21c63bfc6988d371e954a5e8f68bcf17924a4294ad14323d2329c8f35293984a309c83887f720dd4a468a08d7b194e3ce2947cc2b184a)))) (q (q (ReplayFast.packedGroup 6 0x4c649868c2d1dfe401c9ac8f7d059235346d08d92a6b32c5469d8d3526924d629c5cd3b1a6a4e269948f2ea70f3dec9938695270a3f9c86e869521b63eac7bd93271cce401c63e8ce718f633847af938702be0b246a68123253e3c0c65c8544a70f1a547bd9007270e33041248cc7264249d29c3cf5f1ef636249458e6d264e399c6718c7d19ce31ec67090e922fa3cc41198435217e3c0c0ac929f0c524b842bf908ca6534ca47435289a00e4e0c7465385a70a32cc9448d6ea70b401c7468f751df64e0e79c8bc325894e067b98fb7265331247414d4d96ce47a48a18bc323cd333e60790229b272edc5779106a6b34d6490a921917fe36ec5779106a6b34d2454b8b15176e2bbc88390531b8a36ec63892171d06300497c8e7ea6c703748838c0722414d4e60889c524294d469a48a97162a414c3868bf11d06485490c8e7f180236f489053498c560ef49bfce831cfd3ec661d905ca4eb49d48a153219b124a2c7af8e6719ce33840918b53253e3a3c9becf03265736547928434a64f4c649868cff195a2f546538cbf197a4c9c99584d706aa4df477d92eb26be2a5c9908efb200a32b46cc846719fa3f747948f750d2a08f486e8fe71ade33e4616927b182e3c047ef8c1f01a63ec2990cf7b185a4c7477f93211b32119c7878e6726324c3467f8ce319ce338486e8fe71ade309c6128e8524ee414c0918ab5013e232494f8ebd25023cec78184f308424dfc4ec5321847a1a547ba532ba64e32b465f8bd51cce36248038cfd26562bac99090051f56329c6568cff19fa47b477d92eb23ce2f3c7ba93490d2a2c5454b823d21ba3f9c6b78f7b19f23ca49a793511802307c60b8d611e0234847159353243236f46ec92f9185a4d5a990d0d7267a4c845ea9319261a33fc60e936317624d6a9b1cc2d263a3bfc5d893631b024d64804935d103a4142990cfb925d631e411e8efb21ba36047f38d6f1ef63ca46b3881d26ca4da2995d327194e4cac9938cbd197e32b46c493211b263dec6b78fe721ba08f434a8fb926864cf499790d6a6434c9c6568d9908ce32fc6538e671b12339c670907d027619047498f0326423dec67c8ccf02462ad4783823d1a99333e8028fab16ce32b46cc84671e1e329c7339007228645148f691e71df63dd434a823d21ba4ca4667537f9e6242227d8ce971ac13f7e86e8f0f1cce33fc6738ce11e863d6478190210c5226d475e93711abd49ee6568fdd1eea1a5411e90dd1fce35bc67c934f26be2c548028fab194e401c90b8dd722864d448f3537d9cce36248038e7d19fa49c48f68d8122864df49388d9908ce3c3c7338d8919fa048c55a809f24f64dd49708ebd1ef608f47948fb91ace375c9a78b15152e4d4c90c527ba6324c346c48e7d19fe339c670927b1cfa362467e8f291ace2c547ef8cfd1e52359c0c28d9908ce3c3c73e8ce319ce338486e8ebd1fce40846b78f0313b23cc47d885590f0a422473790231e3e4d449754fb18afe3ec27efc23d0d2a3ee47ba90191fad49ee7bd8c2d1ade4a7c9708eff1fce3c0c86e89d9047a3cc434a8fb91eea375c9b793731cde408c78f89bf0c5e3edc93d85c1162a485a9bed31d19f23ca46b78d671fce061486e823d0d2a3ee47ba8dd726fa4b842bf8fdf1ac24de40698f4326e639bc3178f1f182e408a7efccfd263a3ca46b38b15183e407490b82251fbd4df667e8f291ace2c546eb8d6f1fce437411e86950f9a399c73e8ef119ce338424b88c3082e4a7c7478f0313b205048db91c91d2e358460f8fbf203a485c1178e79044a3b4c93f8e23066a38ec7c553759b32119c6c48cff19fa339c6728ce126ea3dec7948c2d1abe4dec9b983671d423a4c781902121ba08f47dc8c1f1ac215fc9bb5375a4e2362473e8ce319ce33846b7929f1fce3c0c86e89d9047a3cc434a8fb91eea305c78f857f26e94dee73e8cfd137e108497e8d60a6f3339467093779a4223f29bac78521194dce6718ce121221564844537199c633843c289bf21214dbe0c28fed26ba245490b536d98762024776536b9d2a42329b4cbb117c14d9673e8c131fad40265e68bb1183a37848048bcd176230746f08bed17de48540bb8371232e36bc9268c090e5e4d92804d0470f42203c5a391a1232e02c490b90091b724d9e55892c6a6cb2ac48295363983a3bec9af881d20a14d867a391f4a6bf4c64986929926914d6667f9319261a3bfc60e8bd51b024d640a789c526ba48541b88fdb20814d762e0862b077a3d029adccfd1e52359c40e8c1d20a14d6640e8c1d029e41029abce871abe20fc71b822726ab491c2ff9080a6a74d3c7bd852f17e2414c3ac8fdea6a34d3c7bd8a97162a48542978bf120a61d647ef534f9ef618ac1de8fdea69b2d9c8028faaa697329c80c91e7200a3eaa9a4ccad19fa359c7948f751ef61a549a3cd6f1dbf3b7c11e532ba6324c348038bcf24f231e494c91e7103a435c99e8c1d176241429a1d32b26854d1677d91eca687329c8038e8d1e723dd477d532b983a401c73e8f751df647b48a1932b101e465c80c8fd6a6572ec45f04d93995a36642338f0f194e38c4733900719fa339c6708f29200a359c7d5881d162a2d9c991823d21ba3f9c6c99323047a437467e8f291ace2c546568d9908ce2f547338ce719c22f2c77d92eb1bae4cfc46190211e0627648db93411ac2) (q (ReplayFast.packedGroup 6 0x33e40918fd320413f7e61d8eec9fa7326c86e8fe71b32119c7878e6718fa339c63d8ce10e263c0c4ec8545086a46dc65c8f251fa63304663857f1b2a4d5e75e83b923c53a9e7ee8ef919fa3ca467f8e871e5e35e474193a51df63dd434a823d21ba3f9c6b790051ace2c546cc84671cce375c80e8c1f182e35847808d251d4e33e4091809f2042357c3898e2d26ad3a9e63e8c7b19ca33842af8ea7236e43a29d2ccfd1e52359c58a8ef91cce401c6738ce1258a4a249c38da10abe057c9d28dd7203a2ffc60f91071ac239a443d8c9b15de1dbc9bc8cf901a64a7c7ac8f02a74b36846c48f7d1f7208f486e8fe7270a364c67c537199fe33f49ce8f291e5e359c77c8fdd264e312474193a326e2359c80393591df64b149d09386a6e335849b88c391df6362480392c52512157c0af8f7d1f7208f486e8fe7270a33e406e8deb25514dc68028fab1b32119c733900719fe31f463d8f7525d61a540af82c903b608f48768d4d21ba47247f38d6f19f2048c5a9809f2042478c6af8e3b139a38a43908f8a9f2b36548f15359a00a3eac6cc84671e1e399c8038cff18fa31ec7ba92eb0d2a057c16481db047a43a46a690dd1e623f9c6b78cf9156a027c75e93591abd4e8e67e8f291ace3be47ee8e67200e4e8c6008c0b1822307c60b8d610ede34847ca93a120464b127cad0051f56359c8038cff270e3bec7808f750d2a08f486e8fe71ade3e5497c9274a74733f47948d67162a4e8c7349371242e36f46209120a74733f47948d67162a3be47ee900727460fa49d290051f562d9c6b38b151b32119c8038c7d18f643747f38d6f19f218ac90b8dbd1b7637546eb93871e023f7c875824926c647a29d2c23d0d2a3dd477d92c5270e36846eb921718be2edc88353a399fe33f47948f2f18923a0c8028fab1ace2c5477c8d9908ce399c8038c7d19ce31ec67093a3274a40147d58b671b32119c6b38b15200e31f463d862b242e36ec6ea8dd7270e3bec7808f750d2a08f47ef90eb0492364c8f453a599f21b742af928922fa353477d843508de375c7ba8f03242e1a5473c823d218e43741218fe7204225448f153a399fa3ca46b38b151df23f748038d6f1fce437411e86951eea3bec8f692c5251209248a18dd71b42485c62f8bb7220d4e863719390a04740147904f959e5e31247418dcb1bca357c4628e2d044e4ba29b8ccfd1e5240147d58d671df23f74803862b26e240147d58b15200e3e5477d8f750d2a08f486e8fe71ade33e42af93911d7e479c80c8f209f2b401c9628da1176e441a9b8d3871df63dd434a823d21ba3f9c6b7927599f24e7e36e855f1a994e1e80391ed251209248a1539da64e399c98c930d200e33fc6738ce11ef630b43b18eff08ce3c3c9ce8f7b0ec6119c7879327270e33a49cf93871cd233a49938d89200e33041248cc702be49d47bd876308ce3c3c67f9319261a30b477f8e671b124e146b786951efa309c742928b25364a6455a8b53013e2a5c75e91e32502414c6ca88c901464df479d52759fce437411e86951f7249d486e823d0d2a36249458cff26324c346168eff1ef6399c73e8dd702462ad45a9809f253e4b847478d9501461c9424e8f311d2647249b98e6f26e2437411e869519fe4c649868eff1cfa2c547ca90230f0a48a431583bd24fd408e6718ce10afe42329b8c5c11f6e3dd49b88f951e3e0dc460b91d720454e7e94192891ade3bec7f390dd047a1a547ba539da63a0fa436e81db0abe4a0c9448efb272640149758fab1a9a3dd46eb8695047a43747f38d6f19d634d469d938b1f1e2c549cb8e831cfe4e6c90b8e790056431c7db867d102a3cc47498f032042230c970937308424e3a9cdcce719c230049ca80d31d423d6440a8f03218e408473c939989ba37b489053979bae399c98c930d19ce3384624901d183e4e5479d80d31d423d6440a8f03218e408449a831f1ee54e5698c930d183e3cec64d9378a71f33fc98c930d271e3bfa9c9c55f25123bec3b184671e1e4a0c6748d6f1fce437411e86951ee94e466d08bb7220d4e3e90b901d1d063cbc73f82251e754e366209120a30f368c5da840121f54d466dd91069f2b4dcc73e8ce719c238ec9b88421213e38349149319261a33fc73c88c9077a3e2c79d89cd1f2948a690b8c171eea3c7a9becf3126b310849b953879ef61d8c2338f0f1cce339c6709387047a43747f39359196633041248cc71ade4a6c0918b53253e4df48f15359a70e08f486e8fe71ef61d8c2338f0f19fe4c649868c2d1dfe4c9c9418d6f1a6a34ec7c79387047a43747f38f7b264e1d8c2338f0f250635bc8028fab1a7634d4675938519fe4c649868c2d1dfe399c8038ce719c231dc9ac8ebf23ce48a49c3823d21ba3f9c7bd93270ec6119c78792831ade40147d5900726b23afc8f38b1519fe30b49c58d3b1a6a4a2477d9319261a3bfc7338ce719c2312498382c925d64d4429781011d5e408464d8f3b1e063db474b52299d0639fc9148f7d059235340918b53013e40848f191871f6d48a669d8d350eb24d42983cfe71ef61d8c2338f0f250635bc8028fab1a6a33ac67f9319261a30b477f8e67200e339c6708c771a9a048c5a9809f2042478c7b991879e06151421a91871e4a4c1c6ca833524514d669c3823d21ba3f9c7bd93270ec6119c78792831ade40147d5938519fe) (ReplayFast.packedGroup 6 0x119c7878cbf267a307498c930d264e397c7338ce719c24a6c99e93271ef64ecc67e8f291ace43746568d9908ce3c3c65e8cbf194e4cf460e9321264e397c733900719ce3384575939d27560aac99f53aba286479c1558ebd265a276478193ab20414ece5298cf8a5374ea46b7927125323bec58a8f750d2a4a6c86e8fe727524c9c5758a5326394a6e94d8dd7242e39e40e7931d05563af499689d90cfa3c0c863929f12a2478c22381371eed4d8611e928b0d2a4d849938cfd1ef63ca47ba8d671df64e745758a5319f14d869b08cfd1e523dd46b38efb265636029b0cf751df647b46c08cad1ade32fc99e93271cbe399c8038ce719c20aac529813726564b8498e8f870b822bac8a1932d13b219f47818d9b063e25447db90171d1d35ce78f93319baa484a80bd017088e431a995cb15103a30745d890b317da483496e8f959b7643ea5ecccfd26f235829d5c81d25ba4ab29cecb15103a307480391ed1b02450c7df8bed176242ca993d327273a4eac5ec8c55200a2f645e1932121ae47b48f38efb19663dd46cc869508ce08f478790dd1fce3e5467e8c2d26422f645e190d723ce32cc5e490dd1fce35bc7bd8f291b32119c6638cc116ce399c67f932b21ba3f9c616932117b22f0c86b91e7196636642338cff26324c3477f91ed1df64d5c6638cc116ce399c6738ce113ee451446184172042478c6ca87251d264eb2995ccf9156a18a41dc871f228a40848f18d5f265636127cacebd1f2a33fc9ce8c2d26422f645e190d723ce32cc98c930d1dfe47b477d935704de36646638cc116ce4eac73389f7228a36846eb90c11542478c6ca933101453e56993939d185a4c845ec8bc321ae479c6598bc91ade3dec6cc8cc7198247b45b393ab1ca6399c67c934f276242c48a289cf16a63cb47ca4c5599fe4c649868c2d1dfe401c67e933d183a2ebc9b8881d101e2d1c6b39357232e3ca477d91ed251231548a189f7263a4d7490b8dbb15de454a62ad197179236846eb9153242e407462f8c54a76333f467f9319261a3bfc77d9357162a4ec46b992171ac2302c60b8f011c562ca49b053b199fe4c649868eff1df64d5c6dd8d92a75f4b9490b53ad9e0639a49c84bd9a64e4eac9ce8c2d264233fc98c930d1dfe401c9628efb26ae20745b38fd924ea4cf29d3d0991c3242029d4cfdd1df235ba93acc1d17624142990d0051f554eae9d5932124ea3bea875cf2117624c7a93ac23d0d2a3dd29d5d327273a399c8038ce719c243747f393ab26423bec975939d19fe4c649868c2d1dfe3bec9ab9275267a401440e90eb26e2304c79050eba73a33fc98c930d264e30b477f8efb26ae437493a933d1ef63be46cc84671e1e33f4794881d200e3afc9bd8cf921d63af49d393a8a7571d8c9c293ab08ce3df45ec8bc91fba49e47878b67250633046638661120247a498e8123156a2d4c94f8ebd23c636540518725265a3a4c3508f02a75743747f38cff26324c34993939d185a3bfc9908efb26ae20748038d6f196640147d58b67275640147d58cff26324c349ce8c2d1dfe3bec9ab881d1786479c86b933d26e2304c79053ab9d7e3f648f3933d175a4c7c79053618c5e4d829d4d041200a3eac8f3814f1e414e9e8028fab16ce36642338fe71cce401c6738ce11982331c33091e902462d4c81091e31b2a028c392932d1d261a8478150eba00a3eac5b38d9908ce401c67f8c7d18f62ad4314871f23d240846af86611b0a3d64875537ba08240147d5890123ce053c7905275a64e40147d58b6721ae3f645e191e70cc224048a28cf91b42364a9d2c5c9083a26ec93f536199c633849b09090a087202482f5041a0822ffc8215357a6324c3467e8d6725323ca47ba8f7b0d2a08f486e8fe71ade34d469d8f8ea64333fc98c930d264e4e746168eff1cce36248038cfd24e247b4962928921ae32cc6628cc1198e4cf45d79321264e4a246598d9908ce4e748f690d7267a331c6609007258a49c46168e671b1239f467f8cfd19ce338440e93711802306461093631b262bbc6e28dad1b5236848a1866125d63df47dc8f1f047a43747f39021270a3dec79493571b0a3c0c6af87131266448474353218b82359c7948f7b1ade3f9c86e823d1f7219844809143263a36845a9809f26423a3c7db8e691b2a38a48a98843168e3dfc9b88c0b1842481c1d08f3aa6af43747f38e2b08ce3c3c7338545086a3c1479290991b2a2ca49ab5363996636642338d89200e33fc67e8ce719c24d8c7bd8cf91e52358448089f71a423ee48a1823d27224e8486e8e6910f63a1c8108e3d14764e929b1ccb31b12401c67f8cfd19ce33846b78fe721ba08f47dc86611202450c98e939127423ca46b08e6910f63a1c690929f1c7a069c9d2cf031eb248d29b8cbaf20a14e76616939d19fa3ca48028fab1df236642338fdd264e401c67f8f2f26e235e47438e83274a3bec7ba8695047a43747f38d6f26c64e747ee8ef919fa3ca49938cff26e23cbc6bc8e83274a3bec7ba8695047a43747f38d6f200a3eac8038ea724ea4e747ee8ef919fa3ca49938cff26e23a1c7978d791d064e9477d8f750d2a08f486e8fe71ade4d3c7298d9908ce3c3c6b38a97162a399c6928fd3204218a408089b51d7a414c6af857f18e238dc90a9219183e4dec6e48d61181620fc9745363a5d6057c16481db1a9a))) (q (q (ReplayFast.packedGroup 6 0x4cf48a2841723c63654051901f218608c47bb53ad9d7a4cb44ec80a31b2a478c9a6933d228a25449d69020a6e708f434a8f751df647b494489f726714d367bd8ef91b32119c9938e6727693a666718ce118ee3a6299cccfd1e52359c58a8cff1e5e2f148038c7d1d56435c8a18ff31b42375c60e8baf220e485c80e8c5f1ad54cc69988f00a6fb4c9c9908b67200e4df47ec9339185a4d349b98f7b0ec6119c7879361271e31e29b0d32726fa4c845b38fd92672401c9628efb185a4d349b9936126fa4c845b38fd9267230b49a681db1efa4e6a9b0d31d26c229149b98f7b25c21d8c2338cff26324c348038c2d1dfe399c9908b6719ce33849c28d6f1efa32cc6748d3b1ebe4e2c16490dd23d24c1c091809f189240847418f030d823edc0a08f3b1c520e8471d91c9084242029b0cfe721ba08f434a8f74a71f057c9415373a00e4b1477d8c2d19fa3f7477c8f291eea4d6497586951ac2076c11e90dd1fce35bc3608cf8a69b4c845b3937d1fb24ce480392c51df64c9c98c930d19fe3bfc9ab8b15269a3dec3b184671e1e4dcc94182490abe40148f4931d1bae073c90b8c111e414dce9b9934d1ef6401c9be92c51df635bc7f390dd047a1a547ba539ba6fa401c9628f751df54dce9a6900726fa4b1477d8cff26324c3477f9357162a4c8475f93271966479c80293731ebe4374990900726fa33fc9c58d3b1a6a33ac674934d1ef61d8c23392c51df64c649868eff26ae2c545b38fd926724c9c72f8e670dba47a46eb93971d06326c73f939b242e4e3c73c93611d2d4dce98e81cf26a63c829b0d0c71d4220529a6d32116ce4df47ec9339200e4b1477d93271cbe399c6718c7d18f633847ee8ef91eea4e8c6cc86951d4e119c11e91e91e1e437436e815904923f9c8748d6f1e6233e48468a451d794df66168cad1b12401c9be8f7b269a4df47bd8cff26324c3477f8cbd197e329c65693271cbe4d8426b8355263a29140e793731b32119c7878e6726324c3467f8ce719c23a1494c9277162a375c0919217272a4a7a9b9cd6f25c23f9c86e823d0d2a4dcc7ba8efaa69b4d3499c80d71f7231e49a35373839e437411e869526e6359c58a8f751df64dd29b9ce6726324c348038ce719c247b49ba9143162a048c04f85c1253e3edc78189d91e624dcc36084211e754e569ca93bd9eda3c0a9beccad1b32119c7878cbf264e399c6c4900719fe33f46738ce11fba3ca49be8cfd1e52359c58a8cbd197e329c6569327200e39f49b084d706aa4ef411e86951eea3bec8f68d81228640647eb537da69a4ce426b835501ae3ee4975823d1df643748f68fe7228635bc67c8a450246027c75e90211abe1b047818d6126fa27629deccfd1e52359c58a8fdd1b32119c787900521ba3f9c6b78cf9148a073c75e9375039e33f47948d67162a4c8480393bd1ace2c546eb921718223c829ded14323ce4d4c79053759ca6399c80391ed2286375c091809f26ea485a9a6d0d723da3bec7338cff19fa32b46538cbf19764d3480292eb1f5621d43ab91e7228a2f3c7ba8695047a43747f38d6f1ef630b467c8f2902462d4c04f93251abd4ce6803932726c24cf499c92c5277a405c7bd93391cce43747f393851efa4eec529931ca77b08f434a8f751df54eee86e8fe70ec6119c7878e5f120229b421592831ade33a467590c70cfa4cb415592e0a02f401c99c92c51df63f7477c8f7525d61a5411e90dd1fce35bc9db8a5319f14ede6cc84671e1e397c7338c7d18f6240453690e9265a0aac75e5339a67230b465f8cad1b12401c9db8cfd1e523f7465690dd1fce35bc86e8fe7195a36642338f0f197e397c733900719fe339c67082ab14a604dc75e8cf91eee2bac43a932d25d6276433e8efb1e0647b48109143063e25446af901723c54ede11e86951f723dd443a87571df647b499f9142a673362499c8f7b195a401c86e8fe71ade31e443a8a5326394ce611e8fb910ea294c98e4e99858a3a6406952e59e864222992ccad1b32119c6738ce11fce408499291e2a67f33f47948fdd1cbe399c67f8ce319ce33840de82ab14a6358467c93a925c24cb44ec87f11e06366c18f89511abe3a3c71483a1084242247e1908106ce273471b913ea6c330b49908b6726c23f6486b91ed200a4cfc6088f20a67f33fc67e8cad2642435c65391e7179e47b477d8f750d2a08f486e8fe71ade3dec7948f2f26be2c54993933f19f2073c0669215242e188c2978dbd224235aa9b0d00726c24b1477d92e519fe4c649868eff200e4d849628efb26ae3afc99e9339276e399c99393ab26794ce6990932b23cd4b9611e86951ee94cfe67f8cfd195a4c8486b8ca723ce2f3c8f68efb1eea1a5411e90dd1fce35bc7bd8f291e5e4d7c58a8d99197a32fc5b393271cbe399c57591451bae485c99f92e5082e125c6b091e326f246dc99c53b9844a4dfa9d5ccc3198e43747bd876308ce3c3c72f8ce319ca338463b82ab14a604dc75e93ab26394ede67f9319261a3bfc8039361258a3bec9ab8ebf267a4a6c77c8fdd200e4b1477d8f750d2a08f486e8fe71ade366423393271cce4ed66618cc721ba3c3c72f8ce319ca338463b82ab14a604dc75e8cf927573ddc9d9c9f7218606ec1538e99a3063d0c74c908ca5374cf4990932b23cd4d8699e8cff26324c3477f8d8926c243747f38cad1b32) (ReplayFast.packedGroup 6 0x3ca46b38b15200a4df4990939d14a64cf486b91ed23ce4d4c790539d99f24d3c67e8f7b1e52359c54b8cff185a3cbc990905520ee4e7499e90d723ce1c349a0ce830eb235e29ced34f19fa3dec7948d67162a30b467f8f2f183a48546388e83256635e294dcf7b19fa3ca46b3932116ce401c94d8f7b19fa3ca46b38b15200a4df465f8cbd15d64e7477d8f750d2a08f49a0934b15d632f465f8f7b19fa3ca46b38b1519fe30b47978c1d275e2f646af534ba67a4d2c79053419ef63bec7ba8695047a43749a08fe719fa3ca46b3826f103a3be46cc846726422d9c86d90d7228a479c9879021052e478c4bc8fe4a6833bec7ba8695047a437467e8f7b1e52359c58a826f103a3be46cc846719fe30b4797932116ce339c67090db21ae45148f38dd7261e408478189d9236e4d0294dcebf1fb24a6a5ecce5f1df236642338f0f037a0aac75e85671d322f629d7cdd9203a485c741802b1af14d2e9908b6721ae4d2c8a25341a682358460f93aea1b74cf460e8bb120a14e768f6939d21b54df66c4937d17924e547e993271dbe30b499f8fd3272a4df45ea93b6a67f33fc98c930d1dfe4df45ea92891df64d5c99f93271fa64e549be8bd517924c8480390dd1fce4e146b793a91efa33a498e82c9260e4e846a6533f847a1a547ba4edf9966057c76f53279fa64e549be8bd517924c9c67e8f7b185a3be479493b719f24cfc77d93590d82358299fd32726fa2f549ca8fd31ef64edc67c80cd19fa3ca46b39391270d4ede0ed855f25d63bec9444fd3985a4df45e493271fa64edc99f8efb27463bec5e18bc5264231f475591e721ae3fcc9c9823d0d2a3dd299fd3b71fa64e549be8bd517924c9c72f8e671b12401c8f6928921ae32cc6608cc71ade3f9c86e823d1f7219848a1933f263a29145a992e11d1e4cb40518d94a74732cc9ddcd6f1eea4d367f3934d0d294e4e86e8fe72752294c98e533f9b422f147558c7d1fe62ebc67e8f291ace441c734933ea76f3f4c67f9319261a3bfc9ca937d17aa2f0c5e28bc9264e397c73393211b12401c63e8ce719c23aac9db928923ce3bec86b93571fe62ebc9c990dd27763f9c7be9384a72708f47af8fb91ade29b46a68da1220e39a415592e1265a2764781887b1b354ede65989011dbf35bc76f8fb8a69b437411e4fd3a72a4df45e18bc5264e397c733932116ce33fc63e8cfd19ce33847558f7b1df23ca46cc8d6708ce3c3c7e98f7b1df24e549be8bd517864c9c990934d1df63dd49758695120208f48f393b721b54d369ca937d17aa2f146c48c7d1d5647b494490d712023fcc7dc934d04793f4e67c8a45019a3f4c77d8f7525d61a5411e90dd1d7a3f9c9c98cc1198e198499689d9014636548f187b314ae2d4c6af9021228a38ec7f9909f175e36b48835393a64231f475591e721ae294c7f94fd3a64e4df45e28c7d1d5647b486b8a531fe5436e86b933ca72b30b49ca823d0d2a436c9be8bc91fa63d7c6b7932727264e8c98e81cf26e633fc98c930d1dfe2f5472f863d1f0e3cb477d9357162a364c6dd921718223c82796ce6719c6339494493871982331c6618b5321863a3c1538f2d1b294e569be8bc91fa64c9c9c993a3263a073c3b1846726e633fc98c930d1dfe397c73390dd1fce35bc6748d351a764e2c7c78b151b26339c6708dbb1b52485c9ca9020a7473f4c9b9937d17aa4e8c9d48ea71fce3f3c9c353939fa61d8c233937319fe4c649868eff26fa2f545e493271cbe157c9c9939f25123bec9ab8f75162a1a5411e90dd1fce35bc6758d351a764e2c9cb8e83274239fa7e9d37326fa2f5467f8cfd1ef63be479493a31ace3a9c74393871df63dd434a823d273e33e46c990dd1b32119c5ea8da91fa640829cfd321273e401a9b9d37d178a4c9c63e8eab26e64eb49b0823d0d2a4d147f993b326fa2f249b993ad264e4d847af8d6f17aa08f434a934527364b845e28eab18fa3fcc72f8e67026e3e1c63b92891eea3bea9d9ca53263931de6718ce519c231dc6638cc327654e6e9be8bc5264e31f475582ab1fe54d1686b8f7526894d863b1846719fe4c649868eff17862f145e48e67264231f475590dd1fce35bc6598ce919d634d469d91e71f1e435c7f982ab26624c740e780cd26a14cc65d78e5f19ce086c9a891071cf236a48638f331e0d4eb69b9937d17aa2f145e493271cbe399c6718c7d19fa33947558f292752359c7f3881d030a437411e86951eea3bec8f6928921ae4ce46638cc31fe630745d782ab25c235cc4858e9d21863e1c53190b29ae739f46718ce1211a42245948e6f1ae54dce9be932719fa3dec77c8f291b32359c2338f0f26e633e452281cf019a4d4499e90d723da3bec7ba8695275a4df467e8f7b1e52359c993937319f2073c0669351267a435c8f690051ca62f5472f8e67276242c4996813aa75b3af411e5351962a30745d79351242d4dce7bd937d17aa4dcc7bd8ef91b32119c7878cfd1e52359c9be8bc3264e397c733932116ce339c67090dd1fce4eb477c8d9908ce3c3c67e8f291ace0614802937d17aa2f0c5e293271cbe399c9908ce318fa31ec6708eab13ee4a248f390e921ae3cc47f98c1d05563af48469089165239bc99853ada672479c6608cc7275a330c6638cc121ba3f9c7bd8ef91b32119c9938e5f1cce4c845b38ce319ca4d841559326a6c3)) (q (ReplayFast.packedGroup 6 0x309c612907097b34df49909319261a401c67f8bd926fa4c8498c930d200e33fc9d48c79185a4c7477d8eff14da21d49ab8d4d1d7e20741378ce723cd2f667f390dd047a1a545ec8c2d263a3bfc53688751a9a4b1475f8efb23ce4d5c5e6c81d04de339a5ecd37d200e33f47948d67103a09bc7ba8efb23da4b146c0875717b14d0e74c9363267a2ec49be9319261a362467f8f7d183a4d0c5e6932126324c348038cff185a3bfc63c8efb26ae2c5454b92931ade32b469a8d3b1d7e4d248f3935320112f367f390dd251630b477f8bcd1df64d5c40e9050a6873a649b1933d17623a649b1933d183a4c649868cff26863bec6168eff26ae207482853439d324d8c99e900724e24b146568d6f1fce437411e869526864d6c99e5343a63a2bac9a14bcd99fe4c649868eff176236045e6935d20124c7c7d49352979b2f3460e8de11762207454b9047263e2fbc80490711b5e0ef43158ab1223e49748894c79a00e49c49628cad1add3df66c490071efa3ee463c823d21ba3f9c6b78cad27094d369d4934d1ee94d8e9908b6721ae3f648f68cad194e3bec8f393b5979e4eea991d0c31eed4a6e7bb85371d794ce66ed90749d333a6499c8bd525363dec67e8f291ace4c848039323267a294c67c93b5120229b46a6821b27214ed674c929b26724c8c99e8a5319f20aac5ea8f7b1df236642338f0f19fa3ca46b38d89200e3ee4975823d1df6437475e91ed25124ed44fb84592286408443d9390a6472f0c67e8f7b1e52359c9908b6721ae4d148f38f7d1202198467c9145179736846c94e99a6724a6c74c8cfd1ef63ca46b3881d200a401c5e593231b2636849b1866122864dc48f68c131e414d8e73e92eb26e2304c7eb532397963dec77c8d9908ce3c3c67e8f291ace20746168fdd1b12401c67c890113ee3ee4975823d1df64dc486e91ed1842450c991939126c63af443d93649d334ce45e1929b1ef64c845b3933d21ae4d148f38f7d1202198467c8e9922894d9622c902097972f0c7bd8cfd1e52359c40e9005200e3a3479c937118263c8274cccfd1e52359c6d08d92a6734c845b39007267233e474c8ca7258a3f6499e8a5317953a6699c8cf926422d9c8038e99267233e49b28a53197632fc94d937d26422d9c99e90d723da479c77d92eb0eae45147bd933d21ae47b477d8f750d2a08f477c8d9908ce3c3c2568ebd1ef630b499e90d723da3bec7ba8695047a43747f38cfd1e52359c1378ef91b3233fc7f2897923c6368c5da907521f6377c0098d5f0f2a4c929b2ccbb197e4ce467c929b26fa4c845b3936521ae47b48f38efb25d61d5c8a28f7b1df63dd434a823d21ba3be46cc84671e1e33f47948d6726963af49968cfd1ef63ca46b38a9704de30b467f8fe517d625e483885631b464c9499a5365a67a4a6c7bd8cfd1e52359c40e900517624d948288c131e414d9667e8f291ace09bc40e937d200e47b46c08bd90eae4bac67e8f291ace20749b293689d333afc7ec933d14a64c848f3928919fa3dec7948d67103a40148754bcb9ef633f47948d67200a2f2c790539d9e8e40da9d7cdc520e54cd699a9074a65b3f9c67e8f7b1e52359c54b8cff185a3cbc77c8d9926594d2e6d190db976a4c425e5cc13103a2eb482853359bbe357a991cbb126654cb6996870d0a223a0c8f18d790f2a1d646af8b5720a94cb667e8f7b1e52359c54b8ef91b32119c67f8c2d1e5e41c483b87590ac635e48108e830cd6296c6af4bd9a286339e8208be71fc94dee2b683a120494ce694d8cfd1ef63ca46b3826f103a40149be932116ce401c93a9339253649d49bd937d1b12401c65f8cbd15d621d47dc92eb047a3bec8f690d722864cf486e8e5f1ef63be46cc84671e1e33f47948d67185a33fc6738ce105562f6475e8d5f1bbe4ec481084591e064cb44ec537ba6f64a6c7bd8ef91b32119c7878cfd1e52359c1378c2d26fa401c67f8cbf15d621d499192eb047a3bec86e91ed1b023f9c86b9143267a4cd45e590db1d794dee94d8cfd1ef63ca46b3881d26422d9c80392891d7e3f6477d933d26f64baa99cd2891d7e3f6477d91e7267a4bac5368d4d1fca2f9c5d690b318263c829d8c26f1b4a3ef293ad007194e240496292eb1df5436e22c85a50ace40848f18d5f1b4a25e46ef9072a5373dec77c8d9908ce33f47948d67152e4df46718ce51ca64a6c6538cc71986436c67c934f24ea2bbc82a906d26a2397c2ee933d21ae4d148f68695047a43747bb90c3037646249d890b0a4eb436c67c929b194e4c845b38fd9267a294c7bd8cfd1e52359c40e9274a76343749a78f7b1df236642338f0f185a401467e8f291ace364c2568da91d7a40844ff93b0a1b74a6c6538f7b19fa3ca46b38b1519fe30b4797937d26422d9c4fb90db267247b477d8f750d2a08f49a5914518aa4cf460e93af1abe3dec77c8d9908ce3c3c9ce50dba536329c7bd8ef91b32119c7878cfd1e52359c58a881d19fe30b4797932116ce401c9628fd91df64cf47ba8c1d0d2a4ebc11e8d5f273a49d29a5cf7b19fa3ca46b3826f1b424b2a9ced3b505563c2a94dcf7b1df236642338cfd1e52359c58a8c2d19fe3cbc99090071d1a31f463d929b17862f548f38f3922fa435c99c8efb086a4cf47ba8c1d175e1a549d7823d1abe43746c290211b5221ec883529ba53633e49a78cfd1ef6) (ReplayFast.packedGroup 6 0x3bec7ba8695047a437472f8ef91b32119c7878cfd1e52359c58a8185200a3a646718ce5204639b4360863d095a35847bb8ebd2626331c661815f21864bac0dd934f1bae3a6c90b8c171e021e14756531399ba401463e8c7b21d243b48be8ed7046642fc6909313199e3c82989ccff19fa40d4812888b034e3502811ccfd1ef63ca46b38b151d324c8467c855f276e479c80c9022999f39bc3178ccf1e014ce673e8ce319c24ce481b8e6f0c5e333c78f527b9d32135c67c80d7194e4d148758f7b19fa3ca46b38a97162a30b4802937d2642401c498927b25d64d3c836933d2626479c8a18dd7242e3044790527b9ef633f49a28e9909ae33e43608d61095a397c8758ef91b32119c7878f291ace2c540c2826f200e3bec8f68d81228639f47eb8e9919ba035c65e8cbf1c62362473e8ce319c240647dc823d1d7a4ce49bc8d21058a034c98b8f431bfe40dc78f8e6f199d4c4e4988cfd1e52359c54b906d162a33fc79792cd17e23a0c90c86231af236f497c533da00e47b46c0914317e2375c90c53399d324df473e87851e3e368c99c53419822375c90b5345a1d633f47bd8f291ace2a5c58a8cff185a3cbc74c937d26422d9c8039345194e057c2af92c523d233e477d92eb1bae4d3c83b905524321d646388d6aa68b43ac67e8f7b1e52359c54b826f185a33fc7978ef91d324df49908b67200e31f463d934501ae076c9628ebf23d243b467c8efb23ce4d047ba8695047a437499e8e7919fe30b467e8f7b1e523cbc7348759262635e47438e191d063c9c2e48d1f1ac14cf68388beb1fc94d168758cfd1ef63ca46b38b1526422d9c803934521d633f47bd8f291ace2a5c77c8d9908ce30b474c937d19fe32fc65d8cbd09ae33e499e8f7525d61a5493d934f047a307c82a90dd1ac21d642b18e971d0e408480480d2a67b3a6426b8cf9197632fc8758cfd1ef63ca46b38a9704de33fc6168f2f26fa36248038efb23da36048a19341269e3ee411e90dd262641c45f58fe4a68b4b1475f91e91df6479c975901920454c4e73c8f7b1df236642338cff185a33f47948f2f0eb2158c6bc8e8720423a0c71e93130b9205046b08d1f1e4d43ae67e8f7b1e52359c58a90051d324c848038e470dba0d541648249270e33e475f8efb23ce4bac9a793531e414d0683b90550e1a4d029b1c29723c53a6674c900719fa4d8c5e490eb196635bc7f390dd047a1a549a28f75267a3bec8f68c55120219848a190b114a64c747948d6704364e42858d36317923a648758cb31ade3f9c86e823d0d2a4d1499e90071eea3bec8f68c550cc2450c6d08901176e39f467e90b11ace3ca498e8aef22a62d1c9b88c131fad42c640e93711d4a410262ad0eb26c62f2474c8cb31ade3f9c86e823d0d2a3dd477d91ed17aa4d1499e8cc3198e2edc9be900719c633947be8c55183a397c529813705563e1c97090c303760a9c8c48f4321623f9c86e823d0d2a3dd45db8cfd13ee4c747948d67030a35cc6c28d9ca16342c48a18c771b42375c22c90751b36217c43d91529b0b36a443d9106a1d74d8c5ea8bc31d324c8498c930d200e3a3467f91e71e72435c77d933d185a3bfc9a6935721d64d8c5e190071d1a3ce477d8cff26324c346168eff26ae09bc99091e721ae4cf45ea8e9926fa31546c282ab1df630b49a68a53263a33fc98c930d1dfe4d5c35a9331047a1a547ba4d859a9a368496550eb9efa43ac529931d14da353410d9390a1d72f0c8038e8d1e723bec67f9319261a30b477f9357103a4c845db8bd526e2306461090eb1df633fc98c930d185a3bfc9ab8a97269a2f249be8a6d1c4e4c746c98aef1b5241546328d8521ba08f434a8f74a1d735346d09391117e43ea6c2ce7919fe4c649868c2d1dfe1d8c2338fe7204235bc69a8d3b27163a0c8028f3b1cfe3c045ab8fb7044e36140b48e3b02824724840533197921d8c23390dd1fce35bc6748ceb26614d8e74c9319261a401c67f9363267a2ec48758ca7200a4b1477d8c2d1dfe4d349ab881d24ea401c8758ca7258a3bec67f9319261a30b477f93571d324d349b1933d0ec6119c787937d26422d9c9a18a5305564c744fb91e91bae3dd434a823d21ba3af49d58459276240829a1cc1d200e329c9628efb19fe4c649868c2d1dfe4d5c40e8bb120a149d693a931d14a641446098f2097b3158c7c150eb9d324d8c99e8bb126424c64986900719fe43ac5298bd91d324d8c99e90eb14a64c8498c930d200e33fc9a18c2d1dfe4d349ab931d265633fc98c930d185a3bfc9ab826f26fa4c848038aeb276a479c8a18da325954cae75f932b23cd4d0e60e8bb126fa401c67e8efb23da4b146c093431df64cac6c053439ace3ca498e8aeb22864d0c6eb8bed17ce48349848fe4a68742cc935806f17d247347f24bd99efa2f645298bb1200e33f443a8757263a3ca49d48d671fce437411e86951eea3bec8f6934322852f669628efb185a3bfc9a69357263a29b46a693439b462df487d53b5995a4ed2875d0eb21ba08f434a8f751d324d8c99e934317b22ec49be90071df647b49628d810eae450c9ad8b4700de46848e680b11fca2fac8388da3117e45429adce7d263e3f5a804cf59262543ae74c9363267a4d0c5ec937d26424c64986900719fe3f9c63c8c2d1df63bfc9ab881d152e339c6b78cad1d7e401487591e699cf))))) (q (q (q (ReplayFast.packedGroup 6 0x47aa7f0cb9d1fc14d96761928ca52b3d8475c5279a4f22d9c5e78bc925294e16724937ca55b004c9564bef9826397c40c935b9eee40fe478903ea6132c3475e532b91d24ec661f923ca7570d6c88353439d263c0a93ad1c124c32fd49305331925647d263bcc3f255d35ce25d8a5d275e466c82f53718eb237945ab91549f9b3f346348ecca1632b248224c55981e40263a18d649d2f408486e4ccf9bb6306c25f9212a627376c9085023983603049094ce5813e41d2671cda70bee36666cf910ca75f172420e8f84a68b06043179024a6f3172499cc46120bd4cf638f8a5b20ed4ed624c85a31f1d360628992369f3f3e7c81252719b7236dc8894e7d86a6409265ec8f1101240e29d4ceb5204931e65db8c11242e48546de8dbb02663fe48848f8526c7310489453bba32e442a958c6e3176e36f46dd92b12215360e6eb920ca2fb21ec6d4915299c32adc51d8f8e97e32adc51d937e9fa33a448fc4f418b8208944a98f40a5f3310497c52858b82307c90b901d044a3d0263dc22512a63e128c3c915239a41ca987cc41253949f679783bd0c5649f29dbcc171baa4072803cf2f034e02849944d6b9e5e1c843549328a69f22d47414f7b8612414a94dcf0f253643725f4c66b21114e7e68f921d9c6e491a990c75922413b7e4789046a5131d646208b57251133f667e8f2ea51337948904e999bca3a6267ec32105264ca27becf7d1e5d33fe67f8ed29b0b2edc6c24f7d94762adc994531d863e369483a4e998f6e44829a6ca891cc533e679784990b464ca29abcbb10556414298ccf31211933fe7c68f1e9b13304c9c3c14f21653f967f28e4521514d7e2bf9032a6fb4df49af93871b42362467f9319261a30b477f935704de33e49a68e991b264c740ed92cb1ef936269af938719f23a645ea8bc926fa4c649868d8919fe33f477d92890abe3b7c990935f179233e45ea8efb25124e1c6c48e991dbe36849be826f25954c866b38f29185a4c7477f935d1bae36845e18aef176e442c7fc9153232e4c8456285b4a64302c4220885f2682486482a906d20e631c431e932117024872990ce6b184e0a0a9c3d35f19f22f5474c93871df64c847be8cff26324c346168eff273e4d3498e8be926ae2c548028d931b76485c6088f2097d32f247ba8695047a43747f38d6f1a6a2fa267cccf919fa3dec7948d6726be4d3c6d08d92a69f33e47bd8cfd1e52359c54b8cff185a3cbc9af8bd51d324df49c38efb26424bac9a78aef20da2c546c98dc51b76485c90c8c0118e24be46b55321a642401c0af82c91a9933e67bd8cfd1e52359c137935f17aa3a649be8cf9273e4edc6d08dd71f7943ae2e4841d26fd4d7e990900726be3a64875930f1efa2d9c16491e9258a3bec67f9319261a30b477f918726ad31f605081a707424e02987d0eb200e4d7c9628efb185a4d34987931d19fe4c649868eff26ae2c5475f8e9926fa4c845b38c7d18f632cc12491e91bae4a1490b8c1f1e763f447ba4c7b99fe4c649868c2d1dfe4d5c54b8b150ec6119c78793212506479c63d8cff26324c3477f8d351a764e2c9a48bf098f735bc7f390dd047a1a547ba5285a6324c3467f83bd119218ac9424bf19e763abc5f886c120ed31f6803935f26422d9c74c8ebf18fa479c12491e9258a3bec67f9319261a30b477f918726ad31f6729935f261e3a6463e8c7b19c22f5c8be8d8318224eea6c1ce9902b23374875900726be4b1477d934d261e4c749dd8bd71df633fc98c930d185a3bfc9ab8b1518fa31ec4e29353241a0ef4293862b1b92375493f90051e02089c8fa87f31eaa44dc6c18be8a2fb42fc09d8233236e326c3b78d211fee45f29ddd00726be4b148028f2097d334ec9a4530fa00e4d7c9628efb185a43ac3b184671e1e3a6498c930d19fe076c2af8f7d25064c3c5f48c1f27763cea5f4d35f21d63a642af937d200e4b1477d8cff26324c346168eff26ae09bc9cf81db1efa4c8475f91e7162a3efc5f48fe4a7774e2c9dd530f9d32401c9af92c51df633fc98c930d185a3bfc9ab8b15273e43ac0ed8f7d26423afc2af91e71bae09bc9be930f1cf248645f48fe4a61f401c9af92c51d324e7c87581db1efa4c8475f855f23ce326c3b184671e1e4a0c1f4937d1df633fc98c930d185a3bfc9ab8d2104de1d8c2338ce11eea1a5411e90dd1fce35bc6748ceb1fee3a8440a90c7261e3f94810897926c54d7e8758e9906aa4d7c63c8e5f275212b43608cff26324c346168eff21d63a6406b8f7d06aa32f465f90071cfa49c48f68d8125c2450c9da933d1cfa3f5c6eb9019182224549b791cd26720d9c7509378a67b3cec6b38b1520323f5a9afd0072642329c77d93b523ce450c8c3935e98f34ea48758cad26fa31e477d935f152e339c6b78fe721ba08f434a8f7498f333fc98c930d185a3bfc9d490eb1d32035c7be835526fa360463c8fe721ba08f434a933d268a4d7299ed00723da450c6eb8d8124e249ec99e9217243241dc600852f17d204bc39788d11f0a47343ac93af1d9d49ee0bb91970e5e41dc82a870d0eb23e129a2ce991cfa3dd480383551df647b48a18b1501ae3df480c8fd6a75343ac74c80d71efa0d5426b90071cfa33f498e8f292752359c7f38b1521ba08f434a8f751df647b46c0914320323f5a875d32116ce401c875934524f64b1475f91e91ef6) (q (ReplayFast.packedGroup 6 0x39545be85f7002636746cd8aab1c924144407919727463ba43c081bf213206bc1d58e93238a471c84e92031c0e3c8aa21d4411f3a3ae477854419baa304c4e28519241a3ea49c3543f9ec24d82a1ed43d28763d849d68fe11ec250fc75c8ef0a87f3e746d18bb527b22d1c2009150a5bb2ed46d78b9b06324b74407925723392f9e2fb8d9ea87b3d8475c8ee6a2bb427485186ad1de950c660c8ddb1b462ed430f94310c3e30646ed8da317321e84407806f22ba46548e6943d242150c6859943117ce367c36490c0a87b4f14904543b9ec24d82a1cc31922a150de3f98ea31eaa4dcc9cd913f1a4a44e4a1acbf52459446640e8bb7220e25cc8284c4397620aac5f050e38fd233cc7d64e81826e15448234fdd9fba3be46b78fe721ba3d8475c8e811dcd50be8598bed24193a067ee8ef91ade3f9c86e8f611d723bc4740942f194e4e546d38bb521f622fc7249106a85f3f7477c8d6f1fce43747b08eb91de247ac746942f253e35f487183551fc14a9e62592a6a85b00ac9bf50e39fba3be46b78fe721ba3d847408eb91de23e7440e8bb51c923622772c519263d3a067408c4b1dc950bea178fdd1df235bc7f390dd1ec23ae47734d799b462ed438b90fb117e441aa18cc1925b950be7ee8ef91ade3f9c86e942f1a723d8475c8ef123d63a348a08daf1b463ca46b38f371fc250c46538bd7272a308c0af8d78a8633f7477c8d6f1fce43747b08eb91de234e479494311acd50be7ee8ef91ade3f9c86e942f21c63e3c7b08eb91de247ac8a0942d1fce43748f58e8d1e6e3f8458a929f1f3a35f480c80d71dd5438ea178fdd1df235bc7f390dd1da23c4c22990e30f9a3ca467d8eff1886311c6258c4f1ec23a047418eb91de247ac7469141265a35d46d78da326964b8479b8fe12862329c2989395184644646ed8ddf23de3aa48f24d799dd6375c97393a1267e35e2a19ce251d9550b67b08eb91de2329c9ca8da3176a43ec45f8e49272150c67f390dd23d63a3479b8fe1162a4a7c7ce8d7d2032035c7754f379b4620745d88c131e6d50be7ee8ef91ade3f9c86e8ed11e2634cc7198d3118ae34947b08eb91de247ac7469141265a35d45da8da3285e50c47f08c9b1ac23a043b78cdd162a4d2c970869b285a14c475680171d363d947a18e0121e60d04431941b206d50c66d18bb518263a0440e8f37a1f64f645be8f9d20a2329c38b9394a85f3f7477c8d6f1fce43747b08eb91de247ac7468c57285e30545da91eb037a3a0440e93d920a23e7438b8f36a85f3f847408b15285a329c9ca8bb51b4643ec45f8e49272150b68f5929f1f3a35f480c80d71dd550ae60a8f8f130e43ac2de8c3720b9508e6e79422a8530d541249282a84f197c8124bf198a231345f854258a264872a11ca6b1fa950868d280b0a83f0a2c18892daa83b146424792daa837395487d5419917220dc8ab54179bf2053c46a9417213206ac8f182050a224112a0bce451646411428891e29f5740147d5535b9826397c2dc935aa82b36fc8a85413917220dc96d54118236025495f540f900a38d27cfcf9f240d4e3e06b938ea81b377ca05d07515424302a04cd3b1a6a3e3ca03cfe91dc634fc69e8f2b185a3bfa99ac429266a49a2a02cdf905fe42646608b2325063bd465f8f02a8070d5412492eea803314c94c8f67277e3f229ffcef521354ff67338fe708ce0ee431491e320424fee5918df9213132f67c08f770f4245ac65e53f98eae198497753f79d1a4fc45e48bc31eea35bc77d8cb31e714fd66079212a7e7483c8d292409e7f3d2c79f4f678b8231446268f671a5e47929f8d3f11ade2f3c7ba8efb24dd4fc66568efd25894fbe6d18c0f1bb641d452e91950e86484a9f5d3ed25de32c465793eaa7db32ac65493eba65a35d29f4cd3f1a7a33b46748e93227a021c78153e798221e844079165232e49a45de4f9b8b323e6c7b79286a7cb2524828907127c7468405853e19a4a43ba937d26f1d1930166ed8c0f1b4636bc5ce8b9904de0614860907524263e345508bbd1446208c92c93cb186a456460290faa7bf4a6487093bf99f64efa9eed3651ade3b0c74553db839244f29eccc13175a053c30f90b2a70f304c5d69386a7af310c6239158a7ab326c2bf87851fa33f4481953cd9c4a4f329e9d24922b13a066b385c108a63ca474090e31a6634e46278f4a9dcb170477253d18f5e3cea9e6d3cd24e54f3e8fc93cd869e47ca96cc45925b14f2e6199212a79341d48608aa117794f1e72a8d6f1cce08346cd909d1e06381c77a89e71e454f166e885f121814f0e0a789c524d54f066ed8f8d0be2465452e90c0a61726a42f88dd7261648329dfccf71f12437a7f5cdd5181e3e347f59268a02f39fc0158fb6a6eb27fc17f8c82a68f3d849d6d3ad22814a7e5e18f61272d36566d58d94a48b36cc922539b9a4e34b487853459a424d12950d2a127294ece7619394a6c33a349d6d2a123d53ac65178eb0a72f3b0c7ce4fcf9d7247ba753cdab1e5b0f9c87d53739a36345489c4d9587ce45429c9cd21075e4092755cfed00dd2f160e38f68a74737349344f3f9f923cfa9acc18521f6484c72a8e6f211d4c1e6b382ed0f9a3d247c18e631bd23dcc6988d5ea67f310c6239118a64f071c7414fd39a4240929cad1eb1af94cd63fb920ea65b2e7476353259ec23f847468eb91de2) (ReplayFast.packedGroup 6 0x33bc6758c9b0ec6119c81987e9002e3d9474e8d971c02382c70a8fad20c60d0499153c1981e43747f386951eea3bec8f68d3f1fd2437c61691e11a7a32b472493dd1af6368c6ed93c1290e40e46ed90dd1fce33b46748c9b1c921d8c2338f0f19be33640ed9409202640849f78ebd0afe0bfc7fb82c501a64c5c7ac8e151c2e428a81ccfb91bc24f5c80c5473a8e63dda7bdce41065e3ddc31e83091ef62a0c3ac903902de3d2aa43cbb5181a34847c084010a9a35929f7cab527dd41e681b9078a8eb51d47b0944ca90b375c60b9210a907217c96550139b46404ca25885ea9033b8c6c892d4a8eb5174a3a8f6106aa4a82a3fd265012d51f661d86c10a9a4172a3dc3bd0c563d2a969cc3b0d82417a831c1770c7a418c93d8e4525a53dee31e8f7aa8f33d841aa92a0a82f505c5c6547799aa3b74751945b002e3224819506381920c248225417a6e63d928f2c6c120b948b63f98ea3245a44e28ccce8f11ce516a6c8ccf71b21517e67a8d90a8eb51d49a3543d837e387c9e75475a7a65172a02cf3121154f4e7b092a11b462ed406b8eeb1d860dc42008d9e9d8740647618f9ca7af368c6d78b9d06e215e48eb93d727964f4aa2ed45d0ec6119c7878f15280a51d486e8fe70ec6119c7878f150d2a4fdc7f08e4918263662a3ac6951eea2f0c7eb8f9ca80b4a7ca2e5473828e430aa31cfe70ec6119c7878f150d2a4fdc7f08f751df62f5495b8c130e2e36629abc5f726ae47540374d999b4e2edc6cc9051168e454445f9152a8e345440bf4d999b4e2edc10d8b7d1b315176a2e90dd1fce1d8c2338f0f1e2a1a549fb8fe128e24a347ba8fd70ec6119c7879283179e437478a86951eea3bec79c9463228251cc1558bb518263f9c7f493df28da2d1ca025473979e43747f3876308ce3c3c78a86951eea3bec79c928328c645049fb93ed28ce119c7878ebd28d24372a38d45d21ba3f9c3b184671e1e3c5434a8d6f195a35f47ba8efb1e7251c486e8fe71ade1d8c2338f0f1e2a1a547ba8d351f1e3a2c7eb90dd1fce35bc3b184671e1e3c5434a93f71fc22ed49ee8c1328e643747f3876308ce3c3c78a869527ee3f846b78f75196e32d49968d751d163bc46768ce9176a4f743d0880f168e01bc8d09197289602c48109475168e512c407919518261a54a208f8d1f723b4c804943ca8eb3c7ca3a8fe71ade32dc3b184671e1e3c5434a93f7196a4cb46ba91cf1fc22ed4a2f92e10bee47546e28dbb233222e45369408a3330aac6698a2f1c56466469f8fe71fd2437c61691e11a7a3bfc7458ef10ec647947f48d3f21be505c4a68f88a82f334c5178e2b0ec63ac45368f55281224f4a0b51e59da61e040df91e51d6229b41f88edd1eaa50248b78353127a4ff48329063111e39bc72b917b28ee05249c98f80a8ef390464981b6a3cb334c5178e2b1bf234f47f38fe9185a34fc86f91e11f9234d42e08763037e3ac453683f11d463d54a048f97170624f49fe90a9240e426473a8a191cf241a48f29054a8eb3ee4a228dbb08024542a39d4471f963ee45369408a8e343747f38d6f195a35f434a8f751df63ce474592b71fae43747f3869527ee3f846d18bb527b22d1c2009150a8df30645da8daf17361e844078b47249a10048a88dbf187e4672a36c5f7185630945da9149187e167aa02ce4915d641445298ee2a8d32ed481f8f77028e066c6098df7184a30a4787935b28d251ac81089ff05fe2aac84684e306ce3c148998e93280a383c84e546b976a36ac6cf86ff1bde434aa34cbb516fa39248285467a1ba3f9c3b184671e1e3c5434a93f727da3af47f48f7527be4a349ee880f168e01bc8d0919723a202c48b18f1f28ce3ee4a258e2b1e1e3af40cd8c131bee4a347788c25184e43747f38fe9204227fc7248cbf15d64e8c7718ed314a64a4c82987810a4e426485d81af1cca44cc7498ef51e0d519e3b184671e1e3c5434a8f751df64fe28b1cb472292203c8ca819b182637dc34a8f751df64a347788c2b184a2ed47c6944b1da64084710878113fe426449e8f3127f23ee46ea92131cde30fc200859f1cbe4dd2a31c76308ce3c3c78a86951eea4a347eb90dd1fce3fa49ef8bcf28c639243b18467176a304c6d18fe71e1e3c545cc93dd1fd241445298ee316fa45442bc885f104621d47dc8dd727912e9e5da8b992166414409b8b7d174e458c87e53c9a7464f22a32cf8d2791518e6d18bb5168e10048a85461877a18ac7c24f93a1ba40847878f931d79517e6698a2f1c5637e47458ef11a7e34f43b189ff28aa24f484c8e4914da1e04a0494171da550f63c08e2721ba40846fc8f0f1d7a066c4ff9099035e3a4c783543f8c3e378460e8be12166188c5f6944f1f7d5176a2e943f287a3f847898ed1287e4cb47b092a11ebe4d946b78d750eae3baca218fcf238a5122a2ecf612899516e271908b1ede516601790f2a8af294c82354559eaa3ed4765802f238547963ac91e4a01317dc5da8c3f2011514e7b0944ca8a32fb49cb544f82ee0dc49268c08a89b3ae47734d9d9cb2203c5a391972896367484c8e490f024e8c774544b976a004c6d59150a07f304c09b903e9f4b3e9484650039f6a3642a24d36528922ed44078b47232e45446dd944520055126a238f9d1d723bc2a23c519270d511660989c5238f146490651c5945e38ac6098df7176a))) (q (ReplayFast.packedGroup 6 0x4064934901d1e723b4c7418d7d287a364c9d08d8528ee39fc8108459280d4a0e6b78bcf18a64a34941927726963af464c8e311de21a547ba8b151c9232ec06b8fb91bae30449348ed3180a3c7c6ff8cd5287a387ca1b547d9bfe15fc64d869b19be3364a3e90331912321c93983f11dba3a8c271943521de348c3c48fad28a3072481b540986824242821cc3b182a410aa3cc4e30d3613cc317945b031e40daa3ac66b1c76426aa31d3dd1ec243743b184671e1e3c5434a93f7103a3f84a31947518261d8c2338f0f176a20746568d6f24ee368c87d8b7d1c924142a3acd7d1eea3bec95b93d91e714f4e9e98fe721ba51d49a3929f28f14e5e4e29396a7a73f9c86e8f61289a3f9c86e929f28763f847b092a128ea4d1c7898ed1265a35d4a3293d31dd620745da8e49162a304ca048fcf238a514263dc2ab20a1514658a881d216643eca2894879b76483276fcc13026e3b7aa04cdd52166514490653d38eae4a82a3acfe721ba3d84a268fe721ba50eca3294751fc24a7c9e9545da53e3d8495080d71d863baaa3acfe721ba3d84a268fe721ba3d8440e93d91f3a3ae47785465985a5194a3a8bc31f3a1d8c2338f0f1e2a1a547ba8fd6a45339346ea9228a8cb5194a3a8bc31f3a3bc46d3876308ce3c3c78a8bb528ba4a7c75c90dd28123f9a6bfcc15201150265e48d6f0dba50245778bc91c920b248a991091f7215e4a308c78a8cb51d43b184671e1e3c5434a8bd517863e74a2e9465253e3dd477d92b71fae2f246b7876308ce3c3c78a93dd1afe369c5da809515de521c8864d7fa8120de464d8d3d1a7e2f247a990df23c23f2469a8f8f21ba33b46748da7176a36bc5ce8f0f1c92076c7dc8d7f18f63e041b885791a422f9c8be8ebd20420bfc22c93bd1fed5196a3a8fe721ba4a7a748ce911da9472e7f691cd23962e646ed946498f730446eb8c23203a4d049d18f4b0dc6316c88792631b8d35fe6088bc9187635fc0bb83710af231ec8ec91530dc6086c99c8f4a9aff30446eb901d1afe4d02a00cc3b10aa4c6a6bfc2251e9547c6a388f8ca8d7004ca3550d5850e1a6c78f93c11d794fbe0cf8c111bae378486e8fe71fd24a649df926d18a64f5c9f7921719ba23247c053c1981e4022a3ad47521ba3f9c3b184671e1e3c5434a93f71dde4f0486a8695251a3dd47eb50d59ade3a2c7ba8fd69ddf1d8c2338f0f27da4a0c6b78cb5196e3c769968d749eaf3d5c9fe4d5ba23e47f63ac93629ecb40cca2cc0171d363a8c76a81c928b12f9e6d18bb517cd4f5e1b891d71f1a4f5aa44cda3176a1b242008d9ea7833924a3a90dd1fce4f747f490df0ec6119c7878f150d2a51749e08c53251a4a64936928327be50a49c78f75277e32fc65d84d724ee3ee47718de11bae304479f91e12912335466e8f1f1f0223247f593d7268152263b184671e1e517486e8fe71fd24f7c7719489182237849418e3125324efc78a86951eea4a346298c51189a30ac6128bcf184e326c63990df176a36bc8f08fc91e9634949f78f1f1bfe0a1c7b2931720661f641628b65190a0cbc8fe8f771cb6356c31e88fd1e3a3954777869313ba0e22777ceef21aa47c46bf940115ce1972a00d4010bea0e6c41d54019822375c6d18b992802367ca3d86910d920dc4a059335177951ee27580ef16f60c5c4d6540182ea244c540888715f14f06a2e8c9b1c9251d486e8fe727ba3fa486f876308ce3c3c78a86951ade32b46758cef1a6a34f469f8e8b185a35f47c78f751df6478479c8fc927823c7c6ff8cd5050e500416486dd1c563ee4a048c11138a51ec9a9817706e2465c8b591d90e5e3dec81c90330fd2005c74e8d971d463f14647894d218646cc7bb8cf31c22418aa00d0dd1fce1d8c2338f0f1e2a1a546b78f751d164f0478f8efb23da34d47c78cad27ba35eca00828719aa37fc86e8fe71ade34fc7f490df185a478469e8c9b1c92337c0ed8e25281251f46b98bf7182a3e046908ead245a321c8fc4d73a1ba3f9c64d8d6f1a7a34fc66a828728fa337c6ff8fe921be47847458ef10ec6119c7878f150d2a35cc6de8dd11da606fc93987f31dba3a8c27194352272303451987891a4240cc7c08c89065e10043608f77101251fc737814928e551fea3f8eec9ae743747f38c9b1ade34f469f8cd5050e51f46b990331912321c93987f307e23b7475084e31b463f9c6b78bb50ec6119c80990211f5e4c8aa00cfb92032521c1b84f3fa5324efc6298c51189a437c67a8d331e7d4fbe6088dd71bc243747f38fe925324efc9368c5327de3fac75e93d7268239e446485271f0250049cf8421284d52266d18bb51cbe15fc75e85f7156a469c0588ce6a073397c3d4876f1eee3e0461d9042a90f368c5da84011b3d51ce81b8ebca6474b842fb8ab51b3e1b2483a4faf9a7e34f417f8ff7206e348c7d7547d9c4a337c6ff87e9002e33cc7518fad129a47e26b9cda31fce35bc69f8fe921be478469e876308ce397c2bf87a90ede4b847bb8f81156a30ec4048d7320e94f0686e8fe71ade34f47f48c2d1a7e437c8f08fc91a6a3e3c6778ceb193639249ee876308ce3c3c78a8c0f278220cc16486dd1f7250246ea89c5201251ec9068ebd02ee0dc48cb857f22d64764397947d1f0233746908f7b20664c8c3f480171c12384474e8d9720c651ca991c57f10663f9c6b78d3f1a7a) (q (ReplayFast.packedGroup 6 0x1a54659932521ba3f9c6b78f75251a3f5c77d8bc927ba2f5c7ee91cb1d7a4e8c3b184671e1e4c948e58ebd25063c5434a8cb321ba3f9c6b78f75251a3f5c77d8bc917ae4a4c6098da31c924d5a949c66125214e8e7dc93e7252217dc1558c13251a3bc46298c51189a30ac6128c271fce3fa486f8bb508ce39244fb8c7b103a203c5a391a125323cfc8cb9149289602c49df8f7b23c24e8c2cf90212526414c7e48ed3181a0ee438f8e791e963d9c71091e3066a4b028e5d283196232bc3b184671e1e3c5434a932521ba3f9c9fb932d1aea32cc6b78f751df62f5c5e4928d1fae4f748e58fb927ce4a442c88fdd197a3c7c5da8c271856404c6098ef11fd239244fb8fa5103a2c549ad93a3173e06fc7694fa598a631446268c25184e3f9c7f490df176a4a6479f93bf1ef647847e48a5327763d2c5a391a1289602c481090531cf23d6a9f3cde118262ed46d78b991b46375c34f93e7216641445be862323aa245488b86492419472e941876308ce3c3c78a8695264a43747f38cb31ade3dd477d8bc917ae472c9418cb3264a43747f38d6f251a1d8c2338f0f1e2a1a547ba8fdd27ba32c465793f7265a35d465e8f1f1fae304c7f48bb51c9233144808fa5103a3f145be90509f4b38946698c25184e4a6479f93bf1ef65154529800d20a2481c8d08e790162414a8e5c661252132f65da8c2718561a547ba928d1fae404c77d8bc917ae32f46098bb51b5e2f5c6d18ddb223a400c8e58fe71fd2368c480916aa3973ee46f0869f27ae41448598d832396188c3249116997b4a442c8819b0cc23ee46148c53184a51ac81082ff13fe37e49468ef11856309c7f38fe921be2ed472489f725ae3fac94c926d1e7e3b4c9df8f7b23c238845299099197a3e92809ce57028e40ec7bb5473976a469c3fd928e997b4d6c0c085b9197951fe0d38f3a9ae74ab48105003976a2d1c2009150a8732ed46d78b9b28712e9e6f08bb51b5e2e6c6d18ba728731e844078b47249a50e48ce53bb94a6166c8284ba79b461a7c5d3545f923a40928b5cbb51ef64a6420090faa07704dc478903f207645ac3d053e79bae01bc8e6940b27ce430288ecda3176a28c452991cb00de4142992cf61264a513283cce5124194c96941932520f230440af8eeaa0f34c949418f6120f23ae49ee8fe71fba447499292831ec241e475c8ef123d62f5ca2f932502be4a0aa2fceeb218609248a0511da3de44746588caf28764cb46ba828719aa37fc64d8f611d723bc46d3853126ca3d4c5da8bd70afe40cc3f48b8d002e418c8ba8e931d463d0ca1e8ee902be3bac6e6842928be4b646cd887b277627dc973511d9e9e057c7758eb91de247ac9b28bd7049217dc6d38bb522824b9c6eb8be719c647541b886e3185a407488e53c9973245049738dd727914eee9dd920ca8bf517c973828b1c56400aa2fd20d162a15e47c7915315de5206a2f9480a0c738cc6929416a18737546d38c23176a36bc55693d7239648348878ab1117e445c87f8b19232a52126cbc7b921014f265f386910d920dc49e45039812a2bbc8874f7ba8be3cac7715079a5063d8465393951d723bc2701ce091d9545c66f39240a64b3d84992944ca90330b4a404fc59b4643ea992cfc526494d5e5da93569f8b4a0c7b08fc5194e4e5475c8ef09f8b304c7248d98a85347ac9ca8717228151966538d99272a4a547784c7b976a31ea777cc3f22254ce6519933f834244e29e9cc1127454a0e94193d30ec6119c7878f15267d3d962bf8f64a67f1a5499f8d6f1d163dd47eb533f8d2a4a347ba8fd6a5074a0c99f8e2b267233546ff93d30ec6119c7878f150d2a4fdc77793dd28ca2c5472482c90dba50a47dc8d6f18224e8c6748ced1a7a34fc7458ef11da606fc7e287f307e23b747518f551f2e45c427187d5127a380aa16d3811bb2485c80e942c9c0b2d6c52f913c9c07005c74987811066326ca1a92031e4642a47038e031c0a44e484c8a331a461e24819913d2146322468288d9095e41e299fd28327a61d8c2338f0f1e2a4ce4a328fdd27ba3fa434a8bb51b5e2c543b184671e1e392416486dd06aa50a47dc8d6f1bc234d469f8e8b1eea3c7c9db8dd528f63a0c9de8da71b26441c99f94810dc639faa3dcc0f1baa27149065339a7a64f747b0876308ce3c3c78a869527ee2ed4a32881d1fc2304c99c928327a61d8c2338f0f28ca3c5434a93f71dde3f849ac8f751df620747249272a6733af41558e4920a14ef66be8efd1e7147166849034a4e7304c9c394379b324b6a6c8c54528b73c1484c53598ec6119c7878f150d2a32b46b78f75251a304c9ee8f6121ba3fa45da8b15103a39243ab8aeb26b23b7c7dc87811eee051c2dc92d71e3e06fc5cfc19b176a20747ee876308ce4ab485990512042390452989ff173e517c6c8945aa5af304c58a8185103a4b5c6ea90b30e7a48329acce4927ba1a5465687571ade3ee494693a3280f3b4c7785283a7a64f747b0876308ce3c3c78a869527ee3bbca329463250651949e994630ec6119c7878f150d2a32b47ba8efb256e39243b184671e1e4f4c9ee8f6128ca4d2c75e857f19363c5434a93f71dde1a6c6d18f751df63a2c7788d3f1a7a34d46768ce9195a437458a94071e1e4d2c75e8da3176a09bc6078ddb255a41d47338f071d2a4d62a03cf1f28fa33547dc8dd71822) (ReplayFast.packedGroup 6 0x4fc49f593dd1ec22ed469b8e85184a309c7f48d391fba4fe4712890119a64a5c6d193571d7a51549cb800d28a6481c9e49050a23b304c5e793f912024a5c6d1911d22d54cd66e69334a77b4f0c3b184671e1e4a0c69d8d6f1e2a1a547ba928d1fae4f0c3b184671e1e4a0c69d8d6f1e2a1a545e78bc9277a518c7ba8efb2236500c93b511b8ec6119c78792831a764f0c6b78da3193238c49ee8f611e2a2ed47f48fdd1c924e3c26b8fb922364a0c69d93c31ade4a343b184671e1e3c5434a8f751b1e2f3c5e88c531fd63c7c66a8dd718224f747b08bc927e23bec9f590d51b462ed47788d371a7215fc8718c89190e520c58a90fb24d2395476993db2879520e94193c327ba1d8c2338d3b1ade3d8486e8fe921be34dc69c8fdd25323deca418f88a2373af49998be725321b247bd8bbd956a4b2a7c4d02105fe4f6c76a81c91f114f6e751943527b5520e6d1944b0246520a7f5cdd7182237846d18daf29123fac860940b177a288c8b2919524b24f2c88d5463a7861d8c2338f0f250634ec6b78f150d2a3dd49468fd727861d8c2338f0f250634ec6b78f150d2a2f3c5e493bd28c649dc9f88fe127ba3d8460991631fba4f0c7f492831a6e34ec6b78e850ec6119c7878bc91e2a1a549f88f751df64fac94694691e3e38ac575939728a6396460993dd1ec22ed4724935928ce41428b1cebd0556458ca368b46a2c7392463d4f579eae3ac2a34d28327861d8c2338f0f1a7635bc78a93dd1ec22f2434a93f11eea3bec9f590dd22c651a2a31d2831a764f0c6b7876308ce3c3c78a86951eea4a34a318fd6a79339e440e91a1253202c48298f7aa8c71d8c2338f0f250634ec9e18d6f1c8e2f2478a869527e23f845e793bd27ba3fa4a31926d27be4f249418d3b278635bc946876308ce3c3c78a86951eea3fa49ee8f6117924fc477d93eb1dc63c7c6098da31c4a4b8469c90df23c2314c69b93971f0206f42009472a5c33af47249356a7934f9c7dc4ee398262f3c88e8ee310ea4f9c7dc53c39fce43747b093c328994a56724855f25962ad4771545d9d6a40d29e1cfe721ba50ec9e1945d1fc209247f390dd1e263b44941943b265a35d49e1945d1fc214c47b0936517ae329c69b8d39275a368c94a8eeb18223ae477891eb272a4f2497090c31f9e3d9666a869b193615fc7b29033129a2e346179286a187304486152959fce4374a1d945d1fc2057c9e154659c4a3f3aa2ed3c31fce43746098ca728ba3f9c86e8f612786519433093aca8bb3baca2e9395252a3bc29cbcd21030218bc66b8ecb1dba0d4c9a28d4b206951762478d989f9f3ae48f7546598263f9c86e8ca71c8e5194a1492951de14f6e6ff87f31dba44e42718d2327b640daa24c4dd2545438e2bf8cd51bfe3d94819894d21c54f0e7f390dd1ec251347f390dd253e3d84950943b27863f84a248f4f1f9e3f9c86e8be706e251727e7c355268d51267f390dd28764f0c7f08f61253e4a84a24857f1e263b44941943b265a35d494f8f611a6e34e47e7929f1ec24a846078ddb1d723bc47ce80d71dd637849eb90189f9f3f3c66a947d1dd639246eb9283272e30446d19365173a2e6c69b8d391a763b0c0bb8915239a466476e943d22da4c2c77451998b3241d4a058e67233151261aa9346a8a7294c0de9452a2cf4c5c1a954878bee2ed463d880f168e465ca439150a7873f9c86e8f61289a3f9c86e93c3268e459c7a785f71ec24a7ca24875725415126a248eeaa8a73cec7bd53c39fce459c7a785f721ba3d845da8da317ce45445a3944d253e3d849b28b9d17364f6488151679fce43747b0916725063f9c86e929f27864d1ca298c131ec24a846fb8f131da250ec9968d75033634dc69c8d9d1fce437494f93c3268e514c7b092a128861d5c7754d9d9f9e38ac3ab8eeb2892511c0098d9d1b3624f40d78a4715563d547498fb51d6e38fc7d651679f3a3ae477853c39fce43747b093c31d723bc29e1cda31fce43747898ed1250650ec9968d75253e3d849509365176a363c69b8d391a763e7430f8eb91dce4f0c9ec8eeb0f42203c5a3806f22ce4654a259151239a366c44493c51bf62aac7748a4d1c3a3f94609861f1cb234ec6ed93132816430483a8e4b1d1e48847228beb1cce02e4473903b21523e1c8c088f91086425a7f2cfcf19a606fca2a82b9001a0be44ec92071a924f1c7f252838ec6119c7ee92831e1e3c5499290dd1fce4f746598d6f196232bc34a93f7265a35d48e58fe11e7e3dd49468efb18a23a0c6298c4d17923fa45da8bd7255a40847e486951eea3bec5eb8f4b0afe1a6c58a8c9b0a621a547ba8fd71de24efc78f8cd502be4fbc8198fb91cfe1fa45c680171822375c8ba8e931d463d0c96c943d29024cd47694f4b84924a427e4cebd2666092494853bf97ae39246024f3f98a6314462690dd1fce3fa486f92991e7e4efc8f08fc91e9643747f38fe921be478494c93bf24da14c434a8f751df62f245eb8f0f27461a547ba8efb17922f5c949928d0d2a3dd4298869b0afe4fbc78f8fd7253243747f38fe90abe057c7bd946b1f714a4e1249290a7473af49d185f7251a3f5c6298bb51b4643549e091d51e3e2cc49f78ff50ede3e029d1c24925214fbe6928e33193637fc66a9417206551ae6928c2518524374787946b27de1c4c81051cba5061d8c2338f0f1e2a)))) (q (q (ReplayFast.packedGroup 6 0x521c70a8e6f276138567958d210ede337469d8d351a7a3be49418c2d1dfe4e046f38c9b1ed6477ca438ef31d16385466e8de71df24a0c7b591df290e3a2c1a98edd29064ec47f183430d2a3dd478f894d050e3b5270ad0351a1a4ec447483431fc61a547ba8f1f1fae37fc1438ed50fe63a8ca1a91391c92337c9e48fb8a8e73cac64d8ef925063dac8ef8d3d185a3bfc6768ce9196632b473b8e3b28e6130c66e876f1a423854690876f19ba130c6598cad13b215140a08ed72312472481291c505b624d471790be9c2b426c7068e151c2237e49748c7d126a49d409d90bea8e73cac71d92691df24a0c7b591df1eae34f4616938b19da33ac6748f3b28e638347168e231c5e426c8b184350a7212f47929094a8e751cc7498ced1c7633a484d8dad1e063954a438bb521f551ce7958d3d1df24a0c616938b1e7638ec7b591df1eae34ec69a85ff0aca51cc66c8cd526b2415c72486dd1f0151ce79585ff102a34f477c9283185a4e2c79d8c371c763dac8ef8f571dfe521c0c286a519d633a4a398e6f1a0a297c7c58e7928d2159469d8d351e2d51a6a348f750d2a3f8c3f2931b247a47746de83791ee23e247248f7aa8e73cac2b285ff0fe634f477c9283185a4e2c79d8e3b24d23dac8ef8f571a7634d476590a1210214e446c8f1722c54b867458e6f0a9a05247f186951eea3b8e78f946d99aa3b2aa33cf2b200a34f46168eff1a7634d46598cad28ce521c6598cad012a046c6be8f391df63dd434a934b1fc5519e95b8efb1eea1a547f1814928563c829accf8b1a0a4202a34d487030a3a2c6598cad1df63c7c95b8ddb1f114c6e8029487130e32cc65685bd26363c049edd34b256d3c5e16486dd20ad458e61b948722c61a547f187e502923c5c6e2923c9e2f30dca4381851d16052491e8dbd1f123c7c78b9005290e09bc7458cb3195a3c7c78093db1b193c5e7ba8f1b1e2e1a528b1d487030a3a2c7788f751da63c7c6e78c1b0a9a484a7c4cc1b24254f6e95b8b81082e429a934cfab1e56401477c92831ed6477c7ab8d3d185a3bfc9c59487030a34ec69a8ced19d232dc65a8cb3195a44d46ba8df10fe6197c2ff932d13b241c47818efb1caa3dd434a8fe329064e0471d909b1c1a37e46a691c51e76333c7808cd514be47cc68890a0a38b130c66e876f1a4247148505483a90e379c47493b0a4ef1f940c28c0f0e86484c6de8dbb247a301c87d511b83ce4ec2a31c09525b545ae0cf9340a793521c58a8d3b1a6a3044a16535799de33a464d88fc9f033cac69e8c2d1dfe521c0c28ef3196632b47bd926d1f724bac7f18efb199e4ada936d487162a34ec69a8dd527713dee8029487162a3a2c69d8d35196632b478f8f0125d64adc6eb93b89eaf15fc6768ce9196e32d47ab869b05fe3dea7abcdf113b20bfc78150719d1a32cc6569382a90f3cac69e8d3b1a6a3e3c6168efea56b30dc6f392b4a8a73cac69e8c2d271634ec69a8e6f0d96218c9c08f3b1bce30dc91e4f7ba5063dac77c936b0682477a821c9cb20854dae6768ce926d63c0a96bcd1f21a14f9e3f89080a23b46b47ac8ef51e054d967468feb1de247aa986d0111e521a927f4d1dd19ee358a94fd29f1ec24a82795c4531e5633d47f4930d2506477c7b54f2b9fd24c349418f2b1ed53d4e6598fab195a4ae27f3cfab16cd3fa67f48fe721ba3d4c945d28b26c94fe68b687a09fbb0d042cc93cd03924e7296acc2d25a947867008d2323813fae75c8f151f71314e8488a2521154a5646a9084a7bf38847744f65976e369c98852bf86220a2c95f539998824e62999cc4118b6492a5e2c5c1202e3edc6978bc4a7bb3edc6f48e7f202e13749b14d8f9bda4d8a9a7c63d152e39e49a78c7ca1bf0e9c83253f18afe326c6619032a71f38ec974534fa51241dc9a78e7ea773307c80e93b9242d4ef66eb8b15182240648f38ebf155a4e8480e937ea5db37349764d6f965a44e285bcf49216d4f0e4628f8ea87f376480e921700563e12858c70d21613e561218ef4974f30745da8da7091e2e9a96ecb15103a30746f08bb525ba3e54a17cc1d0a3250ba5d3d11921f550e66f08da3176a36bc5cd8c1d287250fc5d352838ec6119c78792831a764f0c6b7928d1e2a1a547ba8fd7277a4e3c9418d3b278635bc3b184671e1e3c5434a8f751df62f249f893eb21be3f849468d8f1e3e092494b853127ba3d847f48d371a724ccc7b28ebca667368c5da933317ce4f7c36492949b1f4a0c6c78d3b278635bc3b184671e1e3c5434a8f751df64ef45e493f121be3f849c78c5317a22f3c72482491fd64a5a9c7d3c325061d8c2338f0f1a7635bc5e48f150d2a4fc486f8fe127ba4e3c7dc50dfa50634ec9e18d6f0ec6119c7878f150d2a3dd49468fd718264ef43b184671e1e4a0c69d93c31ade3c5434a8f751df62f249f893eb27ba3d8486e8bb5251a3bc469c8fe921be47846128bcf184e34dc7ee8e4927f239246098bb5185630945e7911d1f724f9c96b9297253227dc7bd8a5327762d1c8019149174630fc2cf53f99e3e4fe47dc93e7252e27dc5178e2b28a6335c9cb8ebd055631eca43881d234210a494c80b11da63dec83881bf1ead514e7428c53184a309ca299051103a468494c926d01623dec7c088c920a54fe69de8cc51c921d8c2338f0f250634ec9e18d6f1e2a1a547ba8efb1792) (q (ReplayFast.packedGroup 6 0x3cd40b48d4d277a3c8276dd3811ef6520c79a8e4924ed520e72a9469031e520c7f152779f56521c54b8d3b1a6a32cc65685632732361473f8ebf1d064b348f354778ede401477c8f750d2a3c54a348e672506521c17686a5196632b4a3b91dd24ee3b6c9e48f350cd605a47f1934b1e424ada93bd00525063be4352947723ba33747ba86951e2a51a47338f6b290e0bb46598cad1936348476d947327923cd433581691fc64d2c93b92b71e0237fc7168ecb1eaa3a8c09d9435217e337c87753c9880236ac2b18def1f053b6e7958d3d185a3bfca4382ed1a7634d49c08bd91e6a3cac69d8d351a7a3be49418c2d1dfe4e046908f6b290e379c20093b123be385473782ff0d360d049ab8edb206d51ce77c9472a8ef3dd434a94771eea1a5478a94692792201479a92ad290d4f267958d3d185a4f2477f5477a8ee3c54a349487100a4ab479a54779e5634ec69a8d3d185a3bfc9c08f750d2a3c5478794691cce521c1f982ed0d6a076c9758dd928ee169422c8f1b1e6a36ac6f480131f06137473f8e83038e3c5aa3bd005290e32cc6568fe326963c8495b4f178ea641a2a39c4c323bd4f2672481db27924baa914c6951eea3beca438b151de63a2c6598cad1cf231f47dc941f245151a6a34876f1e5651a4a398d3d1df24a0c6168eff1ed6521c7af8d3b1a6a477c61f8f171cde218c261947727013c5e79592831df21a9478b91dd1ed6477ca348cdd28e634f46168eff1a7634d46768ceb196632b47618d0b1a1a34240748c9b1a4240347c091630d9a24f409d82b901461fc41ae9025212a48ac34d908b09c63a6c8198e49190a3864a4382ed1ebe437469d8d3518fa2f648108f4d1e361ecc9a74e19a19242fc71790991c324712915d005290e061465b8cb5196632b489a8d7506ce4cb4845907107261e1477d8f011e4242fc9158f8d111e0b6c8548d8ca01b51a46908c2f28e632dc65a900d28e630bca348d211c22197c7af9287193633745c685ff0c8206bc6908cb3195a40941d090bf1c5e471470c883321323214819500da3624034069838b25c13b0ea348ec325063be47b591df28d233748b18d2120693b0e6908c2f28d23374a3990350cbe44bc7508e3526ad51de6f3923d22362e2493652879f663852708d12f1d424b8671a9356a2c732dc65a91629e2f3be49418f6b23be51a466e8cb7196a3c5c43192e11a4251a2970d2e11e5633ac6748ef925063dac8ef8f1728d2218c7c0867d218e39e40518cdd03b6392469d8d351a7a30b477f8e112702379c61f9473290e0fcc7af90dd19da342c6868d09212a4a1c1a18ddd247a421c8528b890e723c6c81052879e56401464d946919ba34f46168eff1d1634fc65b8cb5250e4bac9e48f2128ee3e42943d46919ba3a2c69f8d3d196e32d477d94771e3d4b8681a916386a627d48c78f4322c551de83887851daa2e7476394771ae93c5e77c928328d233747b591df1c2251cc7af8cb7196a3c5c7958c3f1a7a30b477f94871a7634d46758ce91e2a3f8c79a8a89255e39bc47492e127013c5e34a8f751df641c45ce8ec71aea3ecc70a4e1199d633a426192e1926a431c33e82651dae3c448668d091f853d5ea438f5f196632b495b92ad269649b679a8ebca0af38ac8fa4bd99b56004c5ec4f7ba90e34ec69a8a5b25124dfa5eccde9136a2f62a34cf2b1a7a3be49418c2d27163ceca398eff0d4a3d7ca348f7b1cbe0de43d491dd20ae3cac69a8d3b1a7a3bfc8759487130e3d7c86e81491d9a446c6f78deb1e9a39fc0338e82a0af3af47f18d690d2a3dd482b4f7b9e5651a469e8c2d27163cec61b94731dfe521c58a8e8b1de23d7c69d8d35196632b47bd8f2b1a7a30b49c58f3b186e51cca438f3524da3caca348c9b1eae34f49418c2d27163ceca4389871d1632dc65a854d02923f8c34a8f751df63c7c8388cd51c5a2e747638d7525c20a1c7aa8ea30cfa005c7089033065e3f5c8218d68a4db2e249574f7b9e2a3af434a81491eea3bec7d9923d1b7a39249dc8feb05924f6a82bcd351a7643aca4389871d16410c7eb54699e56401477c92831ed6477c69e8c2d27163cec61b8f5728e6521c65b8cb50d9651a47958ef925063dac8ef857f1eae1b2c7c0867d1a7a30b49c58f3b186e51cc77f94871d163bc46758ce90d360d0484584e31dba341482b8f711c921b747bd926d0a9a3fac79a820d255d415e7958f571df24a0c7b591df0d961a6c2bf83412116138c76e8d051216039c82b81790a3d415e74d8d3d185a4e2c79d8f810cfa38441ae87f1193651cc3528d3b1a6a477482b8ef925063dac8ef8c37290e261c74585391e2e0bb47878f351e3637bc1068dab14ae158c7c14f179e2a1a547ba8f1f18361534360905ca0af3f0c82b8cd920660cbc643917f1ce2345c3ed5469a26a35d43f9932d20e23bec7ba86951e2a3cd46f78b89247a15347808cd51c5a1e148fa4d059c5a3ed2708cf2b1a7a3be46168eff0d4a34ec69a8ceb19d239e48758e109f0332dc65a8f311be2458e34d8f6d8682422a7abcf2b1a7634d469e8c2d1dfe4e049c58f3b290e100495a52698d8e11848254e11a18e4772a39cf2b1a7a30b477f938b290e34ec69a947327023844a39926919363d5c6778ced19d21dbc6908e151caa3c0c7b688fc9c233cec20092b49c2b3cac69d8d351a7a30b477f93811bce) (ReplayFast.packedGroup 6 0x36aca08940a9ef73cac69d8d351a7a4a0c6168eff1f9a4e04a438e8b196632b47bd8c350e8651da7bdcf1f1eea1a5478a92ad1e6a19ac0b493dba7b63f8a7e6d0051cce51a4941948705da3be43528cb3195a3f347ba86951e2a3dec6dd8ddd1bbe3c0495b90711fc22eb475391dd17b23cd44ff93111fc53dee8028e671f9a3dd434a8f7b1e56399c69e8c2d1c223bfa7bdcf011bce3caca3490711fc22eb477c8f151e1e399c69e9283185a3bfca4383f305da1a9469d8d35196632b485191dd17b24a247bd8f351cfe42948348e83186a1d4c7e28f1b03564ada897cd3b1a6a296c5ab937ea1c73774a4381850686484a753cbad1e2a521c48282531fc63a9c79a4e1598262eb4a43881d20a13d5e41b93aaa1473c54a4390a3290e32cc656934b255a4adc1298f34a1473f8c22c8e35a66e3cd27e6cf2b1a7a30b477f8e8b1c223c7aa34cf2b1a7a30b477f8e8b1a7634d4a348e671f9a38d49c090a31e5634f477c9283185a38d49c58f571e76337465b8fcd1df641c45ce8cb51d8e35d4a348d3f196632b49ab8e1521c63d5476e813b06a634849a2947d225e06d485f50e39e56385477c92831a7a30b49c58f571e764d5c65b8fcd1df641c45ce8cb51d8e35d41438cdd1a7e3b2c76a8e09190e326c87150a39e3e38466ee948707e634ec69a8de7068642948358c611d0639fc62e8401247944be279828719ba34ec69a86dd20ae3d5476e835d06a6409416490c89c2b3cac69e8ef9250630b49c58f571e7638549abcf6b056a477a70acf2b1a7a30b49c58f571e7634847958d3d1df24a0c6168fcd1df632dc8388b9d196a3b1c6ba828727163d5c79d8cdd1ed6477c4a68ed50fe63a847958e351a7a30b49c58f571e7632dc7e68efb20e22e7465a8ec71aea1dbc70a8e5526ad518e733948704de3be43528cb3195a159c3ad91dd256e368c6ed90751f82518a71acf2b1a7a4a0c616938b1eae3cec7e68efb28d2521c71a912f17fe10049d894771b8a4c4271acf2b1df24a0c7b591df185e34f4616938b1eae3cec65b8fcd1df641c45ce8cb51d8e35d4a348eff1d1638d4708874321463c7a708cc3525063f3477d947728d1428e69084c31cee3374143894d21463b543f98f551dba384409d8353100a05a476d5477976a521c7af8cb3195a51dc733948705da3be43528cb3195a2ed49bb92b706c205a48ee93c91e6951de9bb8ebd0eb64ada9bbcda321f538d67958d3d185a4e2c7ab876f1e7544be7958ef91ed6477c66e8cb71df641c45ce8cb51d8e35d469e8c2d1dfe521c7af8e8b225e2ed461f84011ac944be78f82871c5a25348fc87f31eaa3b74751912f1d4204ec1a98017214638d47958ef91ed6477c2618e771a7a30b477f880502d23b6a71acfb31c6a37bc9d84e35985e399ca4380fb1ebe3ecc79a8e351d7a4ddc72f9064a6ef33bc6748ead02f64dda851c28719ba253471691f91dba0d4c7aa813b098639dc2b3875b1db733746598cad0ede34848128c7d217d3d5e79592831df21a947ab91dd1db651a469e8c2d1dfe521c4c38c3b21463054a3b8eed10aa30eca438f5f1a7634d420092b5255e4e042b3880524d9428e7e68fd71d1551de7958c3b1a7a30b477f94871a7634d42308e83080239fc6f5923c9eaf3cac7e68edb1a7a30b477f8e8b1a7634d487586c11fae3054a438987186e417276dcfcd1df24a0c3528edb1e5634ec69a8d3d185a3bfc4f093811f9a3beca348567100a0d847ab4edba3ba3cac69e8c2d1dfe521c4c38e8b1a7634d47eb8c3b0d8230549bc8e83186639fc3ac92a89f9b3cac77c8f750d2a3c547e68edb1e6a34f49418c2d271651dc79d94691cce3bfca4382ed0d4a34ec69a8e571fc62e2495a93810ace4f248ee4e579bde30dc4be9467829248f27e6cf2b1a7a3be49418c2d271651dc79d8f750d2a3c5477f9487130e1a9469d8d351cbe1ea41bc857f1ad247747f190eb02923b34033911b1d0637ac73f4edb9e5634f477c9283185a4e2ca3b8f3b1eea1a54a348eff0d4a34ec69a8edb1e5634f4616938b28ee3ceca348e671dfe521c1f989871a7634d48758fcd1e5634f4616938b28ee3cec69a8d3b1dfe43aca338f750d2a3c5478794691cce33b4674866b02d228fc71d8fe31e3616f472b8f59214638347958cb5196e46c47518d351a7634f46168eff21d634fc6178c3723664c6c66a8a5f1d95395ea43898701f633bc67582a703ce0524766904f1ce2395c13d8e5d1ad13f369c086c1251239fc4f08fcd1d053b6e8ee880508b24e047f1948703ce4ad2a33cf2b1a7a3be49418c2d271651dc79d8f750d2a3c5478794691cce3bfca438a970d4a34ec69a8e55031e3f8c61b92b502924e0491e880502d228fc6f591dd1e3639fc87585bd1d060454a339076a8ef3cac7ba869528d234f477c9283185a3bfc3528d3b1a6a32dc65a94772362034c3b78d2126ae3b6c8ee92bf100a520c9c052bfa5063be43528edb23ba1dbc65a8cb728ee46c40698d2126ae44d432f8f750d2a3c54a3494871e6a395466e8c3f255e39bc0da90249db73cac65a8cb728ee46c4069876f1a424d5c6ba932d226a197c66e8f750d2a3c54a348e671a7a30b477f8d3b1a6a3b6c7958fab200a34848388f750d2a3c547338d3d250630b477f8f6b290e34ec69a8cb3195a39dca3990251cf231f497592bf24ee))) (q (q (ReplayFast.packedGroup 6 0x1a5478a9473196e3c048388b9d196a3b1ca348fe1175a35d47e690bf1f623d7ca438853054e3a4c7a18edb2836320a7afcf5f1df233bc67581471cba03a48ef4f5f826e35a2a29cfe30bee3ec4a29894923b94abe80290e31e0241c4a348fe11cbe3ec48028f2b1a7634d469e8c2d1dfe3dec9c090e31e0241c4a348fe1175a3a2c78f8f750d2a3c547e69487183a4bac0c08e2918fa3f8c98892af1b8a446a7d8cbad290e207472490509d3330e474c4ce59bbe28c4672507ba90e2c5469d8d3519d633a47b8907aa8a72eb4a438b15103a32cc6568fc521f64adc6dd8da71afa3ce4a178a6d25d53dee8718e8b1e3e3dd434a94871bce3dec8028f2b28d2438c78090711fc234f477c9283185a3bfc9c586a528a6060450a8f3b23ba2784610912f1f61514e79590051df24a0c7b591df21c63c048388e8b1e3e3dd434a8f1528d23f847e68d3d185a3bfc6768ce928a6034c7a18f59271e39541068f5ea8a740147958ef925063dac8ef90e31e0241c473b94691fc22eb47458f1f1eea1a5478a8fcd1a7a30b477f938b290e0bb458a86a51a7634d46598cad08024ad4a298fc51e764adc7b68ff705fe3cd45ec91dd14da41ea7fbd0051a422eb4a43881d1d163fdc665903501d23e446b48e491dbd3dee7f188e922354e3e65b9071173a32d47638d7506822eb4a438cb3195a514c7e2908b03364ada83dd2eb1c92518e60e942ca1c73cac69e8c2d1dfe34ec69a90e31f9a1004a3150e3a702521c8718c012453379c1a1840124793d7e7818f349b2338bc6768ce91bf23644a3a5463a90e0614a318f2b1ebe39dc69e8ef9250630b477f938b0d4a153479d83a1126a47749148f15176a51a4a438cb3195a43ec85f8edb0a8a462483d5463a8c636f49c7818521f637146dd923d1802484a9c7cbff2425508e6079422a8c74ec4a435477976a4c446e2911a9ebf3caca348d3d1df24a0c616938b1ed63d7ca3b8fe1175a518c9c78e2f1ef639bc2a68f3b255e3af47d991de9ef73cac9c78e2f28ee518ca348fe1175a306469e8ef9250630b49c58f6b290e20743528ef31ebe33b46748f7b1b76375487d8e55041a4f447179283290e207477c86a51d163bc46cb8d3f1a7a33b46748ea69b2f3cd47f58e4914da414452991dca7a33f8c75e8fb91e6a38ec7818141239242047248a6d28e641449e891dca55f39bca4390bf210217fc7498edb186a43ea76dcced19d236b46d5909b1e6942fea438e3b1e6a36ac10690faa71f51dc9c794691fc22eb4a438ddb1f8a30d47bd538fa8c651a47f08bad290e34fc69e8ced19d232cc65692b71df63dd434a8f151fc64e3c5d69487217e36ec61a90faa17f3eac7378cad19664adc77d8bad290e2c5440e8ced19d230d487d8dad1b4e36ac6bd8f3523ce38eca3a942f02824bac8e48e2921014e3e7bd8dc91b7643ec72a820d1e6a3a9e71d8f030282472484093590f723402a31d4691fc22eb4a4387431ef636ec3f290faa8ef3eac9419487196632b48388efb1eea1a5478a94771f563cac8388efb173a34f4616938b290e06146598cad28c63cac7ba86951e2a34f49418c2d27163daca438da31d4e2ffc6058c1b182e43ec79d92eb002651cc69081811c524e3c79a54639a9a518c85f8f3b0a9a3b6c9578e2f25063dac77c8d970336477c36592ab06825012957cd8d1b9e484aa3bcfe328ee3cd49578e3b1df23dac6768ce91c5e37e484d814123924d648ef52afa6963532a02d4050fe13b6e7958ef91a7a4a0c6168eff290e261c3528d3b1a6a397c61b905d21d628548ee50bfa5063dac77c94731f66477a708ce391a3a4ba27d9c1811a4232dc65a8f6d219e34246858fc30fe23cc46f8819b21153db665b8cb506a627d48c78f4303363db2a31cf2b28d234f49418c2d27163dac7a98d3f196e32d46058c1b18323cec7f994731aea34840c0819b204a30bc32f89f5227a3d0c7b64ea79bb6521c0c29213186a2ed49bb4fb1a90e261c3d78fb09b2f32dc65a91350bfe439469f8d3d2556340471c8d96a55723643658fc29f9b3cac69e8c2d1dfe34ec69a8fcd27024aac7538fab1b7632cc6568ddb28c63bec7ba86951e2a3ecc6a6816928ee3cd27d9cf1528d2521c7f08bad21f6083479a866b0fca3f8aa31d4692506521c7af8cb3195a41c4a3192b71fc205a45d68fb321f53a9e79590051a7634d469e8c2d1dfe3f349c08e8b1e3e3c047ba86951e2a521c6598cad1c6a4adc7539337290d3a9e79a866b26963f8a71acf15290e05a49568f34a8ef4ab4a4352ab9e5634ec69a8d3d185a3bfc7e69381255651dc7d594691ef641c477d8f750d2a3c54a438cb3195a4ab479a866b02d23f8c9a58d4ca8ef3cac80292ab1a7634d469e8ef9250630b477f8fcd2702399ca34948701f61a947458f1f1e023dd483886951fc23c5485191dd14a651dc7f1866b1c693deea4381851fc2306490954778bee4192955d00525563cac69d8d351a7a3be49418c2d1dfe3f349c086a528ee47742b387431fc61a547ba8efb1ef54aae7808f7aa8ef3cac8028fab1a7634d469e8c2d1dfe3f349c09469290e09bc6598cad28ee3dec79590051a7634d469e8c2d1dfe3f349c094871df63c047ba86951e2a30d43a18fe30cd63cd45d692aaa8ef3f848388efb1e023dd434a8f151e1e1d0c7f1866b0eb61e5479a8d4d1e36) (ReplayFast.packedGroup 6 0x158c8375389837a417275fd1e71d7d2e965d48ba522254ca679788c5107e4ca2914cc3f2451404671b8d1f25d132b66568c2d20224bc46b18cf527124c327d5ccad26194ae67d592b8981b32b48088c2d0d4a4bc46068d151e52359c0f392f51bd648f40a48d211ac135b66568bcf062235b26a6cfab1a994bfe65687631ada4bfc8ee4f3b9e763caa94cd2991e553f9e7f39144997332b465c50e9995a43a28f3cfab23cd40168028f009a8332b46a050f7995a43da87cccad21f144fe656913ea1db32b48764fd99fce3f6289bccad226d32ce6569010a3d33f9c8f44f91a00a3e42790d0051e413bfe77f8f2a9a7b32b42d95311976a4c429becdd5182e484aa3fcf2b1ace51fc7c752a79e563bfc63e8f3b1ad6357a811cddd2045401e80381a701424a9a656ccad1c924df263bcb8918ed32b66568d3d0d2a3dd477d8cb3290e51a48388fe11de63be47dc941d183a2eb440e9051286e36ec5be90faa86f51a469e86951eea3bec8388fe11de63be47dc8c1d196632b4a0e8bad290e2c5440e942f286d3a2e60e8bad103a3f145be90509df334f434a8f751df641c4a348fe11df24a0c3528e8b1a7629b48ee941314a638547eb4d3b9a7a1a547ba8efb20e251a47f08bad290e32cc65692b708023f1269ecf2b176a34f46168eff290e34ec69a90bf27022f347958fab1a7634d469e8ef9250630b477f90bf27023c54a43946927164ab479a8fe11e1e09bc3528cb3195a438c22c89ff0d5a47746a68f1b2822368ca0650e39f56438c65b8f53196a51a49c58b9d1fe635d478a9487255a3cd45da8fe119da33a46598cad080243ec6d18d4d1c5649548718d3f1a7a3d547da8c2f238549564ec82ff1e052f367f185f72622371499550bf9f563c54a43946927164ab479a8bb5196e3d4c65a8b9d1fe635d47f090e3196632b485f8bcd1f5638b45da8dff290e33b46748cb5196632b49a593111a9a36b46da8a2f02d2495484d4bcd9fc62f344df866b0b3238b46768ce91bf23644a3a8c8b28e627625e6cd4d1b46100487d54739eaa47da92ac9d90a8a3d54782909919161e0475892551992464a9f3cf5527cd4e2e7248ef925061a949c591dd28e6521c40e8bb114a64142851cd21219551ce802947318263c829c5cf2b28e63bec8718d3d1df24a0c616938b21462f346058c21183a3cec97593571a422474712902528c627d25e6cf2b1c9234f4616938b290e20745e68f3b175a06f48285271975a0ecc8284bcd9e56428c72494731df6438c69e8c2d1dfe521c58a8d3b1a6a2f348718cd721463924712946313ea49c49a28fe2979b4baca168e2d28c609945e68ceb19d22c342b390c6979b49c47f1545f9a42517a938c2ab290e20745d89050a8c73be494190e326ae335c65b8cb51d463b2c8d850a39e563924a398efb1a7a30b477f9487162a34ec69a90a3167224d4a3192eaa1474014a398f211e5634f4616938b1e76308473c8e4928e63bec77f9487130e2c5469d8d35214627849c0879125d64ee490a81331d0639fc61c8bb1037a49c44eb905ea1473cac69e8c2d27163cec6108e79037a521c4c38c3b20b951ce7249472a82732cc6569412a8e73cac6568ef9196651cc73392830d4a428c8ee8a53179a4adc5d68f151e1e34f46168eff290e2a5c40e8d3b1a6a38d4956905120824e0479a8ea5225e06ac6be90771e36144479c4bcda90e32cc6568d79179a4b6aa39cf2b1df24a0c8718d3d185a4e2ca398f3b26ae335c65b9071173a32d47638d75290e32cc65693371e2a521c6768ce90fe63a4c7cd84911e064ab479a4f9b9e564a0c77c86a51f363cac76e83531eaa19f469e8ef9250630b49c594731e763484871935719ae3bfca43881d1d1632cc656891d204a24d483d92731fad3e6e8ee8a531dba0d4c27187f31a7a30b49c594731e763484871935719ae32dc8388b9d196a3b1c6ba8f15290e207469f8cb3195a3e6c81a8fe31eca41049568d7d1e6a3ce49f4855101d235a299bcecb266e38ac2cc93daa66f3cac77c928321c634f4616938b28e63cec9ab8cd7196e41c45ce8cb51d8e2eb46ba8f15290e32cc65690571daa4adc647934b1f8a4cdc7f18e551e6a06049b554739c9206f46108bad290e207482850e3a00a3caca348d3d250630b49c58e8b21c63c7c7808f7520e21a547f094731e7630849a18f7b1e564014a3490e31e0241c47f08d3d185a4e2ca398f3b290e20746598cad1d923ce47b28d7c9ef73f8c72f8bad290e207477c86a5196632b48288be11e7235f441b8a1523b94d0e8028f2b1a7a30b49c594731e76438c780907128d23f845d68e8b1e3e3dd434a9487103a32cc6569343200a3cac69d8d351a7a4a0c6168eff1ef64e0474590e31e3e3dd434a8f151e0241c4a348fe11f9a4e3a9a1cfe30bee3b2487d8f391b4e35f29c7cf2b196e41c45ce8cb51d8e2eb485f8d751a7a3be46168eff1ed633b467491df0d964e3c72a820d19063cd49a18366a71f2eb4a4390fb271e3a5476d5473a00a3cac69d8d351a7a4a0c6168eff1ef64e0474590e31e3e3dd434a8f151e0241c4a348fe1175a3f347b59473255e514c6058c1d25d634847148c7d217e4ba2a29d00521c63c048388ef91d163c7c7ba869528d23f8494186a528a6401479592af25063dac69d8d351a7a30b477f8f7b27023a2c8718f1f1eea)) (q (ReplayFast.packedGroup 6 0x2474867507b9fda24540c28c2d2532284c7c2904118223a948d193629d4b36f462d920e980706146168bdb253241045098f851bc21e941d68429249e37ac8d18c0302fd4cde8208c11030a359c616929914263e1477f8fed122a17048d1817f1bc22f147db92ed1bb23794a1f924f241e2f8c6758bdb17ba300e8ac8c03225133ae0c292991736284c5ce916ca0834a0c5df81851ace30b494c8a131f0a3bfc6c88c8b1f56119c8f18b9b1fda17048d18de12472310482090dd19d64a0c82090dd030a359c616929914263e146458fab08ce3c3c8f1817f229a458499b8ea528c247742b388051d7a40845448dab18953a969c29283030a359c616929914263e1482090dd266e3a947338bbf19163eac2338f0f1e2a1a547ba8efb23c63fb446891a31b1e4084402866b147e477475e9015095a1d6483790550a220a2c9484ceb978a3edc9ee8dd91bca4084675936323ba39a445f809920f644bc2d49240a25f4a0c0c28d672532322c7d5846721ba40848f191dd20f644bc78791d7142e016475e90b5142a0bfc7328739223a421c4fa8e6f030a359c6168eff1fda36c44f091171e76302c6908ce1204941ee89781851ace4a646458fab08ce3c3c6168eff23ae285c7f690a51e5239bc47489e11b623af479d911703020bfc6908ce1181640944fa8f9b9e8644742a59088a25f06146b3929919163eac2338f0f23ae285c7338459214a23a475e4ea5a50606146458d6723c64a647d58467185a3bfc8d1836102d24774810935d1b1d4cde9c281851ace4a646458fab08ce3c3c78a86951eea4cdc7468fd723d54cde9c281851ace4a646458fab08ce3c3c78a86951eea2ed40c28c2d2532284c7c28c411fda2e6c91c817f1bc24cdc6058daf1fdd4cde5df9337270a3a940c28d6721362efc91d912f1e76089c6168eff1ed22314690929914263e146208fed173648e469b8c8b1bc236bc88b8c1d1fc21dbc9988e1128c644f43f95337a2823f5c8f54ec79b7a44a2897c185185a4a645098f8518823fb45cd923902fe378460f8db11fdd3a9684d8fa0a47738bc7168bbba2823c7c8f55041a70a3d84a264bbf830a30b494c8a131f0a2efc6f58185185a4a645098f851fda41046d086e3176e443a820c1851fda24546eb929914262e6c0bf8de1208248345fd8bbb22da368c0bf8bbb23ae1b248ac93c524752efe0c28b9b2532475c4d48aad173a440a5ddcbbb177e4562820cde102fe375c71a818517364a648eb8a13177e48ec117916c9c6b36bc6d1915899d731040c28d67185a3bfc8d1935d0eb244a2a31c4c3217d4d5e1498e371c5e0d849ac54739916359c6788f289917359c6168eff1a6634e47c7509b985a426c5cd8c1717e606147f692991426378491c8bb5222e31047c28dd5182e3fb448a8e49203934fe6d39158a13706146b3929921363bfc6c885c11cfe2e745cd91d71fda34fc62f8c8b1fda2454724947a9917440c6d38bb31c92443a69fcdeb187a2e745cd8dd5182e3fb448a81852532475c9079127138a1b8c8814eff9a7e3bfa6c8cd2f1a623da477f509b9baa305c7f689151c92407269fccfb19ee3ca292acfcb1fc133a61aa92ba99db218c2cc894d19ae4d1465aceb51da93d4e04a8d92996f31349448d671f5530ae6128c2b0b3d50366569411989a31449bf51df9cce26d464182ff1e69398668f81a7192f336c8124ea18fe200341b78e2919b6481c8418cc511b24812898d1311d42396c47e515d93b20be48ae522fa70a383464f8ecb22694b566138c2520dd50dea1b8cf519ee4b546168d5f25023eaa6d4c87b1b523e0a623cf911e3e41c49754be985fe2fa2951c3af01d2433a9ffcfc3210214e470693fe9d7f2f245e78ebea8933e3476953cb9b7a4f2a93dcbcf24f53ffe7298e731ffd312e6258c4d28913f764a68cd31fb94f5e6078ddb27ad33ce7008cf29e933d2462692a29ff7390c7398ffaa00330547399000a77730745d893baa567307431592b2a657379c0f3932a9eaf2ebc7ab533598224cd281ccbb71b4240e2998ce2b19aa4cc292fcc4724bd36ce6d9922ea4872fd49215263977e498a924cc47249149666239258a477311c91d524f977e493a922cca32489396e68c8c971cb531166148c451cc13586a1b8d6123bd3ca6a1b8f2923bd438e6b086a4a3c73ca43524d9ba3c6366a808c83f202138462e68e10a6f7336c9bd52c19a4a4b029eaccd527a93a065d88e80a61708bc9854c558fca3152671cbb519c54de660a93789f97304c7e54f579b523d5a9c5c4bf1f1149c661092709d171a7c74553ab9b524eaa81fcbb1207d3b7e5d88edea68b335c9a252b198824ac29a8c48f26a14aa661c92a8a5db30449764d8f89ba363aa3bc74328ed401e80387cca79b334c9e64fc5975a3f128becbb722f94e7e41f939ea593305c9644bcd9a424e143ad8d371a7242fc6a88c2f1f593546462824703e2433c6a88fc2a17f231457d863f219e3b647e15487a1ae521c7ec4d35906e441a9c1d3831d194bc665986a525e2358c7438cf51e513856a0993951eea3c7aa09cbc31eea3c7c7ce4d3b88ce4082a1bcf6b25074e149414ef99be647d2779c62f25e941c66ec81c71d8951a68a191e9290f329c8f34f01994e47a29a6c4dd269949465fa9250a28b0cac8374f2b9bb2483a97acb2920ad3bbe6d88eeea61b) (ReplayFast.packedGroup 6 0x34dca064bc79e76438c7428cb2975332bc6548efd9dfa4e0a627cc4f18b2360e6b38f8f1dfd4b5e9c2891d1a4234cc6988a3b0a2648c476b91c3204a340c96b4db9a42a31bc6f08db9162a0dc46b38b9b23b23cec61d905f135e36bca274db9a50631bc2978c4f189237849db901d1b7a36e46dd8dd71bb2360c5d48bc71b262edc9f391071e7622fc55892852226438c92e91dd24721a547ba92411ac239bc67b8e871d4a357a5d4cbb518a23bbc5d49257173a44026c1cdb918a2359c5cd8f3b18764f9c5ce8bd322064404351926720be26bc8ce4c67973a2e6c628831105164402a30cf3b250a438aa1fcf1f282647ac6588caf1d1a3c728ebd26f27da35f479c909b996232bc78e52db8abe135c96d52399e7648e4942cc4f189234cc67d8e86a4734e1462890e31966119c7878f14a7cf30ec6dd8bb727ce493438c923922114f9e5db8c3b1b7636e48ce91a922161a8c91cc21b20bd445e91c9116a7b737840c2817f1fda359c48a8c2d1dfe2e6c9ed93e7247239249429385250639240c28d67185a3bfc9ed8c591f1e4f9c692929919163eac2338f0f1e2a1a547ba909b23c63fb448a8a1323ae50fc73c9461178a319c8ee8e370a263a9448e92471b06197c99b543fa506475c72481851ace30b477f93db18b23e3c69292991916478c7f689150b8205fc5098de1287e4a0c8eb8e4927b606146458d6723c63fb448a9195177e477481c8dc91b764ba49c281851ace30b477f8c591f1e20fc71b8d251a62322c6058bfb0d424e7c91a865f0bfe30bc86590831a1246ca5fdcc0b17fe06146b38c2d1dfe31647c7883f1c6e3fb446890252022197c73392471cd24b348878ceaa5d348542978ceb176e384281cd385250606146458d6723c62efc8ee8c2d1dfe4f6c62c8f8f107e38dc8eb8e491a4a4a647d584671e1e3c5434a8f7521363fb44688915242e4864605852f18e233ac81c8aef247641b48298e671cbe4ba2a1fcfb71bb250fc90c8bfb17fe302c297863919d6493c69f8aef1b4e443a69fd1dd0a2628ec48e90250cbe491c6e58d3ea50b3cec60f8f4118764a1490a8db90a5e3fbc5db8cea9c232bbc8854bbfa70a06146b38c2d1dfe4f6c62c8f8f107e475c72493e71a4a4a646458fab08ce3c3c78a86951eea426c7f689150a263a9448e939f1bae197c90b9337981640928ebce49030a359c6168eff27b6475c50b8fed122a1704737936b178a3edc6ec921918d6379c8434c3999ae3e82752d23b1c6e34941498513243a17fc840836122823f5c8f553e79c924a0c9c281851ace426c2e08c2d1dfe4f6c7f6891520e23edc94c8c8b1f56119c7878f150d2a3dd49f38ceb203248ec77d8ea51e823cec9b591e3142651848ee8e7918b23e3c71b91ed00de30e494181851ace30b477f93db18b23e3c7528f411e76347c64591e314264a64a3091dd1cf217047f6891520e23edc71b85ff0a26491a61cd08106c2450c6bd9427175f135c7f054279a3e3bec8f691411af62ed48f5830b263e3c7c90e8e5f19ae509a9f3d283270a06142e08d67185a3bfc9ed8fed122a41c47db8ea51e823cec9b58c591f1e347c64591e314264a64a3091dd1cf238dc0998c111a62426c8ca8e49203a360c6e48dbb27ce2ebc8858e69243a48c432f85ff225e420c6848c2f23854f9e9c2818526d6359c94c8c8b1f56119c7878f150d2a3dd477d93e7196232bc4fb90419df647b48a191411fc24cb48f58cdd113235d478f93a9a7523b2a752d3db1fda24540998c111c9248529f3cbd528264e0c95b8fe106c24f9c9984ee39df647b48a191411af63f848f58ee327d94f6e0c28c2d2532284c7c293db1d4a41047f68915030a30b494c8a131f0a4f6c62f8e4926a53a963718ceaa7b7410460881851ace30b494c8a131f0a3bfc7f6891523ae4f6c67589c51d4a30e47249283270a061499b936b1ace30b477f8f69118a3fb448a929914263e148208c1127b633ac4e28ea521362efc6458fab08ce3c3c78a86951eea48ec77d91ed23c605fc8a693d326a64834a308dbb23ba38449c29283030a322c6b391e3142630b494c8fed122a41049a9946123ba4cdc9b58eff1ed22f5c84d8bbf1f56119c7878f150d2a3dd491d8d509c23450c8a08d7b268e47ac9f690dd1de23c7c7698cd71d9604e47aa87f121063f0c71d8e670ace35747084c399e763d0461c9124a0f747ac601ce8d1fc138467c190209aa34e141b088c51a6e348448e946315d6354470a8fad19ae38429edd283266e41046088bbf030a359c616929914263e1477f8f692136322c8f18fed23ae4f6c94181851ace30b464593371dfe3da48f1828b23ba0c84601907b1e823cec794863f09862bec7639283270a06146b38c2d1dfe3da499b8c8b23c60a2c8ee8321091e2f545e1909b177e4a647d584671e1e3c5434a8f7524763bec8f683530cbe27d476e8f111f860d848a192b725ce3f849818f1f19ba3b2a763cd21225d4f6e9ed81851ace30b477f8fed122a468c7a08c391d8e4a129edcf3b26d64f6c8ee935d26de36f46dd9125180e443a9b5cc8b1ace130c79453dba70a2f540c28d672532322c7d584671e1e3c5434a8f751a42447479453e9a2863f82a03d40723d544769c2832124763bec31f8afb225e0d4c32f89f51dba3c447e1836122824adc8f593031e3e399666b8ecaa25f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8455793ad176a368c8a854599c6e30b46c88d3f08ce3c3c78a86951eea3c7c8f791eb1fd645046b391ef1d723d8486e8d3f08ce3c3c78a86951eea50fc2308c3b1916478c794834128b2399c2b3866b23ba40843609379279245345575313a61a36727f2d31b272a3b849f68ac90e1a502481e8e75214138fe82a907715de1c34770509197364a6408d9090a88717dc55a9064a61b38dc98d94292102399c6168d91261a510c6168d91187634fc2338f0f1d7a21542fb9001012e473c83254439dd6334c76587f31eaa00349038cc5253e32fc943530d987634fc2338f0f1e3a3af442a85f72002025c8e79064a85334fc2338f0f28524c3478e85f71d794c363f88c3b185a364469f84671e1e2ed4a148f1d25e63af49f988551b464c32a14c7f11eaa17fc98d8e371a7e119c7878ecb199a334c66a92471dd63fac9b28fe1091639a475e8ef12852338c9ca4d9d987634fc2338f0f1e2a1a547ba8f1f23de47ac75c8bb522823d846d18ebd10aa17dc986d001233643fa941cd3f08ce3c3c7148e2d1fd647ba848c09522d93e8e7168d3f08ce3c3c6b38c8b0fe2001c2ff8f551efe4634a048fcd1f463bc47f58cd3279a481c90285bf1e5150263f88f551916359c6828f2897f3001c7bf87f11eaa322c66993cd28aa481c8fa8e4b1c924bcc728878500523d7c5fc9050a28b30ec69f84671916359c8f18e670ace19ac3ca91dd204240542e486c126f2158c08a91d92289516669f84671e1e3c5434a8f75287e368c7148f1f23d63a345da8c85187642043f88f31234e1a8c7768e5f037a422c34d8fe0990b322c6b38c8498a330b46c88c3b1ffe465469f84671e1e314498d91ef23323faa628d19518a210047178e37185a364461d8fff1a7e119c78794591a4a38bc71b875b21021fc47988f550bfe491c6b38c8b1e520e5c69f84671e1e3c5434a8f7528122ca48fb8d1321215026a1f819b28115166a2c8c3b1ace30b46c88d3f08ce3c3c64591e31d723d8486e8ebd10aa400455791d906564a0c733836100be05a48ee90152042172408a930ca8b33bc48f791eb1d1a2e749708eeb1d7a21548008719012e1a8c8e78bdb1fc24cc47aa87f128b242028cccd3f08ce3c3c78a86951eea3c7c97054599cce51625edd1a1176a2e6c94c8c4324e245b45ed91a6a5c3391c3308fc6a8b334fc2338f0f20ca3af2941c4011c5e38dc69f8467210217fc9438713204237bc9254fff82663ffa7f4cfe925054e169c29458a53f4e1494f5365a70a4d927f5d3851fd538169c28e04a8f34e14a3c543ba70a50eaa3ed38528f951569c29454a68f4e149a35303a70a4c0a979d38525e5463e9c2918ea3634e148d851dda3ba4a0a78ad3851e2943ce9c290f29f5b4e147d6513da70a44f28e1d385238534069c28d00a1cb4e148724df1a70a37c27f1d3851fc544d69c291349ec34e147b04eeba70a3baaa38cd3f08ce1d6c0b48d5c98a330b46c88461187639e482580970d462ed420092651b8a469a8cad195012e3fb49095195a50639346b38c2d1b22118461d8c8b23c63bfc2e08eed20961b040de8b7d135e3d048ee919514da31428cad195270a34fc2338f0f1e2a1a547ba8efb23da3f848a18da328e2520a628cd3f08ce3c3c36e8c50a80b3bc484d9404977f2efc9f952879a4a491a8e2ceb91de23b829dacd67185a4ed477f534fa48a44ea7a6c7431d8538664198fe0990b1b2c794522b9916359c4318f289f4f359c6168eff1e8237644f0920f1f4e412a7c0d3851a7e119c7878f150d2a3dd478f8f811d8542563f890a0a2c74e1469f84671e1e3c5434a8dd71b9a501ea039140a787359c61693c31dfd3e069c28d3f08ce3c3c78a86951eea3bc478f8eb90e863af47b0500da70a34fc2338f0f1e2a1a547ba8e8d287647ac75e87431e3d3b0e9ed8dd524253c5e149921ca86b3bc49ded09b257549de04f8a5b1bce4292a41cddb181e484a95fcd67185a3bfc39086a91f1d4c6e6458d6714be3ca2936cc9f194644ea9f9d3851a7e119c7878f150d2a3dd477d91ed256e450c84d4c3d987a37ac6ea8d67185a3bfc7a0854d27e53b6e9c28edaa80b47ac95d8e8d27d93a9e77892ba9b2f123c8eb53d1a70a3f3469f84671e1e3c5434a8f751df63f847428ba91956463a7d9cc8b1ace3fde0e48f289edb0ad47944cef9e52506e31f8f8e9ebf4e1469f84671e1e3c5434a8f751df647b486b8fe11d0a2ea47d8ccb126774cec6ba545386224d4a957d24b10353c769c28f131da250ec78e4e95986e417276dccab1952463a7e6d385196232bc8c753c3907e4f0aa3fce731ace30b477f80a128fd4e3e41b88b91dc13dee9ed937c9a7f322c69f53439b4e0a2c6c9536f99ee33ec6b04ec78e2e366269fcd6725323eaa8d9d1eb1dc23a348a08d791fc12fee509817f25d349347f7543f9e3e47ac746943f27da4e5281ccd7b177f450c9f64f19a70a401469992ef1c2a3eac78c8694a32b076c2af84d7266e3bc462b92eb1df64bbc8ca8f0f1ea2119a8cad3851fd548e673c8d311a5e34cc36587b91e5230b47978e830b9248e495253378abe135c95d5239a70a38dc6988d331a4a144c8e19230a54b4a94941537fa70a3c52742d3831fc131469c28c3b1fd647bc60d8eed037a4d947f04c4d8f9a31346288e851a6234dc9bf53e78f9a358c6598e851a62) (q (ReplayFast.packedGroup 6 0x30b477f8f871e763d0486a8e4926a543562bc8d67185a3bfc7c38f3b1e824bb455791c12086447469f84671e1e3c5434a8f751df646ac64591e324de3b848eb8ef11d723b4c7b090dd1d7a3ddc0a390d5155e359c7c38f3b238234fc2338f0f185a46ac7708ef11d723d8475e8f150d2a3dd477d91d71dfe3d0482190dd1eee051c2bc92ed1da644740cd875b22c54356948916b2682477434f85671fc243548b1519d9ace30b477f832105263e3aa0dcc8b1ace506c79451639916359c2dc908b1e52039c8e492aa9f0f44749e1936b1ace30b48d58b9d18224f6c6f08eff17364a642e08f8717e637548b18133138a36448808e7f176a31048ce8b192421458e7c38dd50af23044724920ca23b359c616857918223bfc2e08fb7178a376472492169f0334fc2338f0f1f01501e69f84671e1e3c5434a8e2f1c46501a7c0cf811d7a4d1a7c3cf871a7e119c7878f150d2a3dd477d91ab173a15e45cd9299223a406477091d722063bc478f8be71d723b4c70f8cd71d963d8476e8ebd06a64d1288ecd67185a34fc2338f0f1e2a1a547ba8efb23562d1c6088eff1c9244748b18d5b026627147b48ee123ae31ec7788f1f1d7238ac7b093971d79356e8b18c8b1ace478c7248d5b23ba46ac2bc8c111a7e119c7878f150d2a3dd477d920d27e63724a128ee123ae3c7c66b8ecb1eaa3ca43f8941aa84b0d846b38c2d1dfe2f5ca128d3f08ce3c3c78a869519163542a12cf8f1c6e347c84094250bfd458e88e8c8b1ace478c7248d5b23ba46ac5a38579182230b469f84671e1e3c5434a8f751df647b477f9039252245049d689c5288a310c8f58f6127e6458c75e8f1f284e159ca048f8f02723f0a88ecc8b1ace478c7248d5b23ba34fc2338f0f1e2a1a547ba8efb235647b488e8d7b22862eba9e3c4d71fc1447688e8bd71a7e119c7878f150d2a3dd477d90978dba2bac742511d9a7e119c7878f150d2a3dd477d926f25221b747f04d5b9ace30b48d58b9d0af2304477f8b9b25324d74a299217242a2f4c6de81331ab54fce6b38c2d1dfe17047db8bc51e553e1e2bc8e4927a546ae2bc91ab1c924f4a8d5d1ab18223e1c6b38c2d1dfe46ac5e28f4126ba39dc357857918224f6c6ea8e49203a483473d8c410dc648445f98bb71822378458c919d1b4e442a7c3ce491ace30b477f8bc51e823cec64591e326ba477473c8f871e522f546e48dd726d6359c6168d3f08ce3c3c78a86951eea3bfc9f98ccd19ae44748f78f8f0a263b4c71b921d11b217fc84153f39bae37245ea8d3f08ce3c3c78a86951eea3bec9f98d3f08ce3c3c78a869528361fc47aa909717aa4cc47658d991ebd425e4fb9412a7e7458c9f992b7228210f446c807f23d63c7c8f983f11eaa3e5c3f890ad1c0e420a7c3cd67185a3bfc5e28f4126ba39dc5db86af0af2378480e8e7b0dc6316c7c3541b86c2359c6168eff26ae506c7e14f879b5e369c884910f249e371a8d5c5791c92391292fd36324be46aa81dcf1f20f539166088d67185a3bfc2e09217242a4ac40998d911cfd4886616929915de0a2c63c51c19822359c6168eff10aa05247a08e949fe3303c80452339ace17dc2e08c2d1dfe31ac6c88e7f1bca310447490489d87305c76150298b82359c6168eff18d6364473f8de5188223a45ab875920924492635c8e918d6451440d4c6b9ace322c8f18c6b1bce23a438f8c3f03ce492c1d3902898d74774635923311d2379c7f88c60a46734fc2338f0f1e2a125c7088fb91fd64eb477889f715d64aea635cde71ace23a473b8c2d1dfe2f146ec908718d630fc0f3924b0af2392490c4ca38786335c8124ffd90aa1b1c61d88e91bce079c925924110362abc82e8ecd17fe31a47fe91a6a67f23a46b3933f1e7630ec9349145155d31567dc93aca67f313c4748d671a7e119c7878c8b23c630fc6f381e7249615e4838933f176a315438f849723ba328c4749232994747bc7088fea9c3747cc928c7f307e23b741a99250a4d33054934533f985a3644474933f11d2451440d533f9fe2379c6304ff18bee2ed44748c3f1fe1494615a8cd71bfe4094928933ea28b30fc8a254059a7e119c7878feb26ca5012630d0a518c241aa919cd67185a322c8f1871f23ba149424b8d911a7e119c7879233228247ac7788e111fd641c48a28578a467335c6ff8d67185a3bfc6708d1f1c5648cc86e8aeb13ee4a7a919ce331a7e119c8108e3d134a37e49189233246a386c65189f715d632e464a8c9123813e0672c8d3f08ce3c3c78a9141275a47ac7c08fb89d1f38f44d292469c2334fc2338f0f1e2a1a547ba8efb1c21387669f84671e1e3c5434a8e271c3a501aa2ccd67185a364461d84610b823bfc7ff8fb70d8e412c5578de70802492a708ca6d10ea240495b51459bce510e0f3924a97b72e742fb8bdaa627379c628c4012495465661d8d67185a364423085c11dfe3ffc7db86c720962abc6f3840124953ffe6b38c2d1b2230ec7ff919508c234fc2338f0f1e2a322c8f18e3718a24a0c9898e79257e0a4c8258eeb1fd63ee49b291dd0e32025c8cd90dd1de247bc9d68b9d0d82473c6d18bb528863af48a290911c223f92989d195185a364461d8fff250631449899195185a364461d8fff18a210046428e371876359c6168d911a5e322c8f194591c5a3e8c8408567228a477486e86c126f2) (ReplayFast.packedGroup 6 0x3c7c66b8ecb1eaa1fc46c79081100a461c6ca90209f533ea48209187229e40645f38370a0832f5c6b38c2d1dfe2f147a08f3b1f524dac73c8d3f08ce3c3c78a86951eea3bec2e0904117ae359c6168eff178a3d0479d8fa918ae3e3c9eb8ee3229d4f5e5eb911d27ae41ec7228e2d21ba363c48e929c9c8b50ec26b8fe0a7af34fc2338f0f1e2a1a547ba8efb253e3a1470a90dd113238b46c7929ca08339fc68f8e3720822f5c771914ea08341049eb90191c4638b472253d7a1021fc42ff8ed7243a0c2c7428e1511322fa27a6cb9b173a447494c9157138a322c6b391e323ba30446168d3f08ce3c3c78a86951eea3bfc2e091c117be3cec9e1936b176a3d349eb94410a3248541b88fdb1dca4f6472f923b284a461c9a3942721ba3e3c73f929d1882458a9ebcf4d1ace470479d8b9b173a447494c9157138a2f5c6088de11a7e3ea48c38e49242a453c9eb907b278e38b466b936b1a7e119c7878d67185a3bfc2e090dd1d7a2c346a89011188239fa9e3d43b278e4a7a771cde127ae40626c7d14b229a34fc2338d67185a3bfc2e08e3b1c6e408473f8f87802636ac625507b9a7e119c7878f150d2a3dd470a8f1f09ae41ea8a7cd3f08ce3c3c78a86951eea3bec8f692b722864f1a722cc111bc234fc2338f0f1e2a1a549eb8da323de4c2c769518788ce3c3c7338567100a24dc75e8f4f204240549a38da512f2375c80c89a9230d3ea669f84671e1e3c5434a8f751df62bac36e8e849e9b359c8e08f3b17362e7488e929922ae2f5c6088f4d1f5239141b8914f26d64f0c5cd8b9d2532455c5eb8d67185a34fc2338f0f1e2a1a547ba8eff0b820dc48d28be724763e1c6398c75208239fc6208d8f22c6408440290810fe2001c7aa8cb915d63b8a8a7cbe721ba4a7c57593469c8b2e747248e44a0833e1c63a8c731a7e119c7878f150d2a3dd491d936b2786347c820941b000e17fc65c830b24393e1e69f84671e1e3c5434a8f75287e3e1c5df4fa9938a30445d882ab0a323b947d49214a53b4dac9e18c8b1ace42043f88ed7219a2bec7944bdf987e4fcc1b891a50b82359c6168eff1f6e322c8f191dd23823cec88e929917be4a745e1911d229e312478391db2446512c88e51db9ace322c8f191dd23824cfc62789c517ae0dc48ed8fdb02ee457c6ec8d671e76322c8f191dd223a45248a38c111bc230b45cd8f291b62379c7448bb508023fbc9258e6f27ba26a49ec8e35249e2b942f88d71008a41144168f3d217a167a9eecd1f1c6634fc2338f0f1e2a1a547ba93dd1ace30b477f8ce11a7e119c7878cd7129a32d475e934724a23aea9eece151e3e47ac57591409d13322c6b38de71e52347c6168eff19c234fc2338f0f1e2a1a547ba8f1d287e437475e8cd7056a2c34812865f1d1e40845c48dab1d114a766c88f6922b64a749ee8de524662ed473483711fb63e9c6b38c2d1dfe338469f84671e1e437475e902124562c3422c8e6b01923ddc44589ef260a3a7c8664e6b88b227146ec911d1bc22c349158d67185a3bfc6708c8b1e52100457d924b068639ac866834113ea3b5c7a1867d2116431c6408d5323693e9e7b0943b1d723bc410d8ee5266e3f825efd3f3223a2e6c94c915717be465c7d350cda19a33348675111a68a3c347b74e6b961a48ac5e1919702ee359c6168eff19c234fc2338f0f1e2a1a547ba8efb23da50fc66b934506a63b5c76e8edb0cfa4bd48638d7b1c9239ac71a91110be2493a783cdd918224f6c1a19212996b335c5868599196a4092744d14b229a3e0c2e28c4521a52fa668f8d67185a3bfc6708ca3175f335c96b4fa7976e369c724910a97bf2f7c1b88bb70802367a9f9c5c11ace30b477f8fb71bb244746088b9b25324fcc8389217138a456c8ab8c411bca2f748aa4e45a23a2e6c94c8e44a383470435191a5223a2e6c94c8b9d1c9239169a98e4522ad2efe69f84671e1e3c5434a8f751df647b45df4f87a6364674a0d87f1000e3d5499893d0a383470461d8c111ace30b469f84671e1e3c5434a8f751dfe17047c38c4f026611847d3904b20be3edc737854d037a38dc61e8f1f23d63a3499b8fe09f0f100488e9299185a456c8e0904318223e1c6b38c2d1dfe4a648ad8f691876322c7948c3322aa39a426e8baf0b82359c6168eff13c23edc31f919d0a9a39bc69f84671e1e39c45f48e89233a34fc2338567142a3f0c2ff91c9281244cc7498a0f1e3a3c1c7ca90c69d133af47a78f1d1eee40844a6894513de02fc40291b504ca431a5f4d19d1a7e119c7878f150d2a3dd4a1f8fcf1ec2437475e8f772042159c50a834113de4c147448be8975f086c82f4d51a2c646aa6add3db1baa153491251639a7e119c6b38c2d1dfe17046e58e3b1c6e408473f84dd22a930f669f84671e1e46ac75e8f6128763ae47f08ef1266d46ae716919d0ace42043f8800728123d549e8878519aa47d286acd3f08ce3c3c78a86951eea3c7c8f58e8d266e3f827c3cc3b223a37ac925511d98224f6c69f84671e1e359c6168c8b23c63bfc2e08aaf223a3e1c79d8c3b1e82470486a8aaf1ace30b477f8f871e763d048218c3b23562e742bc8c1117364a64a2986c126f22f4c82e911f176a1fec3b08c350eb23cf42cf50d5a3ba467486a8e6f190a4c6c8258ebd08c23d846c88fcf080239fc6ea8fd515aa30f286ac5791ace))) (q (ReplayFast.packedGroup 6 0x44746e492830a9a3ffa895cc8b1ace478c91091dd223a34fc2338f0f185a3bfc2e08e792256316462786c71f6e38dca148e6f0a9a052494191991fd63bac8f78ebd0ace3e8c84054298b82359c6168eff22561b1c7db8c63189e39e464591e32442477460a8c3b2852396442a8eed0e32025c3518fed24a6333c9868d7f1b3950a68958c4f182a51642e08d67185a3bfc3638fb718b239e464591e32442477488e8d3f08ce3c3c99991491cea46547755199a23a4a0c71b8d3f08ce39d4840944b259d36768cc8d9ca61b396460a94591b92447498d941b2619333e72c8c4f182a51646e4911d1c22391c66794291b39494e72c8c1528b2372488e8d3f08ce3c3c7f5936517b635fc7f091ef261a4c6c9988f6328354656a048ebca29343046278c1528b2372471b911d283642042b3930d1b3939d688e8d3f08ce3c3c6b3887512024a7c78c8fa31d794cce6ed8ea79a7e119c7878f151c223ee49d68aeb1a7e119c7878e1113ee3fac753512b9cf2322c6b391e32442477488e8c2d1dfe4a642e08f6922b6317c3db8fb722564ccc6458d671e5218fc8a5914d1cde153461a9443250634fc2338f611e3a3bac75c8fcf1de2334c9708ecb275a3d546d187f11e924b3c7e1533388024ccaa21d2831916359c794863f1a7e119c7878f150d2a3dd475e8567142a3f0c3f8800723923d547988f7f141e5024480944318e631d443a8cb8a88750fc9e68cd31a26481c8448d5925f5502669f84671e1e50147f5940923dd430669f84671e1e4302967c567100a4b3a895cc2d2532456c0a481e72665488661692992442172420e915aa443305461d8d67185a3bfc2e092210eb239fc895814928b236f4a21512b982a1b0491092991ace30b43ac915b17362e74577915708c230ec9bc87190e1a4764564912b1cea0cac2e08eff1cfe158c88e8d3f08ce3c3c8a4811b20ee399c04f8b531f6e38dc8ca92990d8230b43ac915b18764de404c86a31b7622fc8d35195a32a39bc2a692832142494c810901525824afc7f593651dd63bc48f78fe51d79494e86e8f4f1ec23c74a048fcea29330543608b9b173a4a649108aef22ae30ec616875922b64de435191a1013245245ce8b9b25325064929514997ae447469f84671e1e3c5434a8f751df647b48a48e851fc2450c3ab9364a29334fc2338f0f1e2a452469f84671e1e3c5434a8f751df647b406b82c91af545267dc92a106aa4eb2910ce490d8230ec94c8d67185a48848ad937923b20cac35185c11dfe39fc8a49147182a2e745cd90530e1a22d48ab8f3d176e167c7fc8c351b765162910cc3b1bd64552860cc85263642ee75e91ef1ec23ae25f5cbe520a614445f590c121752f9682a8be520dd2f7e8408d49214144766b38c2d1dfe4a64608911d17be4d749108371234a47f47938bdf223a2e745cd929922a646947938d67185a3bfc5ef935d223a4a6493d8bdf062227145eb80b11e4e4fcc9e1936b1ace30b477f935d1a7e119c7878f150d2a3dd477d8c4f259a1c3468f8e6720a6402c72f912d17be397c9f98c4f18b24f0c9b58e6d1ace34fc2338c8b1ce24334794865f13ea091c9cf8f431e223a748bb8fc30a72343c816851b09160e5c72e929f21124a6a896d12d1cea3f0c3f885ff1dae4e7c8128cdd09163a1293dd15b1bd64d8a8a9d157176e0a2c6d39152a3fb476479d8c3b0d824de482e915b186647f2910cd67185a3bfc5ef935d223a2e745cd929928a648848ab4f27a7e64f0c9b58d67185a3bfc5ef935d1cda44747298b9d17364a642e08e690eb224c45778e7f22b6455c68f8e371e4e4e7c099870d17ae514c188927b0a76197c2ff81771cce42047e18e2f1cea40f473890cb19ba41f29f9cd67185a3bfc5ef935d223a30446f08b9d17364a642e08fb727e637640bb915f22ca47048ab89c506222e646d78bb51e82486c3ac893122b649ec38687b31aed486e5ef8d67185a3bfc9ae85c11f6e2e749f98dd906223d045da8daf173227148d280b102ee45948af911d1822378498792cd0e1a1ecc6bbcc3f1bce10049258fef22a21cd46da903d0866150c6bb921b21614c3e6b38c2d1dfe4a649874f41a34a02c448a91cd185a368c04f907324f62fac498906ca61f3644987915aa3832f7c88e8bb715de0a2c6d3915297bf2e746458d6723c630b477f91dd17be359c6168eff1e8247025efcf3b17be322c6b391e323ba46747a68bb7178644746088d3f08ce3c3c78a8695185a3bfc94c85c126d63ea46d3926b1bae430c55691531cd21b8ca208e7f22b6205432f894b0bfe34bc68f8e37203a3f0c840912f06e234247118e2d17ce3de4a0991ef0cae3ae486393091ec149ae7a68c8b1ace478c8ee8bd524d644746458d6723c647747a68fa927b634fc2338f0f1e2a1a547ba942524763e34a035425a1ba363c6d3936b233a2edc84085ff288239248a9526b9ec24a7c4fb93ac97bf2f145ef54419ace30b477f85c11cd21b8c9cf8e7e9f5320142b38bb71a7e119c6d38d5d22a13d366458d6723c6477488e8b9d185a34fc77f8b9b2532455c5eb8f4d1cf22f147a08f3b1f522e6c5ce911d2532455c0a78bb126d6271469f84671e1e3c5434a8f75288249ac91d942517362e7488e929922ae510469f84671e1e3c5434a8f75138a2ec40a7926b24764dac77d91ed20724d1c8a090dd23d6) (q (ReplayFast.packedGroup 6 0x3bfc2e08c3b24422abc8b48d911f46359c61691691b2211849108aaf02fe305461d911d1a7e119c7878c8b23c638dc7ff8c3d2002412c36088551cf247748cc8ebd2472159c8408e7529063a9a73acd2f223a39d4a0451999916359c8f18c2d22d2364461d9221155e30f480086c123ba06f488e91989f473edc4f09268987b45a47ff8e371ace30b46c89221168e305488e8c8b23c630f42e4841323ba2ed47d18f0b1dd650ec0ed8fe11c92414261ec1490a9a39bc8b48fff1c6e359c6168d9108c248845578c151876322c8f1905f25a606f48ee8fa31e163d8461e8fce9f4746740a4854d22d234bc88e8e751f4545a661d8d67185a322c8f18eff0b8239fc8b484dd1bda3b3c3db89e11b1d3b3e7db8ecf24422d1c60a911d22c248fc69f84671e1e3af450a8d3f08ce3c3c91f8ebd190a159c86e919d1ace30b477f8f8f1a6e48845a38aaf136e305461d911d1e2a1a547a48d3f08ce3c3c91f8ebd190a159c8ce8d67185a3bfc7c78c8b17f2359c6168eff1f1e27bc6428567233a322c3f891c91e62283c97d8f2913be42225fccfc30c7e3ca27a4cf7713962024776854d25063d247d1890117f221d470a51619dd63d8475c8ef1176a50ec48081db1f3a3f840de8be09d9f477420e8d8f22463b3c8b08a9b186a36ac6254f49a33a322c6b3912b1f8548fe2e08d67185a3bfc73f91691bda137461d8149151248fc82491610dfe36ac7a451698b82359c6168eff1cfe3e3c9108aaf182a30ec64591e3173645a473c841d18b6317c3db91dd1f6e4d6473c8d3f08ce322c6b38e6f0292104c53f92cf288634fc2338149259e44742a692831cde34dc9108b47136e30547878f150d2a3dd43f88fa31e624c3486e8ebd204228545fc82ff190650fa9acd35910aa3bb440481e724ca2cc42b78f3d176a167a9acd221155e305461d911d26b23bb40de90c1182a48845578c3b26b23bb44e581bd1a7e119c967817f223a3c3ca419423280e466486e8ebd20423ddc6428e3b13de42048e48a0f2609430686090d5249634fc2338f0f21ba3af48108e3b2355492e9868eeaa2d317046b38c2d1dfe39fc6c7814924422abc82185c11ace30b477f8e7f1f1e30ec88e8c8b23c62e6c8b4854d0b82359c6168eff13c23edc9418d3f08ce4b3c92585c11ace30b477f89e11f6e467469f8467261a43748108f771c7627bc78591c9141e4c12925ceeb1f4643747858e3b204145a68ee86c10eb237ac61a91231d9e45a42278f3d176a167a8ccceeb2876076c7f053599a7e119c967922102fe44746458d6710123ca431f93592392283c8cc90dd20423ddc4f79304a3334c347755359a23a34fc2338f0f1f8632148608f4f1d7a520ca1190211dd6387471d9358a8873f0c895c63f1e51363e9108aaf182a30ec82e8deb24a6449c5be9264a44344746b38c2d1916478c77f85c1244247746c7912b1cde15340a489e11f6e510c9da8d2f2331510e7c7930d0b82359c6168eff13c23edc0a4854d1cde4ed4a21512b9916359c8f1922123ba363c8958c15187630b494c924b22b6118482580971fda333ca418e10999f333c2e08d67185a3bfc9258e7f1a5e4a648ad91d31f6e322c8f1922123ba363c9da9148a61b240443a929ea29339d48a44ccfa25630ec60a92991ace30b4925915b08c2412c04b8fed0b823bfc73f91d31f6e322c8f1922123ba363c9da8e59199e4c347f88d9ca49737ac8958c3b22aa22fc92551d39916359c8f1922123ba363c8958c15187630b477f85c123a6322c6b391e3244247746c78c15185a3bfc2e094591bca30ec45f924aa8b339fca2c8ddf1c21474e6bf8e7f28b2377c7084d7f9bca45526c7d12b2442305461d911d1a7e119c7878d67185a3bfc2e08feb1b1e3edc4f08d7f23a617046b38c2d1dfe363c7db89e1182a30ec85a8dc928b239fc6f28c50a16b44747758d3f08ce3c3c6bf8ebd0b82359c6168eff1b1e3edc4f08feb1de2501478a8fb91916478c91091dd182a30ec85a8fb30b32377c6e993ad1dd21e0448281bf23ee3d5449e9194a16b516473f8de518a1474e8f78ddd28b239fc6f2915509ba494c04b8fed23a2474ca419087214a1ce485a5253982a30ec10d905ca32b42644fb8df7257531660df91f69aff17046b38c2d1dfe363c7db89e12289363e88e8eeb21ba34fc2338f0f1ace30b47f58c8b23c648848ee8eff233a363c6bf911d1dd634fc2338f0f18b2465462c8d67185a36442308c8b23c648848ee919d223a34fc2338f0f1fd63bc47758f151f7244ac60a8c3b28b2412c38c86a324a63af4a048ddb28524eb26bfcf8f1afe359c88e8d3f08ce3c3c7f58ef1280a3bac78a8fb92256322c8f1922123ba1fc47988fa3258244747d187f11eaa501469f84671e1e4d947f58c1510aa3a5438c86a317b63f847f8928323de4c6ca3652c19d7a159c642940925822ed48958c151876520c6d18fed22a2025c72a905d1cbe320a960d429275935fe6bf8c8b1ace478c91091dd233a159c6428fc30c7e3ca26bfcebd1fe24a0c8f7931b210618fc7944fa39dd634fc2338f0f232b15340a49194a85327dc57592ba98b33ffc6b38c2d1b22118488e8eeb21ba363c64591e3244247748ce912b182a30ec69f84671e1e3c2c82587190d46494c75e8567190a4202785d19d1a7e119c7878e6f02923c2c8404fff982a) (ReplayFast.packedGroup 6 0x359c6168eff1f6e4cfc73f8c4124423cec88e8d3f08ce3c3c78a86951eea5014a398d67185a3bfc7c785c11f6e3eeca3f93451ace322c6168eff1f1e51fc9158cf11e5238946ff8cdb19be0d4c32f8ed71dba3dfc8c48edb1f9a19f48f991f525ea481c2df8785262a3564922907f1a4206048c88c91089648bc7b890f108b241827ddcf1d1a7e119c7878ebd1c4a51fc66d8c8b1ace478c7948afb056a079c81491dd1a42432c1a98edd230647d40ed8fbaa8e750fc1a19169262605fa8b4c3431bba303c909500f9ace488479d911d280a51fc66d8cdf1e3a437469f84671e1e3c5434a8f751df6481c6ac8d57128239248658353048e461476d93171d3a4e0c0d08c9b06263f84817900f1dbe3dda7ddca6d1be533c67128cdb19e24d141a98edd1efe462c8f99207149a3eea99fcc2d1b224cfc69f84671e1e45a41a18e1b1d7a51cc6b38c8b1e5245a41a1917d168e39bc9108f3b1a3e34c4719911d1a7e119c7878c2d23c63bfc98e8f191ace322c794917d168e45a41a18e6f24423cec88e8d3f08ce3c3c9e88d6724423cec76e8baf28fe38725d7ce3d1ace322c7948d3124423cec88e8d3f08ce3c3c8f194051fd64d941a091ef28f22ebc7f08c3d23b94f469e88d6722d239bc9108f3b28fe38729e8d4051fd647bc66b859924ed3c6669f846722d20d0c70d90dd2042322c6b38c351e5245f47878f150d2a3dd478c8d6724423ceca3f8cdb22fa217c8b48e6f1a3e38945f48ced177e377c18f925123e647d4686878521960d4c6d293d11a7e119c7878f150d2a3dd477d90751f82519278ccf1f23d63a3478c8fe127c64b848a0531da80a3fac9b291ef1bfe335c2cc894d1daa4e143f9925119c2477461e8fe11d5a05ec9219138a7c736ac6ef831f27f53c666b3815f01ae3c629fdcbb510be2d1c5ce8b9b25324f6487e90751c7f1c5c8b654658e2e475a928cd1f1c66494270dd11d1ec23baca328e1aa4ef253476a517da2d20d0c7378d67185a364499f92211e7634c488e8d3f08ce3c3c64591e3229a45f48ee8a5b24ee386c86e8ebd1c7e322c6b391e324423cec8b49277185a364499f8d3f08ce3c3c1a18e1b1d7a51fc86e917d23ba45347378e1d17b2408271fd4051fd64d9477891ef17b247ac66b8ecb28aa16648108edd127a3ca41a094791fc238fc73387b3013e40549fd9140a4ef359c6168d911916478c8be91dd229a45a41a18e6f267e488479d8d3f08ce3c3c93b947f1c4a47bc75c8f6117b2437475e8e1d204149de6b38c2d1b22322c8f1917d23ba296c8a69169068639bc99f92211e76447469f84671e1e50147f593651dd63bc48f790dd1d7a2f648f58e2b2042450404f8e3f1fc213cc93b4e3fa23a34fc2338f0f1fd63bc45ce8b9b253250645298c3d27c638fa93bc59919ae347c6988d2f19164f7c76a83f11dba45e41a99479206a0d040a39200a7bf321c9f7517da2d20d0c88e8d3f08ce3c3c8be93df1a7e119c7878f150d2a3dd47128e271e3e47ac8a08da324ed4f7e7f58ef123de47ac71593df228145f66b38c2d1dfe488479d8ce122d20d0c7378d91267e347c5ce8d3f08ce3c3c78a86951eea3bec5cd92991c36437475e8b0d2752336c73083530cbe3dfc747920703b640846628e4910ea45f498e8e8522ae1b245d88c13029e3f6c8595169987e45a270ece3d1a3e06043898e611dae48c28b4d31322d14f7e6d19277976a10048a851699ace30b46c8911d1a7e119c7878f151916478c0bf881b22d2477493b93df1c3a3fac7dc93ad1c4238ac774942323dd4f7e6b38c2d1b22206c64591e322d2477493b8b4702fe4cfc9ef8c0f1bba484a70ecd3f08ce3c3c78a86951eea38747128e2728462eea9efcd6724423cec88e8d3f08ce3c3c78a8e1b1d7a4f7ca3f8feb1f724d9477893ad187a3f84124835525754f7e6b392211e7648ac88e8d3f08ce3c3c78a86951eea3bec8f693df1d1a4d948a191eb17d23c7a9efcd6724423cec9158e1b21ba347c88e8d3f08ce3c3c9ef8d6724423cec9158d1f1c6634fc2338f0f1e2a1a547ba8c8b19b63e8c8a08bbf23d63c7c76592511e514f7e7f593a91de24f7a61ed11d176a34fc2338f0f1fd63bc46098a53271e41427ffcd6724423cec69f846727bd3e8e6b392211e7648ac69f84671e1e3c5434a8f7517d23c7c97053df89e601e47f08f77271e3b7a5f4ccdb25ea3b741a99344a9073ae49d68ef125c149de6ef92769c37359c9108f3b1a3e38cc88e8c8b1ec23c747758cdb28fe386a8b4c17f1ace488479d8d1f1c6644746168eff191633848b48f611e3a3bac66d94831c3605fc6078ddd2425386e7e78f29129a0ad470d54839ec23ae488e8eeb1c4a389c8f79483275945a640d817f185a364499f911d1a7e119c7878f1521ba3af48b48be92906508c70e8fb927be4eb28b4cd6724423cec6168d91267e34fc2338f0f1d7a2c3491590dd1dfe338442f8d1f22d24ea4730865f1d1e4c748104be99c1e359c9108f3b161a48ac6168eff19c2347c88e8d3f08ce3c3c5f48dc91ace30b477f8ce11a3e364469f84671e1e3c5434a8f751cc23894713865f1e3e3a3c8f5902122820c7c6f48c6097d33fac8f78be90cbe144c923531d9c2239246ef931ca753359c9108f3b223a34fc2338f0f280a3fac8f78cd7275145a60bf8c0f1bba484a910cd67185a)))) (q (q (ReplayFast.packedGroup 6 0x48840c08f3aa62b359c9108f3b267e4f0c9b5911d1a7e119c7878f1519164c54a028fb926e247c48078d6724423cec9b89489267e4f0c9b591f11a3e409488e93151b4634fc2338f0f1fd63bc49b2916921ba322c8f193c11d7a400c7ff8b0d23b9403e9418fcf1d9649447945371a23a4c546d18d671a7e119c7878feb1de24d949108f3b181633747f0900327b23b1c77051f19ace30b477f8f8f2912359c9108f3b267e4f0c9b58c8b1e522bec69090caa913447498a8da3176a34fc2338f0f1e2a3ee499f94891c464a0c774840123e152264fa8f1106a63b7488e9315280a368c6b38d3f08ce3c3c7f58ef11e2a3ee48b492211e764cfc9b58c8b23c63b2c6778fcf1cce376c9e094891d7a3f0483a85671dc202548ee5315a2d243746b392211e764cfc9e1936b185a34fc2338eff0b82337c66d8e29262a4cfc7148d6724423cec66d93c326d6322c0068b831dae3c449b88d1f1c6e432c8418d091e514dc699f800d1dae359c9108f3b19b64f0c9b58c8b185a3bfc7c78f2915f634848655315a40e33147308f8f1cfe35546ab8d2121960d4c32f89f51dae4c5478893712106399c6e58e171c7644e48108c91193a13746d28b8919723e0c63a86ff1fb6403a730d33f1c52359c9108f3b27864dac71b8e611ace322c794933f1c6e488479d8d1f1a5e336c9e1936b1a12432c76b8ea09cc3420c3f885ff1dae4e7c3508e6099df359c9108f3b267e4f0c9b58c2d1dfe322c67751699ace488479d933f27864dac88e8c2d1dfe322c7b08eeb28763ae45da8da31c523bc48b4933f223a3bac7148d6724423cec66d8c2d1e3a3d849e1936b1dfe376c6e88e1b1f9e3ba47c78ecb149a51ca8b4d1691cce400c9868b831e2233ba986d33f1c52359c9108f3b19b64f0c64591e3240e331495d8f9d10ea035c92a91dca2d3368ca448e4920e933be8408fc31c6e33ba9b8d33f1c52359c9108f3b19b64f0c9b58c2d1dfe00343f8920721023f0c71b8d551f1d51ce7aa800d240d4cfe6b392211e7644746168c8b23c63bfc2e08fb7267e3e3c73f8c411bca51cc9b8852b22d24c349b8885f103636bc2e08d67185a3bfc7db933f1cfe37946208de3173a4d8c6ef8da324661d645ab809f224e448c834925f1b8e42443889072a467359c2e08c2d1dfe3edc99f8e7f26e20e9c9b18da31bbe2b6442f881b1732379464591e323ba100491990fd17de23a4118906b20ce429c218921e97df4dc46b392211e7651cc2e08c2d1dfe3edc99f8e7f074e14ac9b18bef1916478c8ee84011b46377c87e93fb22d2217c5da8daf1bca378c7c78b9d1a7e119c7878b9b25323af481d8f0d09ba3e0c54d8f99233e443c92c530d9ec23bac66d947f1f9e44447128ecb29064c3476e91dd06a61d645ab9055224a397c7c3503b9a7e119c7878f150d2a3dd42cc869b207543f66b392211e7651cc2e08c2d1dfe3edc99f8e7f26e20e9c295936317de10046d19169168e2ed47c78b9d1a7e119c7878f150d2a3dd45cd9299063e125c7868ebd0b321a6c87e8d9f1e3e47ac7468fe127b245b43718717221948ce6b392211e7651cc2e08c2d1dfe3edc99f8e7f26e20e9c295936317de10046d19169168e2ed47c78b9d1a7e119c7878f150d2a3dd45cd929924660c7c24b8f0d1d7a166434d90fd1e3e47ac7468fe118264f6471f9050a467359c6168eff0b823edc9b893631bbe217c6d18e4920e9443e7249073221e17c48824f0d9a7e119c7878ebd2456359c6168eff19c24374645902108b23ca457d8341219a3c348454bef9a7e119c7878c8b1ace478c72f905523ba2c3475e88e90bee125c83250559bca31045ce875916ae027c891909120a94d8e2e08d67185a3bfc7db933f1cfe379462092211e7634fc2338f0f1916478c9b19169223a34fc2338f0f17de47bc7088feaa6c747743ac8b57224a4d8c91981811d794d8e8b494731ace30b477f85c11f6e4cfc7c792211e76447469f84671e1e3c5434a8f7526c647ac7788f1f1fd6335c8888c5528fe3b2c7aa8edd001a0d4c9038d5721994d8e8a08e8d0b82359c6168eff1f6e4cfc73f87591bca2d5c9b19371168e447469f84671e1e45145da8e490eae35f46d38ff8a28b3fac61e8ef11fc209241aa92ba9f0f322c6b384011e52412457d8e6f219945a69b8817f0b82359c6168eff22d23eda5f7cd67185a3bfc9108f3b0b823edc99f8f8f223a322c62a8bef15f63ca25f7cd6724423cec8888cd7185a3bfc67090dd26e22d1ca398bb5223a34fc2338f0f1d963b741a98e11219a4d945f74c559a7e119c7878f151c56389462a4bef91322fbc7f051119916359c7b65371a8e617046b38c2d1dfe3edc99f8e7f1882488479d8d3f08ce3c3c78a86951eea322c8f1937123ba33848888f87228a368c5da840122a145168a093ad23d63d8478f8d3f08ce3c3c6458d671e524c4c4748ced1d794b467a1908aa29b368c5da85f722a13e1e2e08d67185a3bfc7db933f1cfe31041a19312a297452c8a68f86a22317046b38c2d1dfe3edc99f8e7f188244441a19312a223359c2e08c2d1dfe3edc8888dab25a223a48a25111976a512c8a885f725a3359c6168eff24423cec64591e30b823edc99f8e7f26e247746709473223a34fc2338f0f25a23ca48888e471c2144467f58eeb23de3af45869110a6e331049b854738b82) (q (ReplayFast.packedGroup 6 0x3a0c73f5287872e4a1a7ffd221162a3cbc6af90711d05438620093b09e2f4bfc9408f1722b14bc678a86949dff34bc69b8e86a6db48844c3936ca4c734843b790249b8f3af47b0511f985a2c546f08c3b183e407490b9113044a497488f4fbf985a40646eb8de1289e445c7df8dc7045e498a6c3cd871dfd5046a088efea81b503477f4f6b985a3dac97884fb18553dae69b87631ed617048708f509b2330b46c85329985a4ca280bd0171dfd2f165e28efea54f30b495353b9a7723bfaa16d42d1dfd2fc65f88efea85750ac77f4c05985a301293ecc2d24f94e069c08efe99c3338477f4cfd985a33f29d2d3a51dfd35ae6168d6a99f330b467c535da6ba3bfa9a4d3491dfd43ae8758efe98fb31f477f4f7d985a3df2743cc2d1d0d3dce7b98efe9cff39fc77f4f2f985a3cba7b4cf691dfd400e616911e9f0b30b47c2515b985a456a93fd27f1dfd3ede7db8efe9abf30b46af5437987e50da74bce971dd52f2e04a8bcaa78338dc6928513246145a66ec8c1d242d4b3638692cd126241da5dfc49721495226371938c9d231e143178e9127e14e366f2938c9a77327489c54378d824de2780d2eb1df649ba70ccb9d1a7e43ec6d18e19200a4b8c1438a2f23ce3c047f04e19a4de386494852819dfe4a04a1b8d6319654f66910881d23d63e7474693d9228143be6ff8cd321dd42de97f90b71a75456661692f0a7973bfc5da8daf17362c542e08e7f1882513a924d221176a10049bb4eff985a1f3477f52099fd24a9467a913e9b0730b46c14b99976a2e649048acd08024542a42cddb1b4636bc5ce8b991bc24f6c80c8c17290a4824566924927964562a2bcbb128ad30f65d88a5320a1338e2e29014a7f33b7497a53e5a7a63b4aa0cca2f129a47da5f1cbe3242d440692b9100a90738bc0b49080a6e34cc47424be397c6483a8a5c83f118a44fa732cff31ae94e0e2c5909ea3e34d0c7dc4eab998a481a86fcecb1dce33549ecd3d91fc151c62459286a6d330645299368a2cf47ac74693bda7da4ef2730c713250d33be5d888b928ad366631f83211f854ea67188c9b1a42505c7565019a4422c5480c4cff9de248840c28f7519fd48469108185181e3774908511d9a2a3ca28dfd221162a30446eb8aad220e317c90b4e239c4604e48414df1996232bc6f84c95992a324489c4d1f9a7e09bc95b831f1bbe36947de4f8f98e631d48744cfb99f633dc804d3e71e51361e6d58d86a83737ec6fc8d7a977334fc616932b286e4f9c6b18eff250232ca98ad1eb266e300a99fccb31ea24c0474151c78d964f9c6168eff1e5234cc69c940ca8473dd491081851de23c7ca118ed2a7a7488458a93d29b9b373411791c6a443359c6168eff24423cec99f936b27864c5476b8bb9283617fc8048f8f1a3e4e7c8df8bb9283617fc99f8d6724423cec6168eff20123e3c9cf911d1a7e119c7878feb1de24d949d48c0f1916478c66e8fe10916144c9ca91dd106e36628dfc6a12049402688e8bb91dd64c5476b93a9181e359c9108f3b267e4f0c9b58d3f08ce3c3c8048d6724423cec6458afb1e514026866818120123af25dccd67185a3bfc5dc8f8f1916359c99f92211e76336c98a8ed727864dac7948afb1a42432a5dcd33f1c522ee48df93149773359c9108f3b19b64c5476b933f27864dac6909024a62b4ea460793151ace488479d933f27864dac6168d3f08ce3c3c78a86951eea3bec64591e31dfe00343f88bb90fe24ea498a933f223a34fc2338f0f1e2a397c67787f1001a359c9108f3b267e4f0c9b58c2d1dfe337c66d8e29240e39847c78d571aaa420c69081a11c2e459c8654cef9f723bac9d690dd1c5e33bc73394710eb605a475e90210e86437a5dcd41b19be336c7148e11240e47747248cc51f8e3bc47308f8f1aae355452690cd210634841a98e17262e2ee464e8c9b1d0a51245298eab20a1506e9d493151ace488479d933f27864dac88e8d3f08ce3c3c78a8c8b23c63ee477593ad21ba38bca0d8cef23ba399ca38875b02d23af48108743095a437ea2590dea7534c5488e8d3f08ce3c3c78a86951eea3bec8f693a923e24d948a186610eae4e0a8f8d33f223a359c9108f3b278634fc2338f0f191647c47308feb1cca47bc9288f28a3e34cfc88e92831ace488479d93c326d630b477f8f8f23e217046b38c2d1dfe39fc98a933f24423cec88e8d3f08ce3c3c78a8c8b23c6452c73385c11ace30b477f8e7f26e24c549108f3b173a34fc2338f0f1916478c5cd929929063d8486e8ebd123a1dbc1d791dd1fc23ddc3ac8bb1182640fc5a3941927ca0c2467193f8a2973ee477593ad21ba0d840b491dd2042452c5a38c3d0ede3f828f8ccef0fe2001c7aa8ed71efe399466d91f1240d4ea66b392211e764cfc9e1936b27523d5476b8e6519b6348481253a9a67e44749418d6724423cec9e1936b2752359c6168eff001a52247c7933f223a4a0c3f88cef262a488479d93c326d634fc2338f0f1e2a1a547ba8cdb240e25046ab8fc7219a3c7c1a98edd1d9647d44668bbea75334849d45489a67e44749418d6724423cec9e1936b1a3e39849d451bf9ace488479d8cdb267e347c9e1936b1dae46fc865900f9c6e34bc35083af273e48042ff8d09210547c66ab90a29ccb4cfc88e92831ace488479d936b1a7e119c78794051fd639948f753719ace) (ReplayFast.packedGroup 6 0x1fcc1f88edd1672490c89c917909c60d4c7f48b2d206a4804a1b4e4799f6119c7878ef11e2a1a547ba8f1f1c8e33ec2338f0f1e2a1a547ba8f1f181e42447788eb91ec23af477d8d311a6e360c58a81851a5a34a4693819b072623ec67f8e211b1638848488cfb08ce3c3c75c8f611d7a23ec0cd8c0f21ba34c469b8d83030a31f46078d311a6e360c0c28d291a4e33dc725920b244e48448dd8e6f212a4e0263ecc3f18fa388467d84671a6234dc6c18d2d1a52001c2ff91811d2642b495689592706408263ecc7d270237741a193f49b173fac9648dd526fa392c7378343270242843f880071be24bcc8c08e851b16507483c4e4799fe3ae47b08e471eba392c710909119f6119c7878ebd2316001c7274f5d9c8e33ec2338f0f1fd634c469b8e4b1b0606149645371a6de3d749b85201a06e051c90053719a6234dc6c18987182a30ec4f08de727622df482e4cc99a6234dc6c18b15264e4bb280bccfb08ce3c3c6988d371b062c546698cd71fd64dbc80b92ec9fab424467d84671e1e3ae47b08ebd165238ac6ff90dd1e2a1a547ba8efb1a6234dc6c18b151a5a34a46938fd50eb626fc7b190a11992334c66b87f1000e3fac9b78f552326405c8fb8df71bf206fc81093711be250749a98d8523ad3f568488cfb08ce3c3c75c8f611d7a2ca47158d311a6e4e047ea8d311a6e4e0467d84671e1e360c4c38b1519a6335c7f5936f264e41c47418e7f271a27849294fd59d663f548488cfb08ce3c3c75c8f611d7a3acc4fb942d1e2a1a547ba8efb15d63a1492f8a6d1fd53f567f494379bfe33ec2338f0f1a6234dc6c18b151a5a349c9448e7f1d0641c47f58cdf286e18bc69091f50fe644ec64a8c9f226950de6988d371b06261ca1b936e9d6738ac0df943d1d66366aa16d09119f6119c7878eb91ec23af46988d371b062c5466a8f6305923fac6088e4928593d8e5948e2b1a52349c3ad89bf21423d8c8fa4e4f981e34c469b8d83030a34a46939227242239bc9c0875b2141462e7108d2d1a5233dc8c0918b241631cc63a87811c9e1aec3ab8cb89c8f303c6988d371b0606147238e21181e424467d84671e1e3ae47b08ebd1a52349c3ad8fd51c423ae47b08d2d1a521fc400385ff1e6246048c68e931b16366c6f892f324060b2467d84671e1e3c5434a8f751df6424475e90dd1a6234dc6c1881d1d0a2ec49ad8f931b7a43846dd8e6f211e395487d4f939a6234dc6c1881d19f6119c86e90911e1e3af45d8935b030a34ac9fa8e6f255a423c1cb8f92a40737c469b92029fab3e2c8508e79015239bc9b78fd523ca3faa723d3811bba0d0c91251e59a52349c8508f8b01524dbc61d8c7c9fab303c6988d371b06261c58a81851baa483c7ea8ad5187e412a63ecd311a6e360c4c38d291a4e39dc7c590a11cf21e4463e8e6f1fd247949b753ab9a6234dc6c18ee105162ecc9d54d9b9a5a34a43c090aca02f34dc6988953202d3d7669b8d310d8e1edc70d53839a4e34ac9c18f5ca61b34dc698930ca12333ec2338d371a6242446cd93811c8e50d47b0912721ba39bc84951279c8e34c469b91271fd2366c9c08e2f212212b467d84671e1e3c5434a8f751df6360c4c38d2d1a52349c7b090dd204237e40b4943f1a6234dc6cd93811c5e360c4c38d291a4e37e40b48ecd213e3e2c73c80a9224550fe766909f1f1650fc1138e791bfe4dbc61d923320ba3ee46108cdf21e24bcc6f882c91d0950d69b08eb927da50d284fcd271a5617fc7498f5d072e427aa1fccfb08ce3c3c78a86951eea50fa723ce471a6234dc6cd938121fa424467d84671cde31b48f78eb91ec2424c86e4e479a6234dc8938fe91b364e0487e8cfb08ce3c3c78a86951eea391c6c1881d20d62fbc8f78f1f1d7247ac7b08e8d21ba4ff44198f651fc23b849dd8bd71f8e3faa9fece671a6234dc8938fe91b364e04717909119f6119c6938d2b20424ff46fc942b035d41ae6988d37224e3fa42fb84ad1b0603ec8325093a0423c966fc8ecc98db34c469b94771b053b367178d291a4e34ac0b490a1285617fa5f7cd311a6e51dc6c1542b9d263d741cb909e9b3734c469b932b1b0543f68938fe921fa28bc7158d311a6e33ec6948d2b1b3639bc113936f28562fbc76683b918da437480a93fd164624f45238f551e4a47e4647909298db3d84a264ecda24e3fa46cd8e6f1a6234dc113936f21d6360c4c38c3b095a3b342fb8a97247a37ac73f8e8318da392483b4befa24e3fa47338bee9b37449c7f490fd145e38ac84884ad1a6234dc6c18a9719f6119c6948d2723ea3d543f890a12106399c02f81691cf2366c81090dd1ec23ae47788bef02924dbc1d08eeb26863b84288831120ed2fbe2fb84ad1a6234dc6c180fb20c943f62568d311a6e360c4c38c0b19ae4dbc61d90eb02924172848cd311a6e4ab46c153719c5e34a469390a10fe23d549798df126e1497e6988d372702360c58a93271b2f376460e916917c6365a834cedb1f9a3a14a0e9168a24750049b75127a24e33ec2338f0f1e2a1a547ba8efb1a6234dc6c1881d15d64e5477890971c9229b463d8c1d1fd5425e4fb9096a24f34c469b8f651b0548ce6988d371b06261c61d8c1f1fbe41746319017844a386a993cd311a6e4e049939016a6c73b4c7f5848f27a54c3652d8b571c352f7683b8bdd20dd51ce6998d391c37))) (q (q (ReplayFast.packedGroup 6 0x40e4a0d8d7b252227146088d89277a3f845558cfb08ce3c3c78a86951a4e0bfc8ae8f551c92135c9f29221103a387c0df943d1f6a33549e68c0b1fc23fac28c814f28ae4a926c4cebd21b636ec6c4503f81ae3faa723ccfb08ce3c3c78a86951eea3bec84892911a6234dc6c18b151c8e3ee4724947a9c8734c469b8d831b462ed420090fa9a5742448f591411b4634c469b8d83176a100487d4d899a6234dc6c18b151c92483299dcba919564cea723d3bd212233ec2338f0f1e2a1a547ba8efb23da450c6bd80d71fc14ef68488cfb08ce3c3c78a86951eea4ef48a091eb1fae33ec2338f0f1e2a1a547ba8efb21224ef47239291175a34c469b8d83103a39246c44e479c8e2eb46988d371b06369c87d4e47982642449de93ad1ec2437467d84671e1e3c5434a8f751df62eb48a08e471a6234dc6c1881d1a5639545d18b7d1c8640fc86d905125223ce47bb8ebd106e123c2dc8fe91f72186c22c81571e063ccc7b84e43975a34c469b8d83103a39246c453bd9a6234dc6c184011f89391e8488d311a6e360c40e8e4721ba3d849d68eb91de24ef472193872899390e72390dd1ec2424475c8ef11c8634c469b91b31b054ef630f87171dc13ef67248fbc9c8f33ec23390211b562eb46988d371b06083487d4dcd983a3732796cdab175a3cb2848cd311a6e360c40e8cfb08ce424472391eb1d1a4ef487593811c5e3d8c696819b145e20cc6408f4f1f9e3f846cd8e4723d63a349de8d2d10663f847b18a2f1f9e3064848819b1e9e34c469b90eb2702360c0c28cfb08ce373c9098e6f1e4a35ca6cdcee91b363e5c0f88d2902d20d848108fe91eae4da47704d2d9c8e47ac7468cfb08ce34c469b8d831a5a37dc6fc92bb272a405c7f089f71fd24b847ab90a11d2d405e7238d2d1bee092495d50a19a6234dc9a18d829a5b34c469b90eb2702391c8f58e8d212233ec2338d831a5a1d6c0b483611e9e3fa481090a11a6234dc87593811a5a0d847f48f631d7238bc72391eb1d1a4ef480b936f1b0620747188bd51dc20d548c991ef1bfe335c113939b1eaa4af2850d2bb272a3d5c1248fe0a3274da47f04d2d9ec634c469b90eb270238bc72391eb1d1a4ef46c1881d1a5a349c69480071e0a42642c892bb1f3a38c41aa8aeb23263f847f48dff26d23f3a694cd311a6e43ac9c08e2f202e4dbc6948d27214202a47c54f639a6234dc87593811c5e391c8f58e8d277a405c9b7909119f6119c7878d291a4e3d8475e875b0336108485087f1000e3cc47828f6319f6119c7878f151c8e3d849708fb921ba37dc6fc92bb20422f5c4fb93ab1fd13d8e84c8c8d0302422a875d0eb1c8e47ac7468f6326e20d0c8f78e7719f6119c7878d311a6e360c58a8e4925c20d547f58fe1264e45a27b1d09119f6119c7878f631d7a391c8f58e8d277a28bc80b936f19ae38ac9b88e6f23ea3d549708edd06a60d7473b8d371a624d148648aeb13ee4aea875ce491c8e34c469b8d8325764e544fb8da71b263fa27b1ce4723d63a349de8a2f202e4dbc66b8e2b26e239bc8fa92e107e23e5c7268e771a6234dc6c18b151ec23d8c775932725da51329b8ce4725c24dc472391eb1d1a4ef48758a2f202e4dbc66b930d212233ec2338f0f21ba3af43178ef31dba138c89d5371a6e2391c6718fd51dd5338e72391eb1d1a4ef48758a2f202e4dbc66b930d1cce424467d84671e1e51347b090dd1d7a18bc77981811dba138c671513b9cce119c0c08ce3a6ea422c81088e719c543ae87593719bb2374c6ee9370a1d743ac72392e0a1d7391c67d84671e1e3c548758d311a6e48a46c150eb9f9e3ee47ea8cfb08ce3c3c78a86951eea3e827eace77264e34c469b8d83162a41c46088e8317c639fca448ee0a61b34c469b8d8307e64c345758fd4a61b3fa49868de721d642946e98ddd26e3391c8488cfb08ce3c3c9b88e4723d63a349de901726de33ec2338f0f1e2a44ec66b8eb31dd24b847dc513b9c8e33ec2338f0f1e2a3f3c9708fb8a6e33af49708eea9ec7391c8f58e8d277a3ba47e781bf1b353f5672389f7257543ae73b8d311a6e360c1f98dd9264e429280bcd311a6e405c9c08d311a6e360c20092b4a713308461d9388a02f391c6988d371b06405c65393951b4e2ecc20090faa02f405c6988d3721d6391c57592baa1d73fa48758fd4a02f405c7f48e471ec6405c5758fe89ec727dc95d50179a6234dc875901719f6119c7878f150d2a3dd46c1898718761b0482e8c0b182a3d8c7d05017a12234c469b8d8305da33ec23389e12702405c733875b02d20d847a78fe92792408280bcd311a6e27849c090171c5e30d42a68e6f1c8e47ac7468cfb08ce3c3c6c18b15103a34b46948d27214217fc9b892bb1f3a38c46fb8aeb06aa44ec72492e11fd23f846ff87af175a47bc8238feb17da3aba9b8ce471a6234dc6c18ca7272a369c5d990faa02f15347238cfb08ce3c3c6058c15183e3d8c8f792e11fd53d8e8488cfb08ce3c3c7b18ebd1ec25132723ccfb08ce3c3c78a86951eea391c7eb4fd5983630ec6988d371b06261c360854d20b9391e7788e471a6234dc8488cfb08ce3c3c75c8f611d7a3c5434a8fd51da6405c7b1938126e233ec2338f0f1e2a1a547ea8ed321223ae47b08ebd202e3d8c6648feb19be34c469b9381165238ac6ff8cf7030218bc69091f517d2) (ReplayFast.packedGroup 6 0x1a847eb8ee71f42459c75c8f611d7a17dc81492bd185e1fcc879939f15f6360a670cd3f08ce3c3c78a86951eea48849878c3918620d4c6908ce1123a40948888fa0a61f30c42718d3f08ce3c3c78a86951eea48846458d6723c6393498791dd19c224747eb8ee723d6459c75c8e8d1ec243749be8d3f08ce3c3c78a92211916359c8f1930f23ba24747738eb919c230c41a98d210e863dec7dc8cdb204a43446818f28a6fb3af491593db19ba336c7f08feb26fa50e46d5914126ea4082987d30f18620d4c9108d211a7e119c7878f150d2a3dd47eb8ee723d63ae47468f6126d634fc2338f0f1e2a1a547ba92211fae47ac7468ee71816337466d8fe11fd6166ca37536ba7b63af42fb902926d640943b794311fc13e069b581e7205150c660c938f28dd4f6e61883531a4248ac0c09024a8df51bc61e530f9a7e119c78792210b824f0ca3f8fb706863b9c7bd8fea986334fc2338f0f1e2a1a547ba922118623f5c8b353678af24d9ca27930ea6cf15e40bb922117364d9a618cd3f08ce3c3c78a86951eea488461893db1a7e119c7878f150d2a3dd4910943118723b747d091111c563b2a9edd1411fae47aaa18cc3128623a6c9ed8dbb1b4e3e047638cb91c9a34fc2338f0f201a34fc2338f0f24423064a378ec31d7a1d0c6218ceb24253b0e910946f1916359c8f18f611dd63ae49dd8ef123ba2bac9ca500d9fc24d948068ec29f03369c7268d3f08ce3c3c78a86951eea3bec8f6914122864a446bd91eb1de23e046458d6723c6035c708919323b93e067f58c171f014f6e61894311d3634fc2338f0f1e2a1a547ba922127b632e48a08fd723d54f6e9ed8bb51a7e119c7878f1524423bac7dc93651d7a4eb42fb874322a205fc76390fe997331d463987570cc232e287fcfe11832484c9138dcf17313b1e3b788331d8d30c66d18c311c9a4df42e08401176a50c46d190ff1862376c61f83431bce496a6edcfb71bb6367c3648c7518e63dfc69f84671e1e322c6b391e3173a2e6c94c947f19b638a49038e49198a41d465c8bd501ae21d488191dd156a464c75e943a98633b74a188da3176a10048d38d3f08ce3c3c78a86951eea488461c8c31286234fc2338f0f2442389c91094391a7e119c7878f150d2a3dd461c8edd1b462ed42008d9f142e1b246458d6723c62f149b592bd1e3e47ac7468fe1266e39245de91dc978b375c2e08fb7178a379c4748bbe9c4f3af47b0944c986330c47d08e2522223b2a618cd3f08ce3c3c78a86951eea488461c8401187e17047758feb1d7a47bc88892bd1f6e379c4749240a6fb34fc2338f0f1e2a1a547ba92211dce3e849ed8feaa863488469f84671e1e3c5434a8f7528623a347eb91eaa7b72ed46d79221173637849ed8c1726fa30c42008e26a8633a6ca18935d179a368c91081811a4234fc2338f0f1e2a1a547ba8fe11936337434d903327e23f5ca268cfb01ae3e747188fb92336521460b930a979b488469f84671e1e3c5434a8f7522823f5c8f5535da86248840c08e9b1a7e119c7878f150d2a3dd40cd8ec71fc23a347eb91ea9d8f34fc2338f0f1e2a1a547ba922119363374819835519f550c69108181245634fc2338f0f1e2a1a547ba8c8b1ace478c2e094311fae3b9c8f58feb1bc250e460e91411d8e47749c7935d289e3da46c88bcd279645a47db4ec798ea31cc57589f71971389e8ea9116a82b48843118b7d176a36bc5cd817f282a2feaa18d22b1dba336ca198cdb19be3dfc9108d211a7e119c7878f150d2a3dd47d08fd7183247aca188e0b1c4e4c5c8a08c9d1d8e4e52a18d1eb19b651fc910920725c233148a094311f39466e69f84671e1e3c5434a8f7524423e846ff93169fb7308461d8a5311722ed46d7922117364a645f087a1101e2d1c0378fdb249a466c61693aea337466ca2591cd23a20cac7f7905d1b7e36dc4f0814922a222fc5f55193a442464ca378fe09a6f0c44a27cbb5173a2e6c94c935d289e2ac43118d371b4e3fe488580b1232e499a69bcd3722da1c34297905328424852a27d35d1bc22ed46d792211736513c90a92170a5e36ec88a8aef221244349268c089a6f05dc0979267a0a631c490a5115976a36bc9108b9d17364a648b6910324ce4452814c5c120523eda698d221103a4e1c7e292909c87377c04f811b20e533ee2988fd7257542468488cfb08ce3c3c78a86951eea390c69891411fae47aa698cd311a6e360c6958da1176e43ec45f8e492721390e6958e43214247c47f450a19a5642847218bc3277a33ec2338f0f176e386c7f593651de23f842af8f9c9c3736846988d371b062c5470d50a19a56390c5ea93bd212233ec2338f0f1e2a1a547ba8efb23da450c9d692b71fc23ee4850855f1fd1386e5568dd7182246fc80e8e1aa3e3424467d84671e1e3c546988d371b062f2c8f893ac9c8734ac5ea93bd19f6119c7878f150d2a3dd477d8e431d0a40fc67d84671a56390c5ea8f0f1e2a1a547ba8efb21224adc6d08d311a6e3d4c6c1503f83b63fa2721c9011fd234ac9de909119f6119c7878f150d2a3dd477d91ed1a6234dc6c18bcb2286057c7f04d2ba77a424467d84671e1e3c5434a8f751df647b46958ef11c86450c6bd8fe1207e424467d84671e1e3c5434a8f751df647b472191431a563f5c7788eb91ec243746988d371b064ab48108e471e3e)) (q (ReplayFast.packedGroup 6 0x2fcc61d9221173617045da8c6917f636446318d6718623cec2a68c1b1f12356c9994f899f123fb4a0a80971fbd2fee73f8de317f6484c9138dbb1b9e2e62634cd6718623cec7af854d18d237046db924123463e22920cd6718623cec2a68c1b18761a8c82e8b7d248131a66b38c311e763d7c2a68c1b187646a4351905d16fa2ed46b38c311e763d7c2a68c1b187635928a6d1dd0d82493482e80970d463fb48a68db71f1145366b38c311e76306c8d44d5b9ace30c479d8c1b1ab53d7e69f84671e1e3c5434a8f7524423e82894cd6718623cec61d87591bd644a2989c5c122e23edc8ce93c0a2e3359c6188f3b1a7e119c7878f150d2a3dd4910917118363e848b88d3f08ce3c3c78a86951eea48849898fd71b8d4c4e69f84671e1e3c5434a8f7524423f5c8b351719ace30c479d89e1187645c49898aaea2e345c48d48db71b823d7c8a68d6718623cec4f08c3b20ba412c5be8c69255e421a8b8d14d1ace30c479d89e118761a8c82e8b7d22e13d7e2e08d911cfe3d7c6f28de3235137967af85c11b2239fc6f2914d1ace30c479d89e118761a8c894821b20b946a65da8daf1ace30c479d8c3b24422e6c92e91a89ebf3d7c8118d3f08ce3c3c78a86951eea48847eb8dc69ebf34fc2338f0f1e2a1a547ba92211fae459a99dcd3f08ce3c3c78a86951eea3bec8f690d71fc24cec7af4dc79ace30c479d8c1f184234fc2338f0f1e2a4884a3e8fb9289951f684891eb1d1a3f849638d3f08ce3c3c9108c8b289a51f46e350238b82364473f90231a7e119c7878f150d2a3dd49108fa0a04737948a68d6718623cec8118d6718623cec60d8bf31bc630ec9108b9b142645540bf514d9ace30c479d85c122994b1e6b38c311e76170496391171f6e453636387b72299445e69f84671e1e3c5434a8f7524423f5c73b92c7249a359c6188f3b10aa052461d9221173a2e6c94c8daf176a17dc88b8c21239d445e6458d6723c64b1c926931523b9473e8e7806f222e3b246119104a39f473c8e891d520ca41346d58da311da42e2926cd6718623cec2e085c9083a45366c88e7ea58f34fc2338f0f24424b1c8a692c71ace30c479d924d183617048248c6b1f6e4a0c6279221181640a469f84671e1e3c5434a8f75224a43a47eb9166a29b3fac77350e9a63638dc6398c75257a1fcc7aa9471001a43a47c2ccc5240d44969108d3f08ce3c3c78a86951eea3e82824d24d0b82364473f8d6718623cec6108149187634fc2338f0f1e2a1a547ba92211916478c0f38deb209244943ac91dd1fae4c52601cd6718623cec6108c0b1a7e119c7878f150d2a3dd49109207198a3f5c95d91eb01ae300a926cd6718623cec42a8149187648845cd929920ba1c64557924d1f0a359c6188f3b1876052442a905d155e45342e08c6b1f6e359c6188f3b1876052442a905d271648846278d3f08ce3c3c78a86951eea322c8f18ea50b8231ac7db8d6718623cec61d814910aa41748d38d3f08ce3c3c78a86951eea476498d8f1f23d64b848a051d98b8231ac7db8d6718623cec61d814910aa41748d38e292442313c69291d906562e6c38c924d0d4640a45ce92991c924d548b68c23176e2bbc7fc8dc323513a968ee8ea526363e827c2cf851bc63fba9aace370e1a4b348298e671cd24d527f7cd6718623cec61d8daf176a3fba963cd6718623cec42a81491876394c60f91a720b945569639154a053359c6188f3b10aa052461d8c8b23c62e745cd92990b8239e481491dd233a3edc7fe8d911cfe4ed460f8dd920ba2abc35191d91afe46943718be322054ed669f84671916359c8f1902923ba4ed47878feb24423b9a814ce791ace30c479d8855029230ec69f84671e1e17048148c4f18d638cc6928fb7257e469ca00905d27122fdc5fe8c0b183e4ba49b294051bfe4c6c7f092bd193648b2814ce790b82364473f9029257e1d646b38c311e7630ec9878aaf1bd64552987cd6718623cec42a8149187634fc2338f0f1e2a488482e8c1f1f7251328d3cd6718623cec69f84671e1e48848d38c1f1fd63b9a8d3cb9b24421c649268aaf1ace30c479d8c3b1a7e119c7878daf176a3fbc6f08feb1dcd4e2e04b8fed0d46359c6188f3b176a17dc9c58dbb234d4ba66b38c311e7621540a48c3b1a7e119c7879221173647bc7f58daf176a307c82e871925d22aba814c1e7205130c669f84671e1e3c5434a8f752442322c6b391e30b8234846188353261e30e467091dd27b64f0c7db936728fe3e0463590351a963da2a3fd47f1a7e119c7878f150d2a3dd49108fd6a8ff4d9c9ed947f2786322c6b391e319c2477469f84671e1e3c5434a8f7524424c3c61c8c3115e20d4c69091eb22ce3a349be8f611f723af491590351f42352c6ff85991ed2360c77b938f1fc2326c9ef8e491daa513c5fb922ca6fb4884a26538fa71e3074a2753678b824f6c9e18fb728fe39e46458d6723c633848ee8d3f08ce3c3c0c0876f26ce06049ed93c31916359c8f18ce123ba34fc2338f0f1ec23af42fb9028a6cf4d8475c8fe11de24e3c6d7936727b64f0c6458d6723c633848ee85f720514d9e75e8eeb1bc2376460e9367242d4f6e8488c8b1ace478c67091dd1a7e119c7878f150d2a3dd4910930f187230c41a98d2127b64df46458d6723c633848ee930f1a7e119c78791111f0242ea9bed0252196) (ReplayFast.packedGroup 6 0x3dcc69991e2a1eb2f245e7926e9a8b42449908fab19ae0ad46a293211f5639dc87a8f5128f23f8484882b526423eac66b914b212239dc93782b5129a4c847d58cd71c9a2ed465b84011c32456477f8ed524a2401c7808fff1e41452e9409329257a1fcc7aa8edd229543d697f90911efa0ad44a68cd71c9a2ed42008e191daa3b741a9945e9a8b4a0499492bd0fe63d5476e914a9a8742447be8b0d2199452e1a9925121ee2bec8a554799ace42449408f15056a253466b9321050e3b5476e8bd917723cd47f1834128f13d468489171056a25349908fab19ae3b847788eb90d2a3dd477d926f1fc20a1c76a83f11dba3e5c7a88e792652401c6a18fb91a96353c6a48d4525da43d47698c8d1c3e42a27a8c94d056a335c34a8f751df649bc7f082871daa3d543f883f11f2e4c847d58ee11de23ae47a88b9d173631d463980d702be34f27a8cfb91ea23514716909122e230447ba8efb1dc23bc472492db27a64bfc769927d11b248549a08fc32106394494880311c0e42aa7a8c94d056a335c34a8f751df649bc7f082871daa3b741a993211f56350c57d876f2199327e76a8c8f206d350e8488ee11de23ae434a8fb91eea3ffc6a2cfd71dc14c866998d3928193dae8488d3f187e39e4a068d3906422f1c97f86c11ed637ac9904d4794a62eb46a38401187e30aa6a3cd3f1cf24a2486c8d3514a632cc8ac93011a66351c6a28d43193e3d4460c8c211d0636cc0d38ce525d6506c6b3919d17b234d452988b9259a1c3499e8e670f664a8478a8fe31e1e3cd40cd818105fe3adc78d89d911ce4c62950cfb9254244ac7e7541b9fae3b82672cd672122467464f8c19183a350c6a38d2f1a6639e469a8a53034e20fc97592811df62f648f68ce525224a5c9d6914111723eac7dc91eb1e5e3c5478f8e831e6a4b34386933d28363f8c0c082ff22ba18bc79891de9b6736cc8718cb299cb4b1c6d18ce4993f100469f8c9f1a6a294c5d68b9d173643ec6df8c3f1dde30ac8804c9fa442294c5d68be09f7f4ad469f4d359a7e2eb45778da71a6943668b8859b22d136ce8488c8b176a2f1c200928ea257327471890f1259e335c89590e2a1e338ac5178dff1bee32a4718893d21e242643c08db2a59f37fc93a512b976a357278ecd3923c535769108c21037a2f8269dce312486348469d528b9eca34fa801cf2f22273bfc741514ba12234848a590caa767308c9d94dc19a7e30fc3608c2b1b624ec46e08deb222549766598f751df64bba889cd3f26261b04889905d24ba17248015135995632a489a4c2b991630aa926d24d19ea478c733880506c24a2c69f8361100a399c67a91e31aba33546698cd71e763c747b08eeb26c24eb47458fe09abb0d844028a751cce33d48f187f11aba4af45da84011dba0d4ca2f912b1e763c747b092cf21b23f5a6aec80514ea399c67a8d5d1c5a37fc1b0880514ea399c67a8fbf193e490c9a78e131e3a3cec690945f22720d4c64d8edd23063be26aec65f28be3cec78e8f131da23d846ba936126594a2e69f8cf5251643742008d5d18623af4a3b9005252e3eac23392ad2041493684887f11b3233d4926829321ed493684887f11b3233d49e090f6a8cf34fc61b87e528cd37f671b82932101357669f8401269630c475e528b9a7e4a2c7b08fab275a119c6ae8bb526ed3c762008c311e394d3e8488e2d1bfe33d4841863f11b244fc719934e993f327c6fe8cab22693efe7898ed122694b3e6b38d3f08022ed461f8b9b06c2399c6d8928b1ec23eac9d68fdb08ce4d2c6d181db259e3bac6f78c111f7e36a48e24c319e6a36ac6184fdb9a7e4d849d68fc51fc13c7669f8c8b21ba3af472b8ff520423eac2334c319ace3c3c79a84671bde32cc6128f82a25734fc8f591411b4643ea6c1c3f31a7d4c4e4c38d3ea33b2a5c69f4d6785da34fa645c4fb1a7d3d7e07d8d3ea2e32c5469f54058ee634fa98dc1851a7d4b1e1378d3ea443207469fcd3f2442119c78792c7263650142e091711f6e3d7c69f84671e1e3c5434a8f752442322c6b38567233a3d547948d051fae459a98dcebd1ec251328cec5c122e23edca02919d1ebe4c6c6458d670fe24c4c7e1912b1b055016a028c8b1ace478c8ee8c311e763c746108fdb249a453461191a8a49b2ed4a028c8b1ace478c8ee924d18623cec3608c3b1a7e119c7878f150d2a3dd49108b9b25321fec35187612252400c82f80671e7a10042cf8aef229a3f6ca1d8fd722cd3c767af92c71a7e119c787943b1e3a4cec3c28ebca8773d7c9638d3f08ce3c3c2cc82871d7a50ec7f054059916359c8f191dd249a30c479d86c1187634fc2338f0f24422e6c2e09405176a378c73f8d911a6e322c6b391e323ba48845da940518623cec3608d3f08ce3c3c8d091a91bc2308c8a68be1257e3fac7734d378ff61a8c3b0905f00ce3cf4200859f15de45347ed8d37257e3fac7734de3a80a49346f191a92251328664f8ca121314afe7af8d3f08ce3c3c78a86951eea488495f8fd728f94afe69f84671e1e3c5434a8f7524423f5c8b354058b8245c47db8f5f263638b4605940523ea4afc7aa800d180550166b38c311e76307c7af8d3f08ce3c3c7f594051de2371a8a6cd3f08ce3c3c78a86951eea48847eb8ee09ebf359c6188f3b1876322c8f18f5f183615348a68d6718623cec7af854d1836))))) (q (q (q (ReplayFast.packedGroup 6 0x348481290cb0d422bec9cf913e9d4338a426189f51dae3c44750863f210534f65d68a311ebd4aa63ac92a8a65b0d046295361a6424d82768d32110c64022789d321200e069c05094111f55339620093b09a6337741a1931aa0af4c84517905726c30ad480452e391724c7a5d0d321039240225d1cc5f17462e842cc8fe30d2a3d8478784671eea3bec8f68287173a4b8c7f0936121ea3ee46598c111bae406493791bf155a40748014c5f98be2ed469890fa98bf16647f186951eea28bc5da90fb1b4645047eb91ea99173f8480c926ea85f47b45178b9d21f636ec6d18da725c650bc9484d318b323f8c34a8f751df647b45178b9d1b46369c9718e491a613af68f68a2f173a2ed487d8da31b4e4b8c7248d30a76737847dc93b29fb73f6c8488fb89d832df482e4d1b9a4206048e39024a52b1d0c8024c61a5023ffc0158efea7eb4c8480493c10c7e5032772c2b523e5359e11289532005424660890b71fc23f148488dbb1b4e2f8c94850b7a3da450c80c9341155a49ba848cbad21f54e2694b90f51f8a3f82796d26f1fc14b1e97592ed1b19390e9638e429f7b4b1c7de4dcda2e2373269fcf2d1a7d4c4e98993889b2f45c46cb5069a2e241a25eed19d17b93ffe8488ffea59b46749664be5a33a2f928b4d17122d1437686e8d67216d447e88f8d3e97c745c45f15253a626494a910d2211dc93cae8b88f2aa8af4884a2b50dfa442437a5e5cbcb1a7d4c6e98d93f49b07360c6304c3da44230f2934d31324d14bb68b892eca36746cc69f5449a636512280ad01521b92f1e8488bc69b53359c6d45255a442495274cce991a7d311e8b88c46a0e345c48384db9a2e236e296ad19d25a9514e8b89452a6874d0c69f4eef9dde34fa5d2cba51a7d4ca68489328a7334e6469f5377a6ee34fa9e4cd6727912f666b38bd8a8ef51dc69f53b1a76234fa914d2291a7d31de63b8d3ea6574cac69f52b5a56a34fa969d31325a5395e72b8d3e9ecb3d9469f4f579eae34fa9c2d09127094d366b3934ca78b34fc2f88dd104de1dcc9e28db525294a9e84892a6a237446c69f542fa2e24884a174ba7974e34fa938d22124e1401e84890069d173a2c69f52dda5ba34fa702d0911c09410e9899042a66b45c499a5119a23234fa988d3111a7d51568489454a77748849dd5445a2e25112740d2211d01511e9109446988748846214c05980a34fa939d22124e53cde79b8d3e9f8b3f1469f4d799af234faa05d2c728154e1e91093869dbf488476f547ba2e251ea63dd22118f531e696393c4a4fb424493e50dba1b634fa616d171185a31e29a5d34b1a7d4de6989937899fb424467e4d6ba12235aa67cd09119f14ede8b893b6a6a745c49a952f9a5f234fa98fd221263d4a269448d3e9b27364c69f5351a6a234fa6c2cd851a7d3df68488f7ca0a348848284ce7a33a339a9a0d17126814e869d08d3e97eb2fd468d817905e23b02964d31b25913a1e8488e86a1f743ec69f52ada55a34fa91ed23d1a7d4ace9598d3ea5534aa469f5107a20e34fa810d02121b93b168b88ec4a03b45c480e4d41a122350287bd09121ed43e684890f8a27f424489f50f3a12243ca7d6d0911f5944f6848913ca38742448e14d01a12234027bbcf7721b93d8675e8f609e5f4244797528f99164a3a965d2c725953f069638fc0a243448469f4d5fa122357a7e5d2211f952f869108be0a0034c4c8004ff599163fd2731cd671cc531968ce8c64a1a7359c8695225a636489290cd1712431485e8b89216a42b45c490a5213a636484a852cd832149483e8b8920ea41b45c490650859916167aa02d40521093e0e6b38f82a0ef467483b5075a58e41d2839d2c720e541be8ce906ea0db4674836502b9ace40aa82fd31320bd4176989905ca0a746748294f5fa4424142827cf5f209d412e989904aa04f359c78a8fe31e6a409c6d583e722b2317c731516ba2e2505c8b553eba1ea4faa96dd313182a11844a9904aa53f10045da8c2aa913424469f8e771ffe3bfc01594889dd734fc5eb819b21f6368c6d392909a3b424468a8d1d22793bb67878d6908ce18f497f4d6fa48635ba96fcd3f1ec2477497f8f5108ce4cac96f51e99b46369c8f44c9f8b32327a631d31320ba318c77650ab9ace36f46dd8f82a75b2e9c69f4cefa44233ba86ed0dd1ec33d849b093ad1fc242ac775929f0eae4b6a94fd0ab1dd63d849b093ad1fc24a7c33092daa1573d849b093ad1fc242ac67291711e263b447b09361265a35d47248d3d27a63ba49d68fe1182642ac8e2920d1baa3f3c0df92db1bfe2bac6d98a53037a47748718cd71a761fcc75d4ce5a72a3ae477853ada75a3d8467284d70abe4a7a9d6ceeb01ae057c94f4ce599ca375c9d6824928c133968b88d3f1a7a30445da8e49241a40748e28da72686441c8ee86e32005505e848927d11923cea701c0171d4637fc79d8d211eda380ca0b4db3a442329c69e8f61176a3b947ce8eb91de132e666d8d21204a32e41a950ab974e34fa96dcd3f1a7a3d849d68f371d723bc269ecf61289948269048b8ca58734fc6f08c1f25853c0687191dca8c30d5494f5003a12251cc80191e2a1c7438c69c90911e7651847418f2ea38b27148e24e19a2e2483490a8dd91ea247741de862b24fd452e848900720493c768ee8f51a122357c7a890911abe315c78e93809ea3) (q (ReplayFast.packedGroup 6 0x35e48a08bb526ed399678784671cce159c3358e649af30d5412492ba99d3092467451199b4e364a9eccd47196e2f6499bd1591eb63cd2740d28d1e1e119c65985b9030228546b490e3262a30847408ee0a62b34d497f54859b663f82677cde719c950e6a1c91eb19de4504a4291dd262a47ac6779141287252148ee8f151d1a329c99b8fe127b2446298ad3951af24c52a42d48522ce47ac677914126963d842cc8da3251a50e46598f150d2a3a349738f9d2576046c7188c9d1c1a447c88c4e0d9fc215fc9ea8e0d1c1e372470f907308ce399c5a98123202a408447382ff15564234798915ca0e741cc2f88ee91da63ee480c8ee6a2333a2c7dc944c99df4a34a1c8cb308ce52146ff8f150d2a47ac7469167145e33bc8f58e8d266e3f8457592bb272a44645d38fea99df47749738f9d25760d547f0911f11723b9c7f58c1d1b9a33bc63d8e811da639045f68f611eee1e040df9215028e505c8738cd71a7550e68f594391c863c548f58e8d1e6e4cdca1c4f379fc23cdc7458fb92899390e8a08aeb13ee4aea88fcbb51a6a294c9718ee0a87350e488f52b3917230749598cef20062fb41de9214a873521497392bb1f3a2ed478a869523d63a34a1c948525ce4aec64e8e311f3a3c5434a91eb22ce0d548a08da326963d849ea8e1f1c5a3d4472185f11da63ba477392dd1f7150e67f088b914a64c7c7738feb1d164acc8a08df72872400c73383bd25994f562bf8cd5050e37fc9ea8c89190e47e43f983f11dba490c9b984e32272348c3c494511f594f562bf8cd5050e37fc81993d5171a0844679894d26e63402973cca7272a369c7248d92a23f521488f8feb25ce32646218f611dce4aec8b391eb1d1a3f845d68f9d27b23f0466b8d5d21c53f067158bad1bfe3f0469d90e3037a392498f4fc18fe63ed49524c43993247ac7468fe11f3a310c6098ee699334aec7ce91eb06aa450464c8cd522ce0a1c97f846726963d842bf8fc11912321c1978f7720c63b9c7188dff23d63a348b38d3b2486438c89c8c1520b21e249b68e6f1c5a4e7486f50638fe63b540e492a49f8333546ff93a91d52438c7a8840125694b9e8f592e71f82459c66a82871bfe326c9a58f6127e2418c9048d39270a25349524fc184924502973d1eb1d1a3f8488ccee7194e4e545d98da721f6304c7249118a23f52148f58e8d223e521478a869523d63a349738e6725fe119c8f58e8d1f8244a4810801325963cf47f08355272a37bc6d44fc19cce3f02973d2e71d2247ac7468ca7272a09249d68fe09d233e7495d8df728720d547f0511fa23e329c9ca8e91223e2f5c8f58e8d25a2399c88f82491f814b467f091b31e7a4b2a748d2e704924eb47f0511fa3d63a3495d911f1cce3a447338fc11e7a4b2a748cfe106aa3f0288fd2bb1f3a47ac746916725ce0d547f08f3d183a2eb47738c4324424d4c7b081bd1cf2438c67692a4a873459c5178e2b1b9a3b4c3c081bf213224f47aa91f923ee335c73790e31ace4c4a973cdff23d63a348b38daf17364a348a092e71bae4b74a1c8bb526963f8488f8f610f0a3354871857f0c5e3a442bf93a91a7632241b3908a9d234aec9f88e91002e323c96852dda3d6450496e90191f393cf624785191dc14b2e73392ff08ce44a481080131cc647ac7468d851dc24e541aa8fe1183a34fc7b090030eb614bc70c52e7a3d645044d492e69f8347ac8a08dd71b463f0497392caa25327fc0b492de995f1b049d2938798764172a42d485194e4e546d38bb321f622fc7249106a5bb47ac8a08ca7272a369c5d98bd71bae4b9c60891bf203a400aa42d1eb1d1a52147f08f9d25ba39249c352dd9f3a47ac74694851fc23c5496e8fb92899334601590029c0338046918cd09e3b400c8ee536d93964db482183c1274a3c7277ccc1526d9403e9908faaa0b3272c9b65485a90a0d5495d530ba82e49268ee8d6721c547be8718f3b23ba357c9448e86a90b3e748f58f150d2a3dd48a0948523de3fac80c8fa0a90b3c548f591411f3a52147dc9249289952166d18c172616521282dd05b1a5e416298cd3191d6e4d847898e59264240249a6ce2519b634849a68d211c4a37fc66d8cdf06a6197c8078edd23064c5c77c91f5193623346f9534da38a432c3f98d0d23e530c666d8cdf08961a8481283531d42385c98b4eb79d6e38a499592809d6f4c647898cdb264240245dc90f91a423adc733900f2196471468485ff1f85403e4fa8ed71d423c4471b8fc30c7e43da75bd319177243e499090091d6e51dc78f8f750d2a3c547898cdb1a42403c5dc932120121f9498c8f131dae3a8471d8e371e6a30c487b8dab269a4c02807d0cb204a471457d8625201e5032732d2ff27923cd2658ca6d10ea353294cd299196232bc73252999d0a46a66558ca91cc945365d88f5e9df33814a1951019e3e1a547ba4dbf883a400a8efc5bd274a4172895c7210d52504298cd321178e436c6e29466a23737ac88d4eb7a3d64d2c97091409f7f4c847d590071f7e2f1a950c1bd1ebd398e6d58e62a67b34fc9a593e8a8371a547ba8efa9cc7137473150bf923a348449a90f9217e3f0ca0685ff0a264e7a87cd321098640226fecf550fe23b749908dfd21f236648045461907e2314a064ebba6422f3c7d5927d28a536ce97f8a53175a304c7248f5e9f9f403c65651c58986) (ReplayFast.packedGroup 6 0x2f0c87c918497872f0c7ba86951e2a32441188d691cbe4c847fa8bc7176e4c847fa8bc71a423b5c33e865f1d6e2f0c7ba86951e2a32441188d69095a4bfc9908e8f21ee27bc982880517712ede86680e920113ade5e18f750d2a3c549568f3499232f0c6488eb725d63dd434a8f15176e32cc72c9027200636048558bb7230a409c8ac8e371b0232cc8018e5926423fd45e390f9214630345e18c911d6e4bac7ba86951e2a3c3c91a85ff0e26491a91ad4830e264e7c91a865f235a3d6480481e725464ffc6b48e67147e22d478d907717ba09ec188819f25224a5482750ab9e6a2a243148563215640ac632906f17ca2f041458c71022a483c6228c0117fe17f48428bab17a5409e72c902717863dd434a8f151cb24e6479a8bb718ae32b49908ff5178e461487c90a3181a20148048afb1b323b648975027a5ce4bfa72ccbb7201e2f0c6488eb725d649f46c08c57195a403c5e18c911d6e4bac93e92ff26423fd45e3918521f2428c6068cb31eea1a5472c8d6315f644bc4fa8f111b32399c8134d81a5fe2edc65991591ac630bc8c28e3726423fd45e390f92146303472c891d1b02144c96b93c122e6332c8db8ed7237a4a8c8978e5b1a1223f4a0790bea30b4cac9404cd1838e3342851d00f26423fd45e3932926564a025dbcbb50bee30fc6154ff599d22f0c6488eb725d6052461d885525fa318c82e822520063fd46594c9197864c846488c3f25d62edc5dc93212012335ca3090a31772518466b8e2d2642402452f8c911bfe396476e9183230a463495e92f71a0e3f342df8d0d1a2634446908e9d1ca2282a74ed0cb13ea091c7888e9d22ee420c7e18e131c6e4c5ca068c9b03420c4c818902f1be643141b0805f23fd428e1a990a3238a1fca5dbcbc70292215460f8c632236400c7fa8cb2a147335c52f92f71a1a428a86dcc3b183e049c82e4bc3a6422f0c5e394671b8a436a5e1cce9178651dc78f8cd726424024a308bb70fe63b741a991c4976f33a47788bc328c24c848048bb728ee3c7c66b9361269648ec5ce93191df647b486b92bd23ea3d9466b91f31a1a348495690db21963cd46d6865f13ea38ec788934e9ecb45044958feb1eca4a64a2391d6976f3f5c6744bc3a6564a028a0d1ed2072450c8a08bc321363ce27d5d3351b19409e40290269d8b254c7624c2d900a37f26f7cdab041a37bc7c14d07a3ea341c8fc50ed98e631d48765449949a512270ed1eb23d94ae65ea92b91c3a30b486b91ed1df624049754c2d985a3c3c233932117923eac70e8bd525722edc7438bf713ee3f9a5fbcaad27412ede5db8c2d1e1e119c9908bc91f563cbc6978e831c3a2f5495c8bf71a7e27dc7f34bb79b6238742898c2d1e1e119c6928c5721ae47b477d8f750d2a4c845e48fab176e39b45ea92b925862f1c7be8c2306a6197c7e68f17243a4f9c5dc92291fc633b48024c239c3a30b4787846726422f247d58f7d21ae47b477d8f750d2a2edc6118da72622517c6058eee9f8b4ab479a4d3f9bae2ab480e53119da24c447f14c2da1ae30b477d91ec985b3dd478a8694a6bf3c5434a8f751df647b270ed0d71c3a47b49af846725fe4c845e48fab24fa0a2c5778c2d1e414d7e86b91ed1df63dd434a8f0f1e29301e90b92151b7a36ec099900301ba441c60391209c3b435c70e92eb1eea1a5478a8f0f08ce4bfc5ea92b9179619847f34e1d9df647b27dfc4011e1e119c9908fbf196e2f6467792b522b23cd47378e1d178d324698c8bb8a3d747ac77d4c93992632449af4ca1994243948768c8d1bee4262746c9bf0c5e357c79d4f479e8e314a8d9d0f9264242043f885ff1dae471480452e1844e3cea778cef119d147ae9788f7499d333a497091ea9cc7004c73152bb9e6a3d828f5d1eb25762f5c8d991eb2576057c67451eba3d63a3469f91eb228210047e24d3f9a7e3f8267ccb3919f23cea966c11b259934fe06b8ce8a873477495a8f509b7f17246df4ce9880233a48f591411b462ed487d4ce999d250e2946c54d18363702a1cd4391e1e119c9468cb31a7e4bfc6bc91671fc647ac7468fe1262a36cc77092b31f7251329bccc3b0d824de269fc401176a34fc57593949a7f369c87d5167a3d63a348b38fe104920d5495d5167a51a50e47878467181a459c5da928b1a7e0aac77093951e6a2f847188c0b183a306460992eb193a2ee47d08e3b02d24b3c8784d79a87247ac7468d791fc2459c7878467264240241a0928d196647ac2008fc52282066c88f8f510d9638bc3ad913323d610047e28e81228144ce97f9315272a37dc62984e306ce3c148998e93213232fc5918f1b1dea51d479a8a5727913a0657589f72575447e88f916723d610047e2914103360d049468f0f08ce32cc9908f431d023c447a1916703360d049468cb3120a3e747a886cb26ae36646564e81a5fe4c546d98ee111723a0470693d91ea1447e4fa826522ce47ac2008fc52282066c1a0928d1e1e119c65993211f56379c95a8ce521c639bc88f907301ce351c7be8b0d1a862bec6a0851315d6431c66392ba9a8f3c3c233932122ce4a3497f8db3196e2f646a39336a0e7379c6728e6f18a5447e7878467120a27fc97f8bd91e693836365875b21153e762008de7256a33948718e6f161a422a973cc3f1bd61d6489052cda64232dc04f900314b64b326bcc40123d6))) (q (ReplayFast.packedGroup 6 0x337c6ff932123ce3a4c8c68cd3257a3f2c712912b17a24bfc658927919be37fc9909243226a325489c8dcb1c6e06848ac92a9178e40941a9918920fd479e3f091e7240e2f1c9028dbf25ce45627c1cbc726f235366df92e720053f2e7e592791ca23a4c8c68cd32256337c6ff9321182a2f1c73e8d4d1de64d348044d4da642394460a8bc718262f4497f912b19a63894749918d257a32c493c91f519be37fc7f091e7248644d464a91391dfa35346e58e371c76068434a940d22b24024a318f150eb2399c7c18f349f974bfc6698e251d26463495e8e5123ea3fd45949331173a3f8c34a8f75265e3bec86b9299176230f47e5883723ad39f664d876f262e39f28f3cadf0cbe4d146f94bd1a5fe44ac6698e251d26463495e8cb11ca247d47fa932117a24fac77d8f750d2a3f8c97a878523ce4fac77d8f750d2a3c5497f93210d82294c7768bc71fc24e4c6e88ebea3cf479c6098c151fc22f1c75f8dd12689479e5e792b91792479c81c91a9176228c482851a99fc246a475f4dd1a26a197a658d3030fc23aaa93cce511d26463466992bd1fea4c846928d21178e305493c8e51264234845e38c151d2646346698d25257a32c47128e93231a334c8f99321201216fc6898d25281a1e24519912b1fea3dd46c686951ba23c547f18c911e6239948444c918fe24bc46488e3b0cd62f7a648ce491cce324479a4cb19df64fac82591591bd64aa40ed92fea4f349e49908d21178e24040ed8e4919623f845d892a0a4f34bfc6ae915917922f3c9f58efb1eea1a547f192f524f135766f592a8a0972e748f690d7209539466748e93231a389466991f5257a3fd49908fd71e423dd45ce91ed0d2a435c7f192f50f0a450494c8bb11ca234845e38d5d184206f48eb87171ebd39466748e93231a334c95e8f211fea3f5c7ba86951fc64bd48a08e251e2a47cc8958dff1ca22e0c7888e6525e139469f58e4b2256337c9038e511c9233149028cad22b229349d08d8d23ae37442f88c791b6a5012902cd2f1c6e325448885ff240a2c948414c95a26a32549369136a31b4c8452f90089d274a046f393211d262f1c4f08ce49d273a4c6928d2f264240247128cd322564d8492891f31d9616fc68690cb06a63dfc8c68fcd240a481a749d32120123894669912b19be37fca068e9317c22f1c690936115f6432c1a9865f1dba49b464a8ecb231d3a4e617940d264240247128cd32256337c6ff8be1178e34849b08afb21960d4c32f8edd2306462498b8e931a7632546b790611a0e3b2c2258c9b1f9a463c6528f03119a41fc22c8df297c34a046f389e119c937f62b38dfca0974a640de8bb11ebe2f8482552f1a64240247e190810c7e38dca065423a642402446c94231bde4bc2a11cce91eea3c7c2008b9b18361534a118bb51b813a6674c87b724a530966128c291b56004c8694d0b955a475a866cff518be43ec6d191409f072e246d28f829a1f4c8480491c7174a34840c09463281a38dc68781810fe217fc76b8f31250e433468590889a1f3f0c6878d09219a197c4fa928725c946ce5d2932119ae38b48048d2123664d140c094631c6e3b5c87b4fab9f564baa978cf3525e13cae0938f2aa4af3cd47b59158984f23249694f6b844a4e62825c71723ad2e965ff92ff19d24c84a308bc71cf230ec3608ba520ba305460f8db32096403c6b592eb1fad2ffe6d9829306425032895cdb31ad644ac8074ba599d24c84a308bc71b6630d45d28bff182a307c7b586a925d63f5a5d2cce9264251845e38e7925ce1b0461d8db320be2e94613900f196635ac80192eb08c23f5a5d2ce79264251845e386c11876417c9738db11bc22e945da904b258632cc80184611b72495c6334c27a64251845e386c11cf2309c6128e4920a5521e75c8ef0a5734ae4a434fd9a5723f62825cbb51b664c84a308bc708024a3c7b586c105264bfa795cc3b183e3cac86d904b043631bc74c90029b674a049909461178e27846774f1398761b0482e5461a8c24a047898e791b664bac6ec8bf11822392490b5279a4f240e484dd09b23cd2fc67908ce91b663dd434a8bf125fe39e478992eb21b239dc65b932127d643d47f09009245251e47c84db399d23f5c6748cb71df643d49f58c4d17e23c4c7fa8db31fc24c6c78f8ba328224d846ff8cdd196e4fac7198d250ede326c9f79275190e14c476a8f8f1a761fcaa08d4111a964d8466e8e73264234843b78c9b206a380c1a98ead1dba321c76a531b9bba0d0c98d4c919b4a41d2966d2cd1796475a838cce920e248949758f1e996f33a46599321201e4ca49408bf125fe32dc8018f131922428c674900f26424ca49408bf125fe32dc77f8c911ffe3f5c7ba86951cf243647898cb320063df48ac8d251c6640245e192cd179635148eb4bc39fea3f8c76891ed1786335c6ff818123092f0e8a091431785428e6238e49276d32467788ce91e26403c994928119664c845f892ff196e400c7be91591a4a38cc7fa8eb925d63ee47eb8fe31da206049128f1f1bfe335c8048c91214646165948ef30fe63b742718353206a342c6b79036a14747b497f9141228636cc5e1d4791fc1324665992ff259a2f2c8eb8db31a8948966ee8c0f068648927becefb1e4241c49754bf197e23df48074ff5a6423fd45e38c91095a4bfc5e18bf121452f0e9908ff5178e) (q (ReplayFast.packedGroup 6 0x2e847f186951eea3bec9908eb520ae335c9b0946124ba517c4fa8f111fea2e847b08e2d25e220149568f34a0af2f8c82b8bb50802433493b900897c73bc47498eb91fea2e847f18fb92502376460886951eea3bec9f5900f18c252245f191d69d6b33a47fa8ba11fc61a547ba8fd6974349749908ba1174a3ad46688dfd2502278486d8b7d25693ad65e38cd728be3ad466891b31bfa4a045e48ba1264247d484d8e091c1e3c849f58cb31e562f2479093eb185e33446fe9281174a2e8492e8dff1a42517c96b8e7d06a6456401590689e572f1c4f08f2a99a333a45e48e9325d63f5a8d9cce90f0a16646fe928117922e945d0925d1d264c848d98bc719ae517c1a98fd71e424bac9f5906919a232ca8d9cce91bfa4a045e48e9313c24ad45be90db25d63f5a6fecce917922e9492e8a1517423a4c9908e2d0ace37f48d992f120122f1c3f88fd71e42341479892eb2116307c594878520952f2692e8a1517423a4c9908ba5179238b42b38dfd25e240243f880071a0a3cc49798df12312422c5948785215d2f265d0932125022f246a68bc713c233ba825d04b2281422e8fb8d1321152f267498bc9201e4a04659903918264c849348bc719ae2e845d2925d28be27d477993e71caa51a461a92811bce4c846599269178e3df49cc84dd055237ba7beccd7174a4974a2f83531db63f647e68b9d1a4232cc7498dff200645647be8e33228239f418f92991a3e36a474c54699e6a0bfc7cd4e559de2403c9f392811bce30fc9908cb324d22f1c66b8ba1174a4974a2f89f51d2631dc91e8e55117e3e6c79a8feb18c23ffc8908efe98273bc49408f151fd61a546088c611bb22f8ca448f751df6475a74cc61f23ad3e6e50a84590c363e6a934cc3b13c249a474c9002a0734c8484d8cd7178e2784677509b8b322e84990909a97934a045d093211792166481c909a97934a045d08e9326424fac77d92eb17924bd466b8bc713c24ad45be90daa1373b544a69008a0734c8466b8bc713c233ba5e4d3eb1df62f3c5e490391eea1a5478a8e9325d64a0484d925d142a2e8499082ff08b2186c6098f9b2011304e99089f5182639245e381272681426e79a831f1b0d40e681c946921354b1e9758c61258d37f65d0925d1c5a37f2609d46126893f4e73c9345282d49767788ce925fe3a4c6ff8eb91fea4c845d2925d1fa6304c97f925d1fa63a4c93c92eb25fe49747e992790d8230ec73988c9183e357482e8c351b72232460f92d31ce24c84749925d20123fd47ba86951fc63c546be8e2d0d822e949bc8fab208632cc2df88d91ad24b544ef8e6722fe07c49784db99e424d3465990031b7235b4145859b1e59304e5e38d2119ae304c66b925d1fa62e947498dff1fea4c847ba92eb0d2a3f8c9a283530cbe3b7469d92f51fb2339c7908fab1c3e4f3c2df900898273bec7eb8d4d18263bc48f690d7173a335c7fa9335193e47b486b8cd7174a4d1467393f906a5327e7f186951da6387c76593bb2531304e7dc8fe3268a060497a865f13ea3d0c6098ecb193e38246b74c13a3da435c5ce92992282304c5298d3c9a9b335c6908ba51bfe4c843f98edd24860d4c8659025034244e48048e3315f644fa673cce72642478c93e8ba5173a4b9c9f3900319da4a648a08c1d0b36375c80e4ce7996610049c4534d976a4a3a93ccce925fe3bec7eb916ba90a4de4659525d9d264c849b0918d1afa2f1a7e9cef119d23f4c66a8ba51d2637fc75c8ff526424cc492e8ef119d23f4c9988cd51d263ae47fa8e731afa38b495e91f50f0a3f8c34a8fb91eea3bec7eb916b228149765e38d2124c639f41a98e091c623b2c8fa8fcd0f0a3f8c34a8fb91eea497477d8fd723c64504a0f927d268135f667486c11af93f4e6748cd5174a3a4c99087f31dba0d4c7e98ef11d263ae47fa93211cde4d845d08e0524f13f4e72f92631fa62f1c7168d7c9fa733a476e835319aa2e9474993211cbe498c5e38c3b1fa633a49908ba519aa3b741a99263178e397c7aa87f11fea4bc4733934d1c92339a9a6ccb326f23f5c7ba86951e2a39947f14d7d98763f4a93ccbc71fc64a0436090db1f713f4e94093a513c2417486d8c1525d63f5a72fcba52642397c3608fd3178d3a4e6ff932119be44ac6698e251d26463493c87f31eaa490c3f88e491afa326c0ed913925fe349469092f1178e357473386c119ce45626bed12b1c4a334c93c8f55001a481c6628e491dba0d4c3f8813b0fe63a4c8c693211afa4bfc9a69345178e4bc43608d5d1cce1d6c673907f22b232fc692921ca69b33a46698e251d26463493c8d7d25fe44ac7fa93211fc61a547ba8efb1fae52146599379178e4d348045485a1ea52129bcd3791a9935f6674912b1eaa00349038cc51c923b741a98ff5264237f4616945f10ea3d847f18bc71e6a1a546c28f751dfa35f477d8fd71fc23ce45d881bd263d49e6749918d1c4a334c8958cdf1bfe3fd499092bd23e647d493c8cb11ca2076c902800d170646e478892f106c2159c6f95205a40e29b490290f7264246e479892751be6068459685672112344c80450f78fe243dc6aa90831f8638ec733856720123d849268f351cc63a1a728d2791ca23a4c8c68cd32256337c6ff932125fe2f446598fcb1cfa3e0a7e5cfcb17a232cc97f912b19a63894749918d257a32c493c91f523e6) (ReplayFast.packedGroup 6 0x33a475c9281244a3f5a6f4ceb9250237a4612900f19663ffc6309399260139b68f690d7173a3ae494093eb2532403c6308d969b0f33a45d08d871f223ae491492809b0f33a47338ed103023ae49408ba11b0e3ae49408ba11cda48a48024e6d99d230fc7368ed11d7236cc9408ba1244a3c7c7ba86951e2a2ed4200928927d65214615869b1ff60cbc7764d87a5fe241422c8dc91966361c79a8f150d2a3dd46988f1e9b934c848f18dc9256e3ae49408de70686360c852900318ba100491e52b799d24c848f18eb917423c7c8028f750d2a3c5479a92b725d63ffc63093991dfd4ade99091e31b92240443a92b71b4a3ef26e4cce91a423ae46d99281174237246ec8dd31bba377c78f900522824bac6c68cdb22963e7c76b86bb10ea3e3a944cce917423ae494092251e3e3dd434a8f15251232cc7df907120053ae67788eb91fea4c8460391b925fe471c7dc92eb1fd63f8c6df8bc71a1e19ac79a85631cce37ba6dfcce917423c7c60d854d0d8230ec7898dbf253e32ca8e3cff5238e3f8c34a8f7523724bfc99090f919d230fc7eb93790d824a7c65950f9978e43e46748ef1264240247fa91c71fc61a547ba8fd717423c7c714912b1a42336c6188fcf238a4e7c1a9940d1efe51249034fcf99d2336c6908ff5238e3f8c34a8f751fae3bec714912b23721f84312865f240e409493190cb290a355c7e751c7a25646e497f9321238e4dec68d865f251e2f1c64bcd210302325a68dd37b23724bfc9908d1b23124a3c5e34d1ba38e4dec714912b23724bfc9908d1b2642471c80492f10cd6399c89591b925fe2e8431f940d1a4a48747348c3128462f1a68dd0831e224a3c5e38cdb13ea346a947d3790d8232cc5da8401251d4dee978912b26424dec9788ce923724bfc5d08b9b176a1004732928d1e2a44029bdcbc71a4206049bd90091d4246267148cdb22564bc4690818126f60d4c7bf9207198a462432f875b238e337c8dc8e171cfa34ec83f52f1a38e38a489591b925fe4c8497887f10bfe3cc48048bff18a60d0479093eb1a1e2f1c6ae91591a4a38dc90e92870d42423a790d321238e44ac71492f120121fc47988bff18a6277c5d08efb200a3c847ba86951e2a35a48dc93211a1e3bb45e3854d1df12ffe5d0932117fe40146878c37178d2ffe8e3912b1c524bc43f88ed723724bfc9908bff19b21a6c68d93eb178e39246598dbf1cbe44646ae91d722b2400c692919d26a92ffe5ff91b92642343c8b58bc697ff33a45d093211a1e2f1c61b8f90a2d745ac97f51b999d24c848dc8ce9180e2e845ff8f1f25d644ac95d8e291fea3dd434a8fe3238e4bc43f88ed719b6346a8dccbc7180e2e845ff8f1f25d638a489592bb1fea3dd434a8fe3238e4bc40ed87f11e6246e48e490091e2a401443a8a6d1c9224048768e851bea308462989df1ad202dc8a65463973a314c1a089df253235a47248ede97ff3bc495d8c071d723fd49908bff1fc63ee47149009186e2f1c69090f9123a518c66d901128192ffe8e392bb264240245ff8c37178e348485f4c378802306c2a68c37176a359295dcff5255a4aea7cfcd2119b624747cf4c07980e3fd497e92ad25754bf6603932125fa2f1c87c8d2128c2402485fd0bf27ea342476b912ea57720142b392ba980f3fd46038efb1eea1a547f18f1526424bf45e38e651a1d301e97f932125fa2f1c87c94611fea301c6e2927d0fee403c5e793b121ea3374931940313ea4a5c7888da320ea4c8497e8bc719ba518487c926313ea3c4432f927d201e330c9778d3b197e382c70b939f2012420c31f9348a0eb3fec34d907528163d847338f0f1f863c6c29c9008a1eb4bfc6e2927d201e43d43fb8fe1183a30f26e2d2ff1b8a4bfc5e78ebb1ada32cc9a692e7200537169d88e4919d22e8490b8c1718223e429d8cce926424bf45e38ff51742375478f8f750d2a3f8c6eb934325221d6c6874c07a5fe4fac8078cb324fa301c9d893eb201e49f465991ed21ae2e7499092fd178e43e45e5828b15de45046c993511c5e37146dd929925f2486466e876f2006456463890111cce41b29d8d1d71ada4d349739002a69b33a45d093b71f21301e9f5900f24fa32cc6088ebb23ae0a2c6034d67a032342c9a04eb58a323ad297ecbb525fa359c6598401269a104c9d88dc521f54bf66748c3b1ca62e8497e8c351b7a37547c89361135e1c6c04c905f269a4484230933ea6c333a45d08c351ca64bf49b08ce9174237547c890051bae36ec4e283ad1b62086c36081bd220e4bfc84b9290a6c3392490a4c3599d2394c5d092fd1c92485a6d8cce91b6230ec7298ba125fa417482f854d186a30cc6378f91269a275c65992c3200602648904ba199d23fd45d08fe30d2a3dd47eb936127cd3d167a290eca6c33bc49909361178e3a4c75c8ff517423f8c7dc8f6124ba2e942009009256a317c4a692811c5a46348fb8f55185a4f049268f351ed63a1a9f3d3e7231a2f8a9f3cef127ce3d547fa8ba11fc61a547498eb91f724c849b08bc71eea3bec9f58cb31ace4bb47698e1f1ec249745d28be3185a4f0492b53e79de23fd45d08fe30d2a3a4c75c8fb926424d845e38f751df64fac6598d6725da3b4c8078c1f23da435c5ce8be327ce16fc97b8cd525322ec40de92211ebe3ad624791d6a6c3335c9b0946124ba517c1a98edd1fea)))) (q (q (ReplayFast.packedGroup 6 0x4f2481051ed9c3a35947f591ed1fc23a2c9d68d7aa8b73ca479d92db28e537e6a4181691bf2516c0034c8fa50a26fc2cc927d191e34141a08ced1dba138c62985672491323e4df85991c5a44f495287f306ce159c8fb8c8f18a53e3e78a86951eea3bec7c78e85283a3d549e98c589e634bb47aa8c5998b23b4a9a4cd331a724d248f18567210238ec9569020a74f254c9d34ed78fe217fc76b8f31268a3f4c7b74bb39dba43ca7a3c59928320d047a34f6f985e3cec8f18953044a159c50a94731ede44f2717ca2f0b2238ba69fcf3b1ec230ec42a8c1f18c64174962c22524fd47a696d8deb24fd4a2e9a5928b1af547b66088f150d2a3dd477d91ed23d2450c9628d3f176646fc93f4e619e2a1a547ba8f1ea74f0894a394e2f9c5e1d6c4df93a69ee7372c7308f729acb35949bb914105923f646b2937722823c5434a8f750cc23bec94c8e4924e5303e60792131b7a3392819cf150d2a3dd47eb5377976a4dda81bd2851e754dde2009376a2df326c6ff87850afe341c3f983f11dba3a8c6b7916f09c6005c81b91fb206532be60a8cae997326fc65c4e1d9e1e38729afcf0f26bd47ae78791eb25894a665ce92989de33bc47879362a6ff3c3c9bf53659e1e4d927f5cf0f1fd63bc2810cff520413fce5ce8ff29e2b3c3c78a4f1f9e3e33a27bbcff51eed3d867878f609da73b4c7784fd79fae33a25cdcb9b173a440a74ccefb1d3249ce6748fd71df649ca65ccdff0f0a326c2bf8ea923ea1fcc1f88edd1ade30bc9b9916f09c640dc89e91fb93be47ea64bcf0f19d23c5434a8f751e3d33d679d92851ac13a6638b8e98a3c74a948ee8cf523c549d66998d39270145067878f150d2a45047ba8efa9acb3c3c6b28e6f24ea43ec64b8f0f1aca49d45da90fb1cde3c5434a8cb91e1e49847378c2f28ee1004619854d1ec23c3c5da93771c52393478a86951eea387477d8eeb1b523aac714800d0fc22e0c798901b235e3c4475c90811f86314c67a8d391c0e239c6468c8f1ef21aec7914eab9d56336c79d9285265a38a471b532d9ac20d9c9964cb99abe3dd477d91ed28ee10042a68cb8992f3e3c76b8c971e1e3fd487691c91e2a1a549978bb51cde38a4a3b840118663d849bb8da9210238ec9569020992f357ca3b854d1ec2325c79d52619e1e33a478a869524c14a167978d39250a3a0a6d4cff51cce1d6c3358da91af538de89e8eb90fe242047e18e370c7e44fa75ccce9185e44f41a08e291e623ae4629800718fe460467f86bb174143ee2a692a699733d849bb8f3b030232e46bd8da721f5520e71d94829d7342047e18e371c7244fc31f91c2a4eb3c3c6748f150d2a49d47fa8f0f1aca39bc66f8eb91bfe334c7128ecb0fe63d5476e8fe309c639e495390431eee35bc97081491ec149d67ba8fd6a5c316640a385b9206d35be3c48d6e9acb3c3c6748f150d2a49846b292e0a4c33dd47eb4d65981e2ed42008c3f1ac92e8646c807f215136a66d4902099b34b147f052e199be4b8464d8cd9174237fc712828702be3e3c7aa926124ea341c8f09224a5c333a47878bb51e2a1a5475c92e11cf24a9c7ba931318763bec7eb8fe1182a4b1482e8da70436392488352e19e1e3c5434a8f7519d23f8c77d8fd725c233a47fa8fd71df6305482c8f77250233a47878fd71df638946698f85001a1f847aa943328aa33a47c2800d203e3d543f0884f1fae3bec7128cd31bfe337c68b8d1926e610040d08ebd218a323c8fc5455a8aa38147b08d5f0bee3ca475e8d06a5033a147249272a5c330bc67284011bd63af47128cd31eaa50cc68391c31a664b849429472a5c34b847b952259a2a470a5d0cce91e1e3c5434a8f751e3d3f8e0068f8f1f0b38946698f849d733c3c6748f150d2a3dd478f4f0f9e1e3fd62338ce91fea3ae47f186951eea2e849128f1e9d733ae49409321184a2f1c4f08cee984b2e84612900517ae403c6748bd71742309478f8f750d2a3c5499090091b0e3b440c08d211d7236cc641836701ce3c2481290cf1f22336c57d92eb281a37a4a388e3d1e69320e64182ff1f89403e9f58edb201e0d4c6238f2e97af33a45eb8ba1184a401478f8d871da23ae4977900f1e5e311c1a989f51e123c1474d8f431f2239b466e8cb305920e4c9638c53192638846504cb399d239b464d8c2517423e445eb900525de403c7978c471dae3e3c6598f1f1eea1a5478a8ed103023ae49409141259a4bfc84482ff1b9139b66748c2517423e445eb900525de403c7978c471dae3e3c78f8e6d25d6460c536928925fd460e6748c2517423e445eb900525de403c7978c471dae3e3c4fa8f4306a6460c78f8f750d2a3c548f690d7264240246c38ed11bea518a844cce91e5e311c4fa8f430cbe2e846128f1f1eea1a5478a93212012361c76881811a423ae494090891f36277c79a913117120c7c6d28e69260d311e6748c252642402476881811a423ae46d99281174240948678cdb15f6311c7414bd799d22e8461290051e3e3b440c08d211d7236cc9408bd71f2252246748c2517423e4478f8f750d2a3c5480293212012361c76881811a423ae46d98341176a10047758c5301ce3c2481290cf19b6337457d92eb281a3ffc6f4900f1e6a3d6c9c45489a7d63f348eb900f06a652248128cdb25d537266e4831f1e6948c63899230984b3ae49149280a44b) (q (ReplayFast.packedGroup 6 0x438a779cb291de6341c67a4fe399a635947f18cef1eaa39bca194cf999f247748f1900721c53cbe8898f2ea2df07248b74f5f982a3f645da81bd1ebd35968198f151aca521c7dc8cc52766305c5da8eef182e37549648b191c924832662cd65198a31cc75a8f15290e3ee473c8d6720653ad678a8d6518e6521c7dc8cc51cf23f6478a86951eea3bec8198eb526a64eb48eb821b26a1359e78a86951eea3bec6b391411822392436e9217242a4d4c6dd813323ae4ac46c98f1c98e7331473c8d651e2a1a546398c75183a38b47ba8feb1f6e33541438fd725da3b4c70f81bf23f21fcc7aa8ea3226e0d7400b85310abe416a7dbcd651c5a3fac93a8f150d2a3dd47db8d5f1ea231d46398e791fae304497691ed1da638ac51781bf0f023fdc3f983f1226e3e5c8bd8f3b1a924e047418a3b0266477490a93430b3647ac7f04d499a92353c8544ff7945e38ac75891f719ae39bc7fb8f3b1ec230ec42a905c9c5b31d46398e791e2a1a547168feb1eea35ec66a82871fae4bb476981bf23f21fcc1f88ea3226e005c6178531087a3ab4660917b206d35ee7f58e791e2a1a547ba8e1d1df63f5c9768ed3216e28bc3c08d7b1e2a1a549768ed3037e30447168ba723ee0fc48bd8f8e9af735ec67e932921c647749a191eb27763f826bdcf3b126a478c9a191eb27763f828bdd0431eee30ec608884f22f6051c7b08855029241725d3cc3b1cde26fc82e88551ec142de85b8fe1174e3a2c6bd4c1d9e2a1a547ba8f1ea0b73ab482d4cc59aca3c546629487192e3ee460e8d0b1e2a3594a438fb927424a149f58e6f137e297c1138f611ac23cbc60f8c3b10aa417463193a6a7d740cc78a869527423dd477d8cd51aca521c7dc93eb1e2a1a547ba8efb19aa37fc64d93311e5e375c97a93411d8a4e9a998d14126621fcc7aa8ea324861fc4a4190211ed63a1c71993e0a7d74fac8a093311eaa3b743f883530dba520c8108e491b0a475c9a9926324fa3c02685cd5f24ea342c7378f6d1fee34fa685cf150d2a3dd477d8d5f192e33546858f3b274a3b741a99262a74b325c998914127d640ca685cf150d2a3dd477d8d5f183e342c8a08e490dba38648f193a525a631bc6ae927e9a17307c6eb8d0b203a4b1490b4d0b9352342a9f5d2f527d54e9e1129112a7433c546b294871f724e8473789bf14be089c7b08f291e7621549d38c1f270d4e8681993a11df63c5434a8f74a743335478a8d65290e3ee49d092f522824cc43f99303283e1b748f153a1a742304477e92f71a6634e49d3947322e24ac49a991d6a2e345c49dc52f79e2a1a549e98ed31c5a33546ff92f70fe63d5498187f11c7244f446c90831c2638ec65c90211cae3d8297bcf150d2a4f4c7698cd525ee16fc79453a19e76498c1a98edd26624fac8a04c27983e309a9f5d3eb1822375c80c9341203a475c9d08bcb1cf6456c35752f5a032342a60ecf151aca3314a438fb9192e3f6460e92f51abe49d47d88e6f1eda3cec61d81bd2626318c9624fb19e2a1a5497a8f751abe35946628c971f9a40ca77ec13312a6485297accc5192e4bd48194fd99fb23c5434a8fe11dfa2ea47d852f59fb23c546b294871f721a5497a89bf1ec2388c7ba8efaa5eb38b47ec8f15290e3ee434a92f5250a3dd477d92991de2388c9d68f61037a294c61792ab19ae4d141a9865f1dba44f42df91f2a5573bec6b090e323ba159c95587f11be2507493952f59e2a1a547ba8fcd9fb23c54a438fb91df64a647118f61275a06f479d8cd7268a0d4c76e8fcd25ea3a648a053ad976248849d691d69c474a641558bb124424eb48eb4e39a60638e46918e23192a38cc89f4ef19e2a521c7dc869525323b4c7788dcd23ad331678a8695198a399c6b28f150d2a3b548f48e2d19aa0a1c7548f61185e3fac9f8928519823b2c6838e6f238631dc672911b2042372c7438d2524614fc66088c3f1d523d8471693f11cde297c113911b28b54fc666a8c7518e63b2c3f98edd226e0d4c931855f1e76478c0a488c91e2547a678a86951eea3c7a76acd5f1eea49d478f8feb182230fc794894d1daa39bc15a8ce523d23cea76acc3f050e335463a8c731daa1fcc76e8ea3226e0d4c00b926327e2157c79d8f6125be05248ef4cc59eea3f5a660cc7518e63c5434a87f307e244dc89e8f971c92330466293d317423b4a754ccd51c5a3aa44df85311e8a3b2a733cd651e2a1a547338f150d2a506461f8c2f1aca39847f5928b1e2a1a546b28feb1eea3bec2008c2f1cc238b42cc89bf1fb64a1464792ed21223b4c3ad81bf1e8e2ecc8fb4fdb9aca39847168feb0b3226fc7c78f150d2a3f6c4df85991c5a1fc476b8f309fb73f6c3ad8d05137e16647168e2f26923cc449e4d059e8e3ca27edcd651fd6398478a89bf0d2a3dd477d84011c5a3f6c76b93491e52341467687f31dba505c2718f6ea5173d849458e6f14be089c63b8ce5223640846e5945b1d0e4a1469287131f5a48da945cbb51c3a4a2c2008f150d2a3dd477d942f1c5a3e3c2c88df9255a4082a0ccf751fad399e6af8f7524ea3c7c7eb8feb23da30fc7948e671ec2506473782b522363cec96d927ea833357c93a8f291cce3d8471594190fe63b741a98f7302923cec66b8d2124a2432c57d93809ee731dc672911b1ee64082733c4011c5607246768f471e76399c48289ff2872) (ReplayFast.packedGroup 5 0x5246f5900128e63cbc7944cf599ea34ec11390f2a1cb3dd47eb4edb9e2a1a547ba8f1ea26b44d476d8d7521ca46c456f80750fe6214c64b93ed1c4a334c5fa8c9d1c0243bc68388bb1466392406b8757205e37cc9e78e4b0b7e344c68690c51eee40cc6548edf1fe64dfc95c8fe70d2a4f1476953ed9aca4d949f652719aca3c5434a932f1c92035c3ab927127d1348e6b28e311c4a334c6ff8c9d1a463ed43f992431ade44e45198fdc9a4735946918c9d1ac610049b992b517b221d48ee537399a64dcc93a913d137e43ce3f994329a2b4cac93ad2751abe3ca2700cd651c6232746698e0121de34548794d239aca38c464e8dff19a6348c01794330fe6490c89c53739c6237fc93a9373137e1fcc95e4ca7994e35925eacbd51ac932a66548d649c6338c46b24cab995635966b292291aca337c64b8dff1ca6335490b8e79024e149c01581c719b2478ca398f3b1eda3ca46908edd265639f47b08e090f0a341a90bd2171ca6337c6b39032a42f325c6b28cdf242e39e4093802b038e3364a398f3b19da3ca290bccdf1e2a1a5490b8f751fad394e64b8d6519be394c78a86951b2e3f6473c802b038e3364a398f291eda33b48198f751f9933b6676932b1ec13f6666f8fd91b2e325c66f8d651cee3c5434a932b1ec243647ba8e1d1df63f5c7ff90b71c564e5a86cd0d91aca33bc7378401192e4cac62f8cdf1e2a1a549768ed31eea4d7c70f8efb216e3e3c9a189f723c5365e66f8d651b2e337c7ec8c9719be359478a86951bce438c67a8f751c3a3bec9958cef26863d8473791dd1fae42dc71589051e8d365e0938cd91e753f666cb8fd899b300ac0e38f2ea1b33c5434a8f751fad4d0e6b2934321b2336290bcc111aca376472492169dbb247469087f31dba0d4c651945f21a2340c89e4d979aca3c5434a8d971eea3bea66fccdf2065379e6b28de713c2339266fcc971fd6359466f8cd31c4a4cac7b08fe31cf233e43c28c9b182a4f548038d0722de4c0c3f950078f0a38946698cf5200e18bc279911d1e5247d468b945c99f33f8c73c8d651e2a1a545da8c1519f22f647ec8a5325c63dd477d8d3523ad2f669958f6119a6337c6ff8cef17b239bc810943305fe1fcc76e924306a630bc99c8fdc985f30bc67a913d1a3a060468b9034982b30fc4f092b5182a3b027f1cd6526563d847128cd319be37fc7f18cb11d32076c8b792a5195e33d4690862f1cf932be73b89e1195d3a667128cd31fc632c46b2932b1ec239dc78a8695176a3f647ba8efb1d3245047798fe31c923d7a779cef31dba0d4c9a28a6d23de2fa47ad8a5325c640847ab91d697d34a948ee81c917d2))) (q (q (ReplayFast.packedGroup 4 0x39bc9898fff1c0a06ba7ffcca71ffe34bc8f74df79aca329c3c08df72132392463d91691ec21d6c6af4daf9e2a1a547ba8efb1fae3a2c5ea8ca7176a36bc78a86951eea3f5c6088efb19ae3cec96191431aca2bac98551439d62478c8a18c2724de275c7f0859b24293ac65758d6499af35946538f150d2a3dd47eb8dff19ae34ec3f98eb1037e3b4c72493d2a8372f5478a941b23ad4ae66558ca71aea32a41558bb124424ae47118f15283532a6654937f1fe61a5499790d6a88f2bac6b2530ba616329a9a9cca71c924c2c9a95143994e478c79d88c928a53a2e5ea8ca71e2a1a549978e8b22864a44a238fe09d17329c5ea8e8b191537866f08ca7994e3fac6b2875728ee359471480d717aa359478a8695176a4cbc9308f751df648a49bb8f5122864a4492a887523b951dea3b8f609c5335947148e7724c24ab48108dfb155638ec17f866b213a05048e490811cde303a73bce77254e39dc60d8e791ad61e4487d8f1323c5329e6538d651c6232a465591351e2a1a5476d90e51fd6334c7128d231ec234544a6932b269649c2995d32b1aca334c78a8695265e39dc52f92a72866035c65d87570fe63d5499e87f1204238ec9a7532ba65635946ff8d3b0fe63b92995cf3b2656357a68acd651a463d846698dff1a2a33d461f885528ce) (ReplayFast.packedGroup 3 0x6f45be821b1d1a39e4a4190dc9e3f3c5434a8f1f1c6235946538bd51d160d5478a8695193a3dd477d8fd71bfe335487192ed1aca37fc74584d726154bb69768ed31c3e4f5426b8f6123ba4d2ca2992909e3f3dd478f4cd59aca329c6ff8f150d2a3dd47eb8e8b050e335464e90431aca135c9855043a5da410c7698f771c3e06fc19787a91fa137fe6b28ca71e2a1a547ba8fd71d160a1c66a8dff275234ec64387f323f2392470f93d31da53a2e78a86951eea3bec7eb8e8b194e2f546d792851e2a1a547ba8fd718223bec7158a2f19ae3ac46b28aeb26153ac69768ed3037e3ac49a9926f1fc237dc49e8f5523ee)) (q (ReplayFast.packedGroup 2 0x329c78a86951eea3bec724947b180a49bc948835515d63f849dd91e2982f3c7c60b8ca69bab3c7c6ea8ca697e72fcc78fcca71aca3c7c819941b203245041aa8d651956329c78f9033283640648a09447192e27145e78c1125e61fc46ba8ca925722ec428c9445029e48847b0921528ae38646de8dbb1bb2) (ReplayFast.packedGroup 1 0xd651e2a1a547ba8fd69acb35946ea8bd5182e2fcc6f08ca71e3e2ed46268e49276e51ec9068f2f173631046048b19259135965ea8d651e3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040060000000000000460000020040400000400000120 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040060000000000000460000020040400000400000120 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [5,8,34,58,66,77,101,102,106,161,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
