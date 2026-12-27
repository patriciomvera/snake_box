import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 99513654517813)) (leaf 138003407855771)) (.fork (.fork (leaf 4506083) (leaf 68727732084829)) (leaf 5218380))) (.fork (.fork (.fork (leaf 58384713) (leaf 55531042054213)) (leaf 69823350956063)) (.fork (leaf 70926889607261) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 53614971)) (leaf 68726792233005)) (.fork (.fork (leaf 51407077454) (leaf 141303419248833)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4227369)) (leaf 931005867666333555936184696888)) (.fork (leaf 68727597867061) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 467671458581)) (leaf 69826572574767)) (.fork (.fork (leaf 53565813) (leaf 53762445)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 4538837) (leaf 1143928535577249675704961974350)) (leaf 46843117578)) (.fork (leaf 31339638497305) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 136904298930391)) (leaf 464718308107)) (.fork (.fork (leaf 96214716899367) (leaf 47832447000599)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 96211495673871)) (leaf 841863303177095435342177665044)) (.fork (leaf 583) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4473299)) (leaf 52883652708)) (.fork (.fork (leaf 35738356211743) (leaf 86322064891931)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53332690001999)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57729796874249) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 132506252353741)) (leaf 4407703)) (.fork (.fork (leaf 62125695672361) (leaf 85218258296859)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 56367819) (leaf 141304224686305)) (leaf 103915996995637)) (.fork (leaf 11545476112387) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1143923699357457876775989264462)) (leaf 24740152582149)) (.fork (.fork (leaf 4374801) (leaf 4374849)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 140202833862863)) (leaf 436126442177)) (.fork (leaf 4325697) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 16084238292916330507)) (leaf 55253571)) (.fork (leaf 4440475) (leaf 53746059))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 34636696870927)) (leaf 26939175854089)) (.fork (leaf 58384761) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 54893079)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4407791) (leaf 4260209)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 95110776004621)) (leaf 58006419)) (.fork (leaf 53330676293663) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4342045)) (leaf 58186665)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 54499815)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 454113813233)) (leaf 55958169)) (.fork (leaf 138004481728715) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 62129722662957)) (leaf 54532587)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4465183)) (leaf 4243739))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4522453)) (leaf 121510330736837)) (.fork (leaf 4522497) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4456951)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 136905641205941) (leaf 841863304062557166928214392852)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 30239724216359)) (leaf 599)) (.fork (leaf 48856629288) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 69825498701903)) (leaf 123710025162959)) (.fork (.fork (leaf 69827243728991) (leaf 58039191)) (leaf 4407803))) (.fork (.fork (.fork (leaf 54139323) (leaf 57072417)) (leaf 40134925950983)) (.fork (leaf 4235779) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440541)) (leaf 40134925950981)) (.fork (.fork (leaf 70927023349823) (leaf 473711993635)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 123709622460577)) (leaf 1109271653573455062324326301760)) (.fork (leaf 655) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66527500738633)) (leaf 114912724033613)) (.fork (.fork (leaf 123709085573265) (leaf 1158785629363652716749034913876)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 54696447) (leaf 4374835)) (leaf 4342043)) (.fork (leaf 1158785629363652716749034520660) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 861672761804897222335639683100)) (leaf 911196408632676376074215096368)) (.fork (leaf 137997233119323) (leaf 56711925))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4358443)) (leaf 473980461859)) (.fork (leaf 4555201) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4407707)) (leaf 4432411)) (.fork (.fork (leaf 40132468775) (leaf 5021876)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4391291) (leaf 58384753)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1079557465668652625655670014100) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 13745036271621)) (leaf 54303183)) (.fork (.fork (leaf 42334217707533) (leaf 87421711769627)) (leaf 4538755))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384671)) (leaf 105015105904687)) (.fork (leaf 123709622509721) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 26941189365801)) (leaf 4309265)) (.fork (.fork (leaf 57465681) (leaf 57629541)) (leaf 57269049))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 76424849481731)) (leaf 130304007577645)) (.fork (leaf 57613155) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 2698708711537573147103288501221146424141955106)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 4407779)) (leaf 4342113))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 136904835915945)) (leaf 4596271)) (.fork (leaf 56908557) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC true 27 8 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 128108474425541)) (leaf 4342029)) (.fork (.fork (leaf 4424109) (leaf 4366867)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 460020114175) (leaf 52642485)) (leaf 439079592649)) (.fork (leaf 443643552467) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1158785629216065251710269030484)) (leaf 4506061)) (.fork (.fork (leaf 461496689413) (leaf 657)) (leaf 5021748))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53332287299657)) (leaf 52231030431771)) (.fork (leaf 85214097530891) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 475188568873)) (leaf 139103053652125)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 137997098901595)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4292893) (leaf 123705863954585)) (leaf 469282267927)) (.fork (leaf 137997098901619) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 95118293082253)) (leaf 139103322218701)) (.fork (leaf 64328477483107) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 56875785)) (leaf 69823350956087)) (.fork (leaf 140204713140347) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 58384719)) (leaf 473846227747)) (.fork (.fork (leaf 136905372803241) (leaf 1064700371882249584611597336622)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4588003)) (leaf 69827243532351)) (.fork (leaf 141304358969569) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4292929)) (leaf 127008023044231)) (.fork (.fork (leaf 4358513) (leaf 7129)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53221707)) (leaf 53942691)) (.fork (leaf 931005867408065628105368862776) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 679)) (leaf 138004481663099)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 29139004465157)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4506097) (leaf 127008828350631)) (leaf 454248047345)) (.fork (leaf 4342091) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 131403384971407)) (leaf 4440531)) (.fork (leaf 68725718556701) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 577)) (leaf 53332287332425)) (.fork (leaf 141303419248849) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 432904823479)) (leaf 57449295)) (.fork (.fork (leaf 17043571204103) (leaf 66528037642313)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4522401) (leaf 56154801)) (leaf 955748349207967563039883952259)) (.fork (leaf 66527500738601) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53332555735117)) (leaf 99509627953173)) (.fork (.fork (leaf 44535388905489) (leaf 4227381)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4571543) (leaf 1242968575382764907675556167798)) (leaf 4391251)) (.fork (leaf 1030033819615609698666218127392) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1084492905179650891422031331382)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 130303739125805) (leaf 437468783299)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4489723) (leaf 87421577420827)) (leaf 461765157637)) (.fork (leaf 128108608643271) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 140203773255855)) (leaf 70926620958785)) (.fork (leaf 44) (leaf 4358465))) (.fork (.fork (.fork (leaf 4571585) (leaf 58384737)) (leaf 69827243728959)) (.fork (leaf 4506001) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1134023806189564056888371396682)) (leaf 105015105871919)) (.fork (.fork (leaf 134702591025205) (leaf 23641312026627)) (leaf 53582199))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4473337)) (leaf 87420906365063)) (.fork (leaf 99516339658901) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4555249)) (leaf 5014110)) (.fork (.fork (leaf 4473317) (leaf 51129505521691)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 55450203) (leaf 70926084087889)) (leaf 4407799)) (.fork (leaf 4506031) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 48933972287513)) (leaf 86322065793051)) (.fork (.fork (leaf 4424177) (leaf 69827109511223)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4489633)) (leaf 4276521)) (.fork (leaf 4588017) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 138004750229731)) (leaf 4391267)) (.fork (.fork (leaf 132506789404841) (leaf 4276581)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1124114240803434059977488121926)) (leaf 95115071070253)) (.fork (leaf 4522457) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 124808731320451)) (leaf 100615985488007)) (.fork (.fork (leaf 4424097) (leaf 26940249612297)) (leaf 4522465))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 139103322218709)) (leaf 35737953542169)) (.fork (leaf 4325729) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 72019286777859)) (leaf 53778831)) (.fork (.fork (leaf 4227457) (leaf 106115288703129)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 54352341) (leaf 136903762043093)) (leaf 99513654485013)) (.fork (leaf 53332287348809) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 136905775440055)) (leaf 615)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 54843921)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1138976170440675999679115264076)) (leaf 67627683438675)) (.fork (leaf 4358441) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 101717107974297)) (leaf 53332690001951)) (.fork (leaf 99515801968661) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 4374827) (leaf 112706183602251)) (leaf 871577492225609516479488393296)) (.fork (leaf 4555177) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4211027)) (leaf 35738356211759)) (.fork (.fork (leaf 4456959) (leaf 88521357615247)) (leaf 4227357))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 124807791796355)) (leaf 4440573)) (.fork (leaf 57105189) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 29139004497941)) (leaf 105015105904807)) (.fork (.fork (leaf 53205321) (leaf 4555255)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4407727) (leaf 625)) (leaf 653)) (.fork (leaf 35738356228129) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 460154348287)) (leaf 72019286728707)) (.fork (.fork (leaf 107211712913411) (leaf 120406926254107)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 53598585) (leaf 66528037642341)) (leaf 131407277777123)) (.fork (leaf 4432411) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 478275953455)) (leaf 98)) (.fork (.fork (leaf 57662313) (leaf 4473257)) (leaf 4235779))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 123708011454617)) (leaf 911196409186092209084383756336)) (.fork (leaf 123709085196433) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123709890863261)) (leaf 68727329169461)) (.fork (.fork (leaf 135805190037703) (leaf 4555261)) (leaf 4268551))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1163730740281207899548793618518)) (leaf 53332555767885)) (.fork (leaf 96214716899371) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 53385567)) (leaf 68725718556749)) (.fork (.fork (leaf 444985893593) (leaf 103916265447477)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4538831)) (leaf 55056939)) (.fork (leaf 53959077) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 455858856691)) (leaf 122606352326811)) (.fork (.fork (leaf 136905775554777) (leaf 135805726941411)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 58384681) (leaf 4243741)) (leaf 138004616012003)) (.fork (leaf 4424133) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 762606125262424593148619816980)) (leaf 105015105675311)) (.fork (leaf 1049843277800734667185862017064) (leaf 4276579))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1247920940039705221737177874552)) (leaf 4440493)) (.fork (leaf 55530505150469) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47782756376)) (leaf 85214231748619)) (.fork (.fork (leaf 109411004637315) (leaf 53025075)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 841863304062557166928214507588)) (leaf 136905775440087)) (.fork (leaf 139103322218653) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 68725987057749)) (leaf 53331750395977)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4260113)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4440571)) (leaf 85214231765019)) (.fork (leaf 18143888236565) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 70926084087873)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 132503030849709) (leaf 53332555702301)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1257824460501553204927940493436)) (leaf 1158785629363639204299945443412)) (.fork (leaf 132503030833297) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 931005867666333557035696324664)) (leaf 137997233119347)) (.fork (.fork (leaf 55528894341157) (leaf 95115071037483)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 649)) (leaf 4571537)) (.fork (leaf 4424129) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 452637237995)) (leaf 635)) (.fork (.fork (leaf 96210421899303) (leaf 443777786579)) (leaf 58384669))) (.fork (.fork (.fork (leaf 673) (leaf 911196409186092210183895384112)) (leaf 4530727)) (.fork (leaf 136905775308983) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 135805324288227)) (leaf 123705863938193)) (.fork (.fork (leaf 124802288099427) (leaf 53975463)) (leaf 53002939))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 673482905652448238364382052364)) (leaf 56892171)) (.fork (leaf 132506789388457) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4465183)) (leaf 434515632827)) (.fork (.fork (leaf 54663675) (leaf 58384705)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4227393) (leaf 97318390276241)) (leaf 141304224555201)) (.fork (leaf 130303739076653) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1030033819615609698665949691936)) (leaf 52822711)) (.fork (leaf 127008828317795) (leaf 4555265))) (.fork (.fork (.fork (leaf 122) (leaf 46734412161093)) (leaf 140204444672231)) (.fork (leaf 4243835) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4243797)) (leaf 4424149)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 141304358904033)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 467537224469) (leaf 55237185)) (leaf 4407783)) (.fork (leaf 4407767) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 54712833)) (leaf 54494462076)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1262776220732490710621275799678)) (leaf 172))) (.fork (.fork (.fork (leaf 4325659) (leaf 67627817787491)) (leaf 134705544077493)) (.fork (leaf 100617059360903) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 96216999387271)) (leaf 4424165)) (.fork (.fork (leaf 120407060602907) (leaf 4309347)) (leaf 4506063))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1084509830141125496230477217846)) (leaf 135802505322675)) (.fork (leaf 464449839883) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 70927023743041)) (leaf 124808194449539)) (.fork (leaf 34636696870935) (leaf 43085619283))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 141303956119769)) (leaf 85218258313243)) (.fork (leaf 4497955) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 911196409186092210184164016176)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 31339772813353) (leaf 643)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4424189) (leaf 35738356146207)) (leaf 45631544647683)) (.fork (leaf 1005271995260933923337441165334) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141303956250849)) (leaf 132507192058031)) (.fork (.fork (leaf 58203051) (leaf 109410601984131)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 43756789853) (leaf 58219437)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 42951385169)) (leaf 141304358772929)) (.fork (.fork (leaf 4292909) (leaf 1228113899115955198962762645616)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 46574649350)) (leaf 4358463)) (.fork (leaf 631) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 466060649233)) (leaf 4260193)) (.fork (leaf 95115071037453) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 49796268086) (leaf 97318390292525)) (leaf 455590388467)) (.fork (leaf 4325725) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4505987)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4538769) (leaf 117110136348821)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 154) (leaf 451026428647)) (leaf 123710025179297)) (.fork (leaf 50601672770) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 1138976170883411369896697168012)) (leaf 139100905971885)) (.fork (.fork (leaf 47834058006599) (leaf 99517815234611)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4588005) (leaf 4325753)) (leaf 62128917192777)) (.fork (leaf 1228113899115946189564484649072) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 131404458745903)) (leaf 132507057627309)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4440525)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 140204444672215)) (leaf 4260161)) (.fork (leaf 439213826761) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4374811)) (leaf 46732801122309)) (.fork (.fork (leaf 4276505) (leaf 4489665)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 53926305) (leaf 70927023808609)) (leaf 139105067163771)) (.fork (leaf 101716972740661) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 70926889607277)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 44535523156041) (leaf 68726792429613)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 40266702889)) (leaf 639)) (.fork (leaf 56187573) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 137997233135739)) (leaf 645)) (.fork (.fork (leaf 123709622509781) (leaf 136904835899561)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 62126769446957)) (leaf 579)) (.fork (leaf 96218744217647) (leaf 4227453))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 62127843434569)) (leaf 4522421)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 125909316690019)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 438945358537)) (leaf 53330676293649)) (.fork (leaf 129207986053219) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 55974555)) (leaf 134702322458677)) (.fork (leaf 464852542219) (leaf 4424141))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4407755)) (leaf 136901614280857)) (.fork (leaf 130) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 132506252353681)) (leaf 665)) (.fork (.fork (leaf 57056031) (leaf 112707257475149)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 601) (leaf 4358523)) (leaf 4555181)) (.fork (leaf 911196409186092210184164016208) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 56695539)) (leaf 4301323)) (.fork (.fork (leaf 92918464454791) (leaf 931005867666333557036501762104)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 57285435) (leaf 42334217674757)) (leaf 101717107974313)) (.fork (leaf 105015642808479) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 48933703852041)) (leaf 141303956300021)) (.fork (.fork (leaf 4325683) (leaf 140203907735783)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 69827243663455)) (leaf 51944013910)) (.fork (leaf 136904298930329) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 127004935774343)) (leaf 58384717)) (.fork (.fork (leaf 106113677861009) (leaf 4555257)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4440523) (leaf 139104664461493)) (leaf 123709890928845)) (.fork (leaf 46734143692805) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4972590)) (leaf 437603017411)) (.fork (.fork (leaf 53017886822) (leaf 4268551)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4522495)) (leaf 106114751766673)) (.fork (leaf 4489725) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 92919001391241)) (leaf 4407731)) (.fork (.fork (leaf 113811198697607) (leaf 44535120011273)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 445120127705)) (leaf 42336097181701)) (.fork (leaf 112711552868493) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53689057392)) (leaf 4309361)) (.fork (.fork (leaf 4276601) (leaf 70927023824991)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4260137) (leaf 107212249784323)) (leaf 66527500640329)) (.fork (leaf 70927023825015) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 39058595863)) (leaf 57088803)) (.fork (leaf 1247920940039705221736103870584) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 137996964618331)) (leaf 74225826193411)) (.fork (leaf 4358501) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 141300197744801)) (leaf 70926889525345)) (.fork (.fork (leaf 138003407790235) (leaf 121510330736797)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 26)) (leaf 53331750412361)) (.fork (leaf 53332689936415) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 132504104607917)) (leaf 4407759)) (.fork (.fork (leaf 4571573) (leaf 56515293)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 435992208065) (leaf 72019286745091)) (leaf 70927023743073)) (.fork (leaf 76425118900227) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 136905775325399)) (leaf 80814775779332)) (.fork (.fork (leaf 22541129293831) (leaf 22541666164741)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4489645)) (leaf 4522491)) (.fork (leaf 22541129293829) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 123709085573325)) (leaf 4210987)) (.fork (.fork (leaf 53795217) (leaf 4456849)) (leaf 681))) (.fork (.fork (.fork (leaf 38790127635) (leaf 4571575)) (leaf 4555235)) (.fork (leaf 30238247673863) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 116008879808643)) (leaf 4391263)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 46173003905)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4227425) (leaf 35736342749209)) (leaf 1138976170883411369896697167948)) (.fork (leaf 1143928535577249675705230868558) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4391293)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 106115691372719) (leaf 33538661785629)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 461630923525)) (leaf 4571547)) (.fork (leaf 16079734143533146123) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4571565)) (leaf 4571527)) (.fork (.fork (leaf 4489697) (leaf 836910939368709853920291733522)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 22541666164743)) (leaf 4456879)) (.fork (leaf 58384693) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 441898509007)) (leaf 965653078595662189055595044870)) (.fork (leaf 48051224604) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 58384741) (leaf 64328745918563)) (leaf 53331750412365)) (.fork (leaf 95111849844781) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 226)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 53332287234073)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 85222151577731)) (leaf 62129454227497)) (.fork (leaf 35737416622125) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 127008962797667)) (leaf 62129453998121)) (.fork (.fork (leaf 469013799703) (leaf 53332287348761)) (leaf 58384727))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 130306155323469)) (leaf 53332689952847)) (.fork (leaf 62127843385361) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 34638307647519)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 130307497500845) (leaf 4571583)) (leaf 54335955))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 55630449)) (leaf 663578176264681548157429039108)) (.fork (leaf 120406926319643) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 48934106603545)) (leaf 70926889607285)) (.fork (leaf 1168683104938148213610415063128) (leaf 55777923))) (.fork (.fork (.fork (leaf 48453926946) (leaf 99509359386645)) (leaf 70926889394241)) (.fork (leaf 935920755438411884356153589818) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 53328528793617)) (leaf 106114751783085)) (.fork (.fork (leaf 42682916941) (leaf 4260167)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 45099130993)) (leaf 120407194820635)) (.fork (leaf 53823291506) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 70926620958809)) (leaf 52229017165851)) (.fork (.fork (leaf 100617059377319) (leaf 138003542139035)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 127005338443943)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 70925010329689)) (leaf 66526426767385)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 66528305913909)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4374829) (leaf 14844950634499)) (leaf 140200686117039)) (.fork (leaf 95117218521101) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 88521223397525)) (leaf 56171187)) (.fork (leaf 140204578660475) (leaf 4374825))) (.fork (.fork (.fork (leaf 4391269) (leaf 72018481422339)) (leaf 135805190037671)) (.fork (leaf 101716973494325) (leaf 22541666230281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140203907735759)) (leaf 48934106505241)) (.fork (.fork (leaf 4342109) (leaf 4440501)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 1049828770395719859609753681960)) (leaf 443509318355)) (.fork (leaf 14844279480323) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 123708011454623)) (leaf 96217938911367)) (.fork (.fork (leaf 453979579121) (leaf 132507057823917)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 141303956299993)) (leaf 58383297)) (.fork (leaf 141303956250817) (leaf 1267728283084220669928156954752))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 141304358969585)) (leaf 56531679)) (.fork (.fork (leaf 88521357598865) (leaf 123705863938201)) (leaf 4391281))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 57990033)) (leaf 58384685)) (.fork (leaf 88521223381137) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 4522393)) (leaf 129208120270947)) (.fork (.fork (leaf 4522423) (leaf 55531042086981)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 15971647750865510403)) (leaf 4325755)) (.fork (leaf 88521223397517) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 50467438656)) (leaf 455456154355)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 106115557138605)) (leaf 54680061))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 109411541508227)) (leaf 140202833862815)) (.fork (leaf 45636067449) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4555259)) (leaf 29140078370853)) (.fork (.fork (leaf 4210971) (leaf 871577492225609516479219892256)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4587983) (leaf 16084304263614980227)) (leaf 4596271)) (.fork (leaf 70927023611969) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4571553)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 7194383321030331514884) (leaf 737863646672391243276268879882)) (leaf 4342019))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4489713)) (leaf 822024830477183337389646970892)) (.fork (leaf 123709085556881) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 43891023967)) (leaf 40669405231)) (.fork (leaf 141300197695649) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4424185) (leaf 4522395)) (leaf 671)) (.fork (leaf 841863304062539150880236142612) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1247918824308831417896466317432)) (leaf 141302345244833)) (.fork (.fork (leaf 70926889525313) (leaf 12644987756547)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 52828443) (leaf 50064736314)) (leaf 4587989)) (.fork (leaf 66526426865689) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4211043)) (leaf 141304358985975)) (.fork (.fork (leaf 53330676293661) (leaf 127005338427527)) (leaf 4309291))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 92919001325703)) (leaf 111610833232003)) (.fork (leaf 132505178595533) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4292961)) (leaf 103915460059181)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 464584073995)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53286355050)) (leaf 87421443301511)) (.fork (leaf 4374813) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 7147429601283)) (leaf 95111849811981)) (.fork (leaf 40133852274697) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4538779) (leaf 40134926082057)) (leaf 112707257376845)) (.fork (leaf 55073325) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407687)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 55614063) (leaf 135804250415303)) (leaf 4506085))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 70926621089889)) (leaf 4456961)) (.fork (leaf 693292364427837485998026178580) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 67627683438643)) (leaf 569)) (.fork (.fork (leaf 4489679) (leaf 585)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 53331750395921)) (leaf 95111044505643)) (.fork (leaf 4211023) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 43433863553039)) (leaf 39033266823171)) (.fork (.fork (leaf 58384665) (leaf 118207768879239)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4211019)) (leaf 4473241)) (.fork (leaf 52212482138) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 708149458509379421723259224078)) (leaf 4588031)) (.fork (leaf 58384725) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4292987) (leaf 1049843277800703140339202981928)) (leaf 4473301)) (.fork (leaf 4473315) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 114909770817673)) (leaf 101716973658265)) (.fork (.fork (leaf 112706183635021) (leaf 35736342732825)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 452503003883) (leaf 139105067032699)) (leaf 4538785)) (.fork (leaf 53008689) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4407683)) (leaf 99517413531813)) (.fork (.fork (leaf 623) (leaf 1105924)) (leaf 4489627))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4358445)) (leaf 136905372803301)) (.fork (leaf 4260169) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 85218258280459)) (leaf 4424161)) (.fork (.fork (leaf 67626206978075) (leaf 99509896421429)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42817151055) (leaf 61027123585067)) (leaf 4358525)) (.fork (leaf 53332555767837) (leaf 4260175)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 53331750363153)) (leaf 48934106603603)) (.fork (.fork (leaf 4587981) (leaf 140204577906811)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4571523) (leaf 85221748859011)) (leaf 452368769771)) (.fork (leaf 4227429) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 134702322327605)) (leaf 35737953558581)) (.fork (.fork (leaf 4440533) (leaf 53331750412305)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 112705378295821)) (leaf 123705863954577)) (.fork (leaf 58022805) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 42280214599)) (leaf 57645927)) (.fork (.fork (leaf 42686259806) (leaf 1030033818471898054197563752480)) (leaf 4227441))) (.fork (.fork (.fork (leaf 476933612333) (leaf 2163392811492445440261135065858036871672676356)) (leaf 30238650343447)) (.fork (leaf 136901614297269) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 96210421899279)) (leaf 35736342732817)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141304224768237)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4563499) (leaf 67626072694811)) (leaf 752720740753933180650568089616)) (.fork (leaf 4588027) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 57809787)) (leaf 35736342749201)) (.fork (leaf 4292907) (leaf 4440451))) (.fork (.fork (.fork (leaf 4571561) (leaf 55040553)) (leaf 4456865)) (.fork (leaf 47830836371463) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 140204578791547)) (leaf 69827243729007)) (.fork (.fork (leaf 44964896879) (leaf 62125695688749)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 134702859460661)) (leaf 43432789811215)) (.fork (leaf 68727060930605) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4309289)) (leaf 136905372803303)) (.fork (.fork (leaf 141304224751841) (leaf 70926889590881)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 469148033815)) (leaf 1030033819615609697566438064160)) (.fork (leaf 58399683) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 54155709)) (leaf 55401045)) (.fork (.fork (leaf 56548065) (leaf 47380054034)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 66524279136309)) (leaf 629)) (.fork (leaf 29138736029701) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 85214097530899)) (leaf 98416693764227)) (.fork (leaf 140203907735727) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4563499)) (leaf 56138415)) (.fork (leaf 4424105) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 112706183602245)) (leaf 80823433846787)) (.fork (.fork (leaf 140202833862871) (leaf 66524279119897)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 443375084243)) (leaf 4407743)) (.fork (leaf 641) (leaf 88520954929289)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4260145)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 141304358985951) (leaf 56924943)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4407775) (leaf 53332287348821)) (leaf 250)) (.fork (leaf 861672762837928402911926845516) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66524816023605)) (leaf 35737416605737)) (.fork (.fork (leaf 4243837) (leaf 4571567)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4325757) (leaf 4538849)) (leaf 445254361817)) (.fork (leaf 437334549187) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 881482221023039860632889884708)) (leaf 45501833335)) (.fork (leaf 4522451) (leaf 58384695))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 97318389293101)) (leaf 1084509830362490931463398277174)) (.fork (leaf 593) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32a44948117107202544be8add0a81339e6718cdd19ce1664520860511d6036465d8a79052a02546628541162e30041754cc58dc21664520860501b223ac6624ce799ba338c475859901b22c6c5908ce585d62ff43494ce38dc233761208ce1916a0a545068cdf19c22b6456e8cdc99c3338418787b5116a0dfc14a8a5f012a2f642a04ce1822e13b44948ca915ae25f45e98bd50a82297c356837f0f69337e56d8adf19bb2a3c654897d19b720e44944cd99692299a66bc32f083212ba66ac5691081334e25283b502621f34548862701f627bc0878916999f12946048c03199d33464988649133e21046634ccf955a00dc33c8ccd8d262c5c1754ccb88da1502664c19309e61acc2b48cc78842315c1194cc58d2632ec6038a790a820a5404a4cc3852e01ca660ca09197932fe3548cbd8f96121265dccbb162e2c7c1758bff14bd32ee3498bfd180a0bac58c8a5e997312745d187e0996f2e945d48cb5893a32343f04cb386762e944ab8c8f093932c61198c5d12ad32be5188cad937a32ae54c839e99531c9c3104ca78cd616fa652c2bf0b7d328e3ed85be9943125c2df4c9f808216fa64eca6f0b7d326e38085be993309ec2df4c978b7e11640f64c958b7e0bec0f64c938b7e207c0f64c918b7e243c0f64c8f8b7e170c0f64c8d8b7e0fa40f64c8b8c2e1a72644c25b0d39321e3c7869c990b110c34e4c8380ce1a72640ca870d3931fe40d871d0b7d31f640d83910b7d31ee40d88c50b7d31e640d85750b7d31de4ac881a98eb17ec40d4c73846a206a638c049103531be53a881a98db1c2440d4c6b86f2206a634c8ad1035319e2aa881a98cb20a440d4c638ed2206a630c81b03be135262fc81b05da135262ec81b098e135262dc81b14c6135262cc81b06c6135262bc81b1136135262ac5bf0416040a629c5bf0802040a628c5bf003a040a627c5bf1576040a626c81b104a0f8a625c81b09ba0f8a624c81b02160f8a623c81b122a0f8a622ca270d39310e1a6869c9883222c34e4c3f8a661a7261ec1610d3930ee4b6869c9873184434e4c37849a1a7261ac7850d3930ce21d869c9863016c34e4c2f88361a72616c69d007e0be2615c69d06da0be2614c69d0a920be2613c69d02ee0be2612c69d04f20be2611c69d0f3e0be2610c69d08ae0be260fc69d13fa0be260ec4750205306e04e8102983328540814c178d62040a60ac75f0205304e1e38102982323ec0814c0f897e040a606c10314aa242a605c10306b6242a604c1030a76242a603c10312f2242a602c1030c32242a601c10304ba242a600c103088a242a5ffc10300d2242a5fec1031512242a5fdc10310560f8a5fcc10309be0f8a5fbc103021a0f8a5fac10312360f8a5f9c74b0d392fc61d9869c97df23a434e4bed87c6165c0814beb87c607040814be987c6273c0814be787c619dc0814be5924e0f8a5f1c20d07c52f8655e83e297bf1d741f14bdd87c625cc0004bdb87c609540004bd987c610fc0004bd787c6018c0004bd587c61c640004bd387c60e2c0004bd18a3207b25e7c14303d92f364a981ec979717e40f64bc9846207b25e3c41f03d92f1602181ec978729cc0f64bc18e0a07b25dfc37303d92ef604281ec977728040f64bb9860207b25dbc82303d92ed626d81ec976707b456785be976307b43b785be975f0f6c0f64bad83da27cc2df4bab83da0bc42df4ba983da13342df4ba783da29a42df4ba583da0da42df4ba383da228c2df4ba183da22dc26a4b9f83da159426a4b9d83da064426a4b9b83da267426a4b9989020be25cbc0ab05f12e5651182f897271b0c17c4b91863e0be25c7c85105f12e364f584d497171a4426a4b8985d213525c3c4d50c3e206a5c2c26509a92e0e26a82ad10352e060f6816312152dfe0f6896f12152df60f6861312152dee0f6824f12152de655582f896ef066417c4b7593460be25b9c64f05f12dc615082f896df1f0417c4b6d88fe0be25b5ca1f05f12da635e82f896cf0c6c17c4b6590920be25b1c2f901021a725b0c2f913fe1a725afc69f05f12d7617c82fd0d392d6e17c84d70d392d6617c81070d392d5e17c89110d392d5617c85c50d392d4e17c81f30d392d4617c83eb0d392d3e17c80090d392d3617c8acd0d392d2e17c85b70d392d2617c80fd0d392d1e25382f8968b16a44854b4383a2242a5a0c9e112152cfe345890a967b0b744854b3b8976242a59cc0ef12152cde3c5890a966b2a144854b338e36242a598c38d12152cbe48587c702052cb648580a902052cae4858a2102052ca6360890a964f242c4278102964b242c09281029647242c2ee81029643242c2068102963f242c0148102963b242c55081029637242c1d481029633242c46f8102962f242c2c68102962b242c29e80009627242c0b580009623242c4bd8000961f242c30e8000961b0be41bd869c9617061c17c4b0993260be2583c63b05f12c1614482f896071eb417c4b0188c20be257fc001011a242a57ec001140a242a57dc0010d4a242a57cc001060e242a57bc47700012bd6050800095e7285c0004af18d6a0002577c02100012bb639b800095d70e840004ae991ae0002573c00112920f8a572c0010be60f8a571c22700012b8600088a507c52b7e000898b07c52b76000862f07c52b6e000845507c52b66000807f07c52b5e00089fb07c5) (ReplayFast.packedGroup 6 0x1cac2448ce29cbb2a3c4be4cb1996612bc1248cb1067615a44208b83084231644ab4e5b9bc2141c3e68a910c4e03ec4f7810f0f5608dc2fe863909c220b41eb85b51022132444e817108a201dc0d2865b145a0ca401b874d094a29040aa8605197626646658a5f14f20a5471083029cb324e44714e579726180272ac5a703dd382e61a8bf118aa313c7054e5387ba259a728c52d02b1388e5f88e229c9f385c3044e0b8dfa181c70581e09c9b359c0f44e4b8556392648b81fd105a240a720ce4115ae25f42768ce70a0e1f34548862701f627bc08789169c8f2ec422d4e45925a2d541894e439ad2316c1e6876306aa294444785f51aba2f9c5f58c2e99d73374675874d14be30143494bdf8b7a2f7c17a4e41995224a408b8ce70a0e1f34548862701f627bc08789169c7f37d452f4e3d948216642838e3b8f9a245c548810f0c4e27bc07d4e3995b22b5c48b810f13de03ec3138a910f9a141c6738d0509da190c4be8e378d5a38d65e985409c6718143f582ea9c630ad4717ca910c4e03ec4f78e2d821e245a70fc85d0526198c5f88d69075a1bf470f81e89c03380456a4e1f87ca387c0f04e2b9c32259a714c9df0fdd337e6c6890699972b846658cde9c4f3534188884d089932ee1da870d0866181452087eb0e9a32ea712c663120d388e37e81e09c432f5c5ed8cc49c3f277c1014e1d97e2322c27483671105386e6e1813514fa1a341404e1987ba2b5270bc86d148538560ac852d0c49384e3b58e118812122a707c601197938364ef83f09c17290c4368aca9c13169c2e64e078dfa220a702c8331979380e436822e9c030f7400b4dff95aa37f61ee8ac299e32f745ed8a5f15c22c7c66f854119e211b465d89990e9a37e43864dfb94f2297a67bcb1716321a4c52f874d19ed37e652086049bef33742cc850703b537d653c829499c7076c49f81c319c537ce62d8c5f1be31084119899f023932ce4ab8c8f192632cc6f187e117462ea46f74cb38ea6144415e8665065e10646594def893a0cec6558ded865e10626f5cde30fc1335662d8c5f19a937a615e832f083212bc21c860d1492255c5588c8f1bcf1444332849c9bcb08dc06888e312721f245458a570b5a192467e84f307921304223865709f61d043f1814b0605378e54c8734995732ac0d74cad995a03026f0c8eb19c5337606c8cdc99c3258c6704ddf8e4e26ba65ec2af1979377605b8a2a9bb71b2c1934dd990b213fa6ebc12d127537562f3821e9ba7104c0194dd195521d1a6e7c3b111cd37362ca81bc9b97273433a4dc985921f9a6e3c4a301ad371651e86dc9b870cfc43e4dc18a46053a6dfc42d00a136f61be88ae9b77157c0c44db9932a18f26dbc28f0f5d36d6232808e9b67044c4914db18ba208226d7c3ff003136b655b87589b570f044794da98b46072a6d3c9d90d09369625b80e69b4716746604da1838a33026cfc9d31981367633d8cc09b370b446604d998fea33026cbc7270f49365666084830d39364e66080b30d3931166228cc09b23178c6604d8f843633026c6c40f1981362e0178cc09b132a946604d878e8633026c2c3af1981360e4728cc09b03164c6604d7f837633026bec309198135ee660882f197d35e666084e3197d35de660891f197d35d66608205197d35ce66083fb197d35c66608ab5197d35be6608755197d35b666083bd197d35ae66085a1197d35a666087d50d39359e660848f0d393596393808a9ac7280c6604d618d4233026afc30519813576393853907c5356e3be8cbe9ab310d465f4d5780aa32fa6aaca7b197d354e3878cbe9aa30e0465f4d4f997e00d417c4b7996f232fa6a6ccbf0e920be26a5ca3f197d352636f8cbe9a8f0d0465f4d4590fe32fa6a1c525197d35060a88cbe9a7f257c65f4d3d8c0632fa69dc23d197d34e62178cbe9a6f33043ad8cbe9a6b33041e18cbe9a6723d465f4d31997e16946604d2f997e07346604d2d997e276c6604d2b997e1a1c6604d29997e20046604d27998212e465f4d25997e03a46604d23997e293c6604d21997e2a0c6604d1f997e0b3417c4d1d997e1fb417c4b47968e32fa68dccbf05ca330268cc4c3197d345e07a8cbe9a2b296465f4d138de632fa688c35f197d343e44a8cbe99a7334c0aa4d0d90ea0c0a685c3dd0aed32be6578cab153200f42f8832f06760af40d78735196d34264268cbf16f22dd46614cf1876a2f745ed8bd719d61fac52f860515c2337c3868cf10a8134166718cdd0b3223ac52080d90c0a29e465d4d0798c2255c37885ad19fa317c62d860d095e341c6558a99195e317c15e81af19f21cd41bb8cb709820cec1e485f109e60b540ae8d049a0f0cbc01e841905aa0cec0ae8b8319ab108466a82329a0b15a41194cfd9262317c67e4d0385921f9c6248c4d1269340614d823299ff24c467ec99f046533e66558a9917562e9c15e81af0e6a32d267dccdd164a2c8c58e8cfb16462c7467582eb17fa300467c869299f7297c5ff8c0505d61a4c3a680d899f333143a6829519ef290467ac60514f133ce6548929151e2c9c5928071089625f42a08a5f107210cc678c99908d933be5568b23163a129433c803719c933b657a826e99d733741da80d90fd61d34302869314f2301c14a8cc499d3192430684af1706106419d4cc5941a331456b8ad912fa150404a84ec998b)) (q (ReplayFast.packedGroup 6 0xc0a7a8c6f1088e195c27d87410fc6325457283030296076c31c8e410f5617f406888e312721f245458a5706ee33ec7a889169ed337046248c4b06553d9e5d38bab19693cfe6d98f3e9c0f32147034f6595f22bf45af4efd974a0cec5d88ba30fc232646f18631057a0d541978229083230bc3fc8efc9ec72c6c5908ce502621f34548862701f627bc08789169ec3014c2b0818b199610cc52f4e29985e220c71485129ebf192427983c901e6097c0d08323005a19cc4ad88750fc60c0c3a08cfd09f616b432b86f1088d3d766f289911c82076a7adc11709da24a44be8ad719513d665c18eaf9d5e3d5e66b8dea996f32dc76b4f558f7211227a9c5fd050d33e62888b7b16fe2e9c5d58cf9196a1b4417b80cb1aaa07c27a8c82d06523d3e2da8e779cee196a658c49d0fc223546584ce5876a29043f5874d19c93b162cc8de119ba339266accd51d8a33f27a6cb910816046a7a5c639046e034447189390f922a2c52b83771bdb2eb467c8ded06753d2611b863899eb2f5c72081da99ef30346058c0918060ed465d8cf713320bac66587eb19ea297a7a3c0791a52233265ccc95192232ae15e8cab1bc632e2736c10f1cd93d1673089169e8714b41fc4f4199ba166428381da9e7f22cc66f4cc396f236e45b38d4509f2330a79ec4d11aea27d279dcdb91a9a2cec5a286229e6b36e46a68f349e73375c64282df014e29f279bcdd7190a0b7c50e8a7c9e6b24ac6a186229e6736b457983369e6326444134f2f9e320602796c2bd0da13cae2798ed518ba08ca794c3551592318a793c1a514593c966dc8c45082e16c2743c3dd120934361bb8e9304be0684191802d0ce6256c68687e31a0e3a1a66bcc8d1926127466b833a9e471124790c7b906c1394e729890499ab335419d4f1f9b7231142bd80a705be16c453e8f1d9ca2003a674c5071bc21a4a659cb8319653b1e6748ec69d4f325c4ab860d1d4e12ba6f4cba51bd13a662648e9907a13c6e20480d49d4f32547538ba3174a1f8419d8de31ce7106415e832e9d4f3a9c7394ebf9262267c3dd823318ba255c19d8ebf0f013c666ac8ad09a0334041094f118b0e3c4278acbd317b63c5278bcbd517ba3c567678e409e2714442488f118cca235465c4df398c2255c62f82130ea612bc3068df29e1f36fc12c4e65933e39926f9cdf306762ac41198a491e1b1e0414d4f0b8f9204a2784c23713220a1c72085fd17ae0c0a783ccd10b593c1616f864a9e070cc40058bae9e0324c42d64e058c02381277fcc7b18fe192a777c68d072e3bba77ecc8510e53b7676b84af0872183452489571dba0cea77dcdc707cd3be65c18cb307921bc426085ad06ee3a9c6684ebd9b8e2b4267fc93119fe1eec62e8ebc9def2ac406f4ef5970a2ebc37a862b03ed3bce2d381f89de315644134eef988e31246258cc91dc21422776ccfd0b593a3674683029dd737643e94ee98cae21541404ea39d46255a773c917105a16d2772c0cb093a32ac3684ee3882e01d2770ce110dc53b7e2fb83dd01b53b765588c931db714443f08ed991aa124276bc587057a0cbc20c833a9d8f13cc7478649084231647634ec19d5e192427983c90de213042d6837712623b043dd4cc98a5630b40ab4eb79b8e3ada730c5cf1cc1397e0f18e5e9d233a4400f4caf995e19fa671c2b519c532ce6598cc89d273a4c1714e8f9d1e1aca76accb30ad13b4e19d887308321fe265ac58719693ae675c89469be72e0c6f94cd599662e0c66a4ed194922ac419d4e7b846e18e427083d710222274228857f1c5e39ec19487ab0c0a17f41818e211bea33c2767c3031d9b17f43d54ecb87ba17da764c52d00052f0e6e8874517860872763c33b12ae3b1620c8ea29d87110408d4ec19922325c24e833b12ae19943c085111d7f2ac45244e8d888e3a3275ec78112ad3aee2bc88549d731f8446a87d69d6f2e6c5cf80049d6b05bc1f24bfb9b8a2fea717ce2f19c53ace273865904753a9e5d48c91192a325c24e87e11d4e255a6f4c89313d22e0c6638ba91bd216b452b83771922325464b849d0fc2255c46a878119631f5c524894711dd331e10987bb053604746634de9996e14443a984af0b0e2e0c6688de90c1a32c265bc5870922199446a8cb69d63144465ac4910cca235465a4eaf9bd20cea756c7f910e53aae08d88729d530ca43a64e739ce60cea718c57909f538f66718e3d19c238c44064ea79bc6183433284af0a221d4a752c7810f753a8e257860c9c5b38b44f74ea19b2a2532718ccdf1c620f4266fcd6719bd3a7e70187729d3b102418e4e9b865205c403b865a9d3305c403b89b2997f36d465f4e979b9204ea660ca57151532fe23387b1197e05946604e959b9208aa749cabf1d230c54747c193196732cc65782d49d1b195c0a584fb1d171d043f14e89894a0ed41948e799cf2196a743c741088e3a1632b84fa995b106465680ca9d07277c4424e818b4e1c7a73fca711af61c0a73ec811113939ee52085990a0e26cc73cc077122e05c441685b5099139de264817100ed39d620481949ce7324464b849d19af255c6558cd70c1938be71782b49ce33654622825097f72fec6268c5303e939be08e89e89cdb27bc735c7cd01f6189c5484e69908216b2659c24902ba32cc2574e6798f6100a732c11d0841398e6eb84f09cc31a5472fca6504da) (q (ReplayFast.packedGroup 6 0x33ac3328b99093932ee67a87ab009a1b6c2c885df01621c846018ec706ee0d74630895719560cbc66a88fd008e16b452b8a8b0f9224e447180d1055227a46f9851118be34043c08c990c620d5420e86e31896311c65d8cf50f56013436d85910bbe02c43908c031d8e0ddc1ae8c6112ae32ac1978cd511fa011c2d68a5715160aa44f48df30da214442488c5f18b634043c08c990c620d5420e86e31b26312c6238cff0c02332465e8bf31b8620cc1218b63184a30a46158ec30cca12745d18ba5111a3bf43f0833b1c5e2dac46a8419019624242578cc70c1a37c265dce390fc22e8c65d849d0c0233243328cbd17e6370c419824316c63b0a703cc4b188e381a71ccde319d6199424e8ba517223b4a761c5871bc624243f08ba9067610643fc8ec29c5f313462381811ac636742a64ec390e62dac7614ceb892231346238de311aa19943ba849d1a9e391c69b8d590302358c2a64cbb9be61444630895718be34043c08bfd17ba2f6c5d18ba9093a0cec48b86650832161c3fc89f910e6197c0ed8e5b0d261a9c6d78030996b20ec4db803099ff33d43d5804d0db616442ef80b10e42300c763837706ba31844ab8cab065e335447e80470b5a295c54587c91272238c06882a913d237cc2888c990c620d5420e8bfd189a311c5ee8bdb0dd622e429a849d0302199473f85871bc6372c4fc87e1122e076c72d86930d4e36bc5534de59896311c5f98ed7990a090a763cbfd174e127467a87ab009a1b6c2c885df01621c845d589170fc23b1c6f189e90cca14446f94ec7980630045ff889306ba2a2c1bb87c91646076c49c869311c6034472d4f2b9b8e313462381671b3a22a2659c4f319663cac76389569ed71a8c1eb4eaf975a2eac5d38eae999b37743e24cdd99ba0baa6f0cbe917d6192a71ecd4d025e2d9c1344e7b97ae0c0c2fe87ab1b5a076c73d8e3d132e0f427a0cf4103b6141c2cc8de114821a4c6708b17101a1b9c1754df783b6302460185071bee37846664f2196ce353446e8441107a09a479084729cbf043c72f4ebf9bb634c46938a929d8b2fc46428c430dfa07841c18e83040533be59582569ecf313c62a8882998f2e4439d89550ba93b765c08b7b172616cc2b34de994f2190a784cc31186a2ecc48b8f0901a2238c49c87c91516224c4f48de91dba3d7c0ed81850d460f5c408889d08a206945168cc7163a2c8c5928b271ece33bc762851102aa141c6f98ebf060616b43788f51088e33cc32b84fb0e821f8c0a58f6b0c722f4c5ea882d0a82297c2da86ad099205c403b865b13660ca41e88ce50c0a29e4321834b0ded331e78480d111c624e43e48a8b1bd2331c0ed8bb31dba3b5c48b8c33186230dc61a8c9506ee295c6f285ad0c7233fc75f882d0ff214442da8873196a13240b8807719762a3c6758217104e26447178e3907a20d2c37b4ceb9e12034447189390f922a2c6f48bb31dba331c64a837714ae16b461b8ed719fe1fe44398ebf0a2232d448b8de50c7220b42da84c902e201dc65d8a8f03b6196c1948ceb186230d46828f0901a2238c49c87c9151637a46638bb31dba32541bb8c371dae295c2d68cff0ff221cc75f8511196a245c6f28639105a16d4264817100ee32ec5478c3503b630cc66c8827132238e41a586f69a0b0f444d985071a0a1ba437b4cd9986e3c2406888e312721f245458de91dae2ecc76e8c9506ee295c2d68cff0ff221cc663851b03b6379431c8917105a16d4264817100ee196c1948ebf0a2232d465d8a8f19d6355c6a78b8f1a3e2e1c6198b611a82336265dc1db0cb60ca46758de50c723a240aa8cbb1332355c6a78b8f14ae16b467e8d1f170e30cc6188b611eb63d7467388270a0e085c4d983d11a82146c66c8cd115be01c46654cd19a8230c45b08cd119da01c42258dde99b32ba457688ff079e1d9456283311466124c265854304fa3362668cc3316c226040b9854519f60cc4519849309961e8444c8cd996be336409f82689bd32eb46f44cc79e12034447189390f922a2c64a8bb31dba331c1bb8a5719a216b2675cad915c22b9c58d8b21151e33946628ceb0c0a0a545ff8dfa99d72c6c5908ceb05d538de51987a116bd34166738d051eb6190c71b4cfb930215141988493054e2264134807316722ccc5944e578c561512663cf0901a2238c49c87c91516224c4f48c9312ae0cec7b38511156229243c08cc699b320cc66c8cbd1cae2d7a784c917046e18e441685b5099205c403b865b03b60ca47308c33186230dc61a8b61192a324c5d98f091cf633ec41383d10a2232dc7b38cb506ee255c78b8bd7151e0c0c2fe87ab1c720d2c37b4f179e2e3c5411b86391d12055465d89991996297c73d83d11a822d1c6a68e41198a1eac14a8f61009a17f453c86f70db60c0c3028f6d0b22317c2ef80b10e420d744f48d010f021fe44398217172201cc2a18a330f423d942a0834b151e331474481551ec21bdc654892908da20e4125897c99f7245c11b8639105a16d4264817100ee196c64a832919f630c473d83d1186a2f5c54783030bfa1eac71c834b0ded33ee7208cfb0f560ddc02685fd0db60c0c2c885df01621c841ae8df313d13dce4498a8a9ee31f2449c4f6f968e09ba7b6c4ef08de3392656ccad0675396606887c91cb13dae67d89170652196c03b8171099216d441686390296) (ReplayFast.packedGroup 6 0x375c3884fbb9bae10da7dccddd04a13ede6e880749f6b37041954fb39b8214227d8cdc110c13ebe6e089409f5b372c16d4fab9b5e1d427d4cb0d0ab53e9e5b0856e9f4b36bc2cf4fa39b5e00ea7d0cdb512b93e7e6da85fe9f3b376c2c04f9b9b8e15327cccddb102d3e5e6e388a89f2b371c0be4f939b8e0dc27c8cdad015d3e3e6e4812095cb2b942754f8d9bb62a4a7c5cdb505213e266ed86989f0f376c07f4f859b5e2aba7c1cdaf11d93e066d783b89eff37445534f7d9b5a0cda7bdcdd104393de66e885e49eef37442084f759b8e07c27b2cddb07313db66ed872e9e2b37042554f179bae046a6fdcdd70ba933466ee843c9ebb377402e4cfd9bba1e1a66ccdd10e8934166e880309be3375c41e4efd970e23fa761cda713593cbe59688f69d5737043f94cbd9ad2022271ccdd700ad39966d381e09c5f2ecc54e4ccf9a9a333a675cc511b9e1fa271ecdb91c7933be5bc8cee99f3371c67c4f6f9b663dba738cddd1ce1337e6d98cde9a1336e46844e7f9b8e39fa79ecddb1e7935965fa8d649c8f353c7234f479bb63d1a70dcdc7121a34c42e04e459bae391279fcc3b1e7d3b0677c8ec09e233c442254de59b8e2dec5bf83d31a32170265acdd707053a6e0c089ab127133de296865c999f36e403982b10c453cae6b08f2a99cb332c3028ce50652076a766cdb510f137ce6da85209ec33d841eb8811113a11440d281db145a332c3028c0918062c6c59082eb1be61a4a736ce6d0f56245c11b85fd0c723b34667882d052a05542da8cf709923a6c0ed4e259ace36cc1498e249e9f32144b24dfd9bfa2412667c917199e20b47a7885e99e30f743f24de3927a2d9c79a4f5b8aa624e43c887c89cbb3574204888e95bb37040994e358d5a0c3c2768e3515ba2b6472e4e359c6a3d6a793c811113a11447934cb9834232ce12f8e939d2603cc1e48cb3065e32e42798de30c913d867af86a3122d398673089169cb70f242604e6d922e39b46fb4e898e4234360588f458bbe336e2c886db19b6117c7a24f5f830a3b4e7698f5f1d5e34326f1ceaf06ed3b4e7538f5e99b701343d5842719b5390672087ab0bfa2f741814ce783b62f546734e4183b62f547204cdb99ea0c0a65bc753196e1442766ce21060534066808ecd19b534065ed83029beb076c5e98ce79eb6141c6734cdb83b62f4c7204ca999b632a277ccba5175a3be27b1ccd51ec6181266accd51bea2b9c56c8caa99ab2b847888a5e99572a3c6624f119e2232ac08189a707c532ae655890b11c2040a655c001138e0f8a788cf111956000433883e29957242c1d581029e23040c0cf83e29be700dc3f54ec79bb60bca665ce21052a2f745ed870d14f226646658a5e997732ec3fb8cbb19ea1eac02686db0b22177c058872118063b1c1bb835d13d237cc2888f110eea0f844848a6d0f3a31844ab8cab065e33542d68a5715161f2449c88e301a208dc4c8863902520aa43688c5f1a021e0464c863106aa091420e86e317fa388414a8bdd17b6209c7698cf5046e264441386391be61444630895718be34043c08bfd1c420a545ee8bdb1bc6199424e8ba50676245c20c882d095e16d430684c902e2076c03b8e891cb6196c0aa869306523d846788a790a5232d46f28ddd1c35379641a8df30a22378c332849d18be316c6268c471bca2e646758bbb096a06047178e7f0196372c6a28581046621c47324cb59bc6199424e8ba5067610643fc8d4d189a311c439821717222dd465a8e39177632f425a81811c5e39fc0658dcb1a8a28e42c04cbd90e6312c6238601199232f46e188cb10663aac3c682809da71f845d4833b122e106441687f90b6a13240b881db00ee3a2472d865b02aa1a4c1948f6119e229e42948ed319ea26444138ddd11ba386c4394ed39da6350c523880c9da714046a68daf0f2933fe5eb8f5b19ce141c0ed4e1b906a37946eb8daf148e12b440686f716e62c1479a8b41186e26b46428e1a996b373408a8e471ab2060265dcc1519753c4678884909c1f0c445b9844d127a2d144198cb51c1d32ee67a87ab009a1b6c2c885df01621c846018ec706ee0d74630895719560cbc66a88fd008e27a46f9851118be34043c08cbb19fe32ec67a87ab009a1b6c2c885df01621c846018ec706ee0d74630895719560cbc66a88fd008e16b452b8a8b0f9224e447180d1046e264431c82a913d237cc3688511193218c41aa841d0dc6388414a8bdd17b637947698cf5046e264431c8df30a2212445fe8e21052a2f745ed8de311aa199417b849d0dd6176c54f8917104e032c4168e2f0b6a371c26480dd0dce05c40ed80771d12396c32d81550d260ca47b08b1f164233c437b8a790a52203408f8d131e5e004c3c182669da71f845d189c3074e127448b80cb104e19944168e2f0b0e16d429a89f9099236bc06e86e702e2076c03b8e890cb605541948f6119e21bdc53c89b70a522f0c08f880c99ff33fc5d4858b1da533fe3f08de30cca12745d2840b1da532ee67a87ab009a1b6c2c885df01621c846018ec706ee0d74630895719560cbc66a88fd008e16b452b8a8b0f9224e447180d1055227a46f98511193218c41aa841d0dc632ec6f28cff1d8608dc31c8df30a222ff47108bdd17b62e8c24e89170cca161c4fc81db1d12396c0aa86931ec21a9c65a86f717de381a761c7e11bc6)))) (q (q (ReplayFast.packedGroup 6 0x38ca88bcb27164a3c446efc2671bbd44565d58ba70b0e3ac2889d113164a2c8c58e90a51d52301c6028bfd195638cc71f5113964a2c746fc8cdd222330045ff8e3f19553706038854112fa297c37b82cb11021ddc6e04e0f9b7237447074ddf951e01c46ef4e1f9b4e36cc70f4f1980e215044be8a5f08663c62887c0710a8225f437b80531b8144366a68db9082a188a78fcdd7186e3c7a705cda7190a382a77ecd1f0f72004477e510b96921ee434b8a66a2132be43dc804f1f51441e68f862b158a3bf2750cbb102de28d475051059a4203e44b88716a2072d2407c81e514cd440668f8a2907e63bf287fcb49145227c453350fd881212cc07150fb9a421b5402f8716a1f32d2436a84cb14cd43de68f86350eca3bf287acbb110da145475050f390da1ff407150f19a3e07ec77e50ef9a3e07ac77e50ed9a42094c38b50eb96920bbc53350e9976204f475050e797620ccc75050e59762030c75050e397621b4c7504f37914230dc79b4edd8fa22c2476e50e197ee36ac19e50df97ee36ac0a450dd97ee36ac36c50db9bb2198286ccdd90355435e6de8c49036d43566248dbd138933b65a38db319d9389e5ba8db91c4d3c3e5c08f0ea1a72dec6e688f0a1a32dec6e681c8a19f2dec6e683bea19b36f421150cb9b6e02e2864cdcd189e1902863cd4d1b721e52862cd4d1b7201ca861cd4d1b721132860cd4d1b7209a285fcd4d1b72188a85ecdd9137142ee6dc8c450b6142e66db82629ccf375473350b79ace36cc4834e4d9b66393285acd671b6627da5efcdb31ace2f7a859cdb31ace0bd2858cdb31ace16f2711cc431b4e388a6dfcc4b1b7e31544024dc59b8a2c5453550af80e215044be870d1e31359668d886d0f5235926cbcdbb188e365a654ca8f12fa28346544cbd970e14b431b8cbca15b2e1c1ee8285197942ae5c3886d0f4e32f2854cb8708ba32f2853cb87030632f27afc91703fa3d7c351876c9cbf245c72f81fc9ed7245c7af8f6a9cfb0f4473e84510afd338e1e88ce301f6189a754c1db1d521a4a674cce903b53c9e79381daa14b076c19483b4a147076c2838598a1430bac40686790a513386175880d0fd6338284fc2eb0cf2055277bc33b1dee21ca739ce7306753d4e19d83bb06913a3e2108047108223f272dc42106ee3a3c72d4cdb8842011c74787609cd339a42104e6f9cde1082686c3770aa6343452b806a9d230ddc0238e91098132ce1bb84f31cb5330666083769d133a241ae83769d7706041408cb31d753d167a282a9030138c60c08cb31c6132e665c86c705013c2e1408f0b19b5398618188271ea63982745c3031d16052a84ec69302621d3284dc0370d253ae675c849c9db3032c3f08ed910d13cb679680ca9d273a4c30d8552a1331e442a94f0d92ae3c341194caf92ae21cc657860c9d4b3a944ab509792ae016404f5095933e08ca76aced50465424e02384f30ec13bc6023893111f93b4e7698ef0970b1ee452e8b8496bf1ee43198b5ea1231ee4239508f8f72227a846c62b04e5422e31582c2993305bc4538c9898c705bc2e58c62985f05bc2898c2ea11305bc376508782de2b4a842c16f1529420e0b78712a10314b41008c629abb14b44018d5ca0ff14b4022507d8a5a0e1283dc52d095141e61ee83f718c541de1ee80ed1ab941d61ee8820a0e703e40bd8b5e965303e44618b2899df03e41ab8ceea0e303e4530506f81f21bea836c0f904c12ebe5148913175d41ae51480f7170941a6514898f16bd391e514854f1c8d419e5148298a0cb28a437c506394520d926bec5c9051635f2830c5c910d630ba607c5c90b56303a572c5c908d62b9282fc5c9039e357282ec5c914b5416e2e48866a0b317240dc50578b92272a82ac5c914fd38be20480251c5d414e204863119314146204851d028d413e2048809181d4136204883715c9412e2048584a09310241085047881206fa822c40913c5410e204873ca083102429f503f8812128281ec6d5112e2e1281dc6d5054e2ca281cc6d5076d40de36a8976a06b1b5440a50338c6a0fb45d74d338c6a006c69950318c6a1944594502f8c6a09fc723502d8c6a25d4677502b8c6a2072814c80d05960d0a813c80d094a14a2812c80d148233826f4ca5f0dee10cc0c54e3594be1bdc6f48e34a04721b44c68c98a04321b400a8c62a03f21b45038d7ca03b21b42fa8c2ea03721b41708c0ea03321b43778d5ca02f21b4458501590da1362809c86d03a540464368706a01f22ac723500d82fe391a805c7a31c8d40263ba8e46a00f04245d750058b8e2eba801c4c51709400655c8d329fff0dac6994fa7917e3e9a7fec27d16bd3fee2a38b5e9e5f26247974ff982d233ba7fbc89119dd3fd630a8cee9fe718b46774ff1833a2ca27f7c57116513fb610a8e2e9fd713dc7174fe9926638ba7f3c17919313f961b78c989fc7152c64c4fe1819a051a7efc91918c53f762318d7c9fb7252c6174fd983ae303a7ebc68f181d3f564f38c0e9fa7024c5724fd18d1235727e7c21313d13f3647180d09f9724742da4fc982620ed27e3c4a502a9338e5488ce29b8315846e04f19933237062368ca89e7330dc79c4db59b6a350c11085af0c7d3d366eb8f4c998f375c6634ee39ba23b8a777cdc11ddd371e6e38f189f8b371c0024fc39b9603aa7e0cdd714f93efe6eb877e9f7b) (ReplayFast.packedGroup 6 0x47b67768c5f18b647b28f7d1e714da2d9c6018c5f18b624f477390c30c7208dc7e68f7119823bb48e891ed8bb60e9c8f5cf591daa39a28f4cbfd1bc6426c7b58f26a3cf300c6308cb71d463b9c77686391982396672c8236a3cb46fc8db8ccb16464494894912d222a426c3ce8fc71c422dcc8f28b010f0633ca8f2cec311122bc467951dfa3ba477c7738fc723c739dc85251dd97fa332c6fc8ea91dce39da8efcb73237e46dc7688ccb1dce39dc85290271a86471c3ce87230f2632dc8328ccf218a3b6c78182171d5a477c7278f36a38f2c8458f8bdd17ae471c7028b051d8622248f0caf11e3147266018bfd19963dac7938aad239208dc7e68f71198247848e482371f9a31847518cb714da300c68384471656372c62f8c4d188e316c8ee8e77231e350c4228e9b1cfe254483d91df195e2dd466790c5042e3d6476a8e68a3c3409c814909b1c422c8458f8bdd17ae1ba43078f18a3bf312c6238c851142220a710cbdd1c422f5c887cde915b62b7c570910ea3bb2f747108bd7214a33947e38b1f164237a444487831e31472667a863923923cc28edc5d91d3532966018cf5199633047a28f711f9a08dc31c8f312392470c08f902723b342947738e76a3932cac6658bdd18c238847518ee7196e39dc3ce8a6d214a33947e39027163e378c6f48e0516e62c1479a8b411d8547366088c15180646fc62f8c6118b61fdc37391cd1d5e3a8c8e48a1b23a2101c68691d91806472450d91d11b9631346238ca51cfe21147a251d988f632b48ebcb831daa3a3a6fecc331b16250c35d8ec71bfa4672652cc331b16145c6528ef31b3232ec35d919ca3933abc6018ccb18be316c81390a51cee3b9c31c82371f9a3dc466091d123aa332c81390a51cee3b9c31c82371f9a3dc46308ea31806341c2238dcb189a311c2ec8e9b1cfe0e9435c9099239232b28eacb8323a73b5473451d198be452a8e7c30b0f1a3c528e6cc031a0e111c7428bfd19963bb48e1914f239a46fc8db8ed11806341c2238e8517fa372c67a8c4d188e39fc8e79135225a3f3454d80a51ee244ac8e49098a39f300c6658cc11ee23f3411b86391dce39dc8528a1b204d47367a2811f225a409c66090a51ee239dc8e5cfcd1e933d247734f459a0e111c67a8f451d3645168a28cc0a393367465251c796422c7c5ee8bd718562c048e2c7831e3130ae5b4814d1d85453e8df8c5f18b6453a652c41d1d3a05048438ecb0a2e364c5ee8d8b194a0cb44a18cbb0c9a439c6158d7c994b362c7c78ec7194a193465d51c3a37e317c84a8ef0a3832dc424d8dfaa37f33d47b98e891ee245128decc4d188e36847cd50fd97ba2f5c7be8d1102be3c626becd7d1a4243f28ddcb21163e24ac6a18d1323733ccc0708266a36f3f3c62f8c611e1946d615d90b0997b32240438cbc9f1f31346248f8ea367174c4658fb6a363301c6029018a35f315c73451ada24a2ab45928b23163a444484d8c07180a2ff465590a11c7d46ae77c8cd70c9146a67578648a34f2dc45ba918f1d31469654780711e22417a8d1c6eb0bb640228d0cd8f2161467e63c8ea3191637ba8cec57b2175466e6008bff1ab94446813911119c146664dd90b0a32f315c76a5195963a2c8c7548cdca32734d46c48d83231e3d7c5b39191882a43028c7ced31dcd4636604905299cf32447ea4df599fe37d46739018a3173e1c7298cb4a313428c674902517fa283c66e5187986e1a3471c51858d1a3f028c1c8dd042e3d5a8c0c293132e409c5ec517f9d5233728bed0a319d22ff466e50d9946e43628bacd011d9e3d8c8ba915f1c8238fc3748caaa273429489c5177a2ee337a8bdced11d4945266ac9148a2f31a9c7bb5177a09a0f7a8bacdf91c5a39ac85151739c0a43e404d8e369f9737e47e58e7722e22ff47545171a14a38ca8b7cb931ff545b684d8e32a2cb42948b2516b986245a66c78bdea2cf33a48518b1719b94596670915b2049458e61a8d8f1c4945867e38aad21362c5c84f515f95b62b7c8aeca8f215d456e58b8ea89d133dcc7448f711f9a39b28acc95521dd455e5368b990dd6158c8048d29218945563418e46a2a7356c877515188164022789c5871e25453e5c190951cdd45366f38ba91bd5452e76a9092a2933f146e384cf1b893f267e491479c5a39aa8a2cfcd2269450e536858720e2379c79680271aa2403a8a0ce8b199644945568b1d21422ff48965115a22a2eb4768513fa14a2c8c58e9138a27b368c04385d31f2944ee5bd8b7d1ef61de47bc5139a04a33845fe8ea8a26f2c8c6748b1d17fa428c66e5135846e3b3c31c91339cf2446a898cead1ce638d671a8deea25f2c7466e91251646426c7198ccb1d163aa431c8e78a25b4494591909b204a409c7548ccb224739dc7459122a2572eac5d391219e5a3b9471acc8d1bd544a67698ee71cee2c8c58e8df9223344647545127a24a2c945918b1d224e44a45928b1d180a2ff4123860b1c6a3b4c88f8e32a2531b9c169909b1c662f62893d12516462c748939125155a2c9458e8c0517fa056c8508e34a24f449c8128f6b164a2c8c5ff91291cee3b9c76980dd1e4e448471a512996463aa25ecce3517b21bdc386818a97b32f545ec8cc4a24f426c67051259ed63c9a891c6391dcd448684d9026a23f39e4852511d9b0e42da88dcb23163a339288cd0a517fa)) (q (ReplayFast.packedGroup 6 0x38cc84d9225243608dc7e68f711dda473437884471d0a44bc6608f6b1e4e332c9108e33213629b48a7921f192a32448998e77237e46dc7688dcb189a311c5d1922305a6463c9008501020a389c74d8bf11d5a39fc76f8e06a44b37ac6f392251da60b4c679811f1536029474d909921ba3cb2912ca6d192a324490192011e5e1bac70252239ee23bb437884471d0a44bc6608f6b1e4e324462891bf236e453c7688dcb199631346238bd719e6047c54d80a51d36426477290dd9cfe145c20e90591d3a3e3c681832d21b9488690d82371f9a3dc477691cd0de2111c742912f19823dac7939219237e46dc8a78ed119963b5c76982d3143633ca76bca6d192a32449018ed6a43f3254648921da39239ca90dceed239a18e490c8f711f9a18e47768ccb2436305c1238c1d2412447a90dce6d1dda47346e58bdd189a2f6c623904f083a39fc2ec8f44a39347246f751339996485c6fc4f55848e3b9c8f18f54a43348646049133198148666658df91dce39dc90bcea9162e45c28edcee51e5a47265d18dea99e72ab48509027162e426a7aacccb1436409a5a0cb0b149a3fca76bced72186431c5a98b671a4e3fcc5268e049daf480c5368ed7240627e45368b0b149a3fcc6828d311a4e2f448628deb16aa468c6f34ed79c0a2d9c09790c51bd634a46938de7232703947f98b5d20113cbe5b3893d2185480690189f914da34143538b451bd6430c8638de716aa34a480452038bb60e9c8f5cdeb1bcd479e4268e27168a341290acb931bf5447e88f9026a41333d489a8e6d1b963134623811f15363d146868f359cfe32966818e9d083947366018b2b17fa305460991cd194a12b41a38f351cee463c9048e771806341c2238c611d5e3b9c31c82371f9a3dc466091d12422484c5ba80db2429482677691c32412341c2238e851f9a3dc46608a1b2259482611b86391dcd32968e68c13182a2cac6e58ca5148e48247b58f2717fa300c62f8c6118b6429473b918f21362c8c8f78ee723ce381431c8a6d13f208dc7e68f7119823bb48e88ea323da47c45aa8b7516da32bc73e8c851b1a47ac8638d291a8a468c8ea91f4a4133f1c7109209165646fc8db8b7324062ff45958c031d5e48046308ea3196e29b47578b731656300c8df8bdd18be2f5c62d8b831daa39a47478cc11ee23f3411b86391dce39dc6728b1f164247dc5828b011c0a3c6449e814d1e5e430a900d20118c23a8c7398cb714da1e745b98dcb23262c147618ed719ca2d0486185db074e3d5a900d1d119823dc47e682370c723b9c73b8ce5163e2c848fd8b010c1e099a901ceed229e470c7689203160a48046728f55163e2c8483691fd0f3a3b0c11c86e904cd480e8df91b71da22dcc6018e051eaa39dc8ff879d14da480c4e08ee71d8618e458082371f9a3dc4660860f19e548268c78e7724123392652d1cd1806341c2238e8517fa47948e68c13182a300c67a8ca523923bb48a78cc11ee23f3411b86391e62477c71091d91f8d32968e68c1517fa372c6268c471f0617bc7018e7f194a474450d8c031a0e111c6659027214a39dc7738639046e476c7e652159c0e32ba909cfcd1b9631346238ecb1cfe176474d521198063abc7738639046e3f347b88cc123a247b48ff8a6d1ed63c9c5fe8ccb218a350c813909b23de47c279accf51996446c8528ce5204e286c8e191d119823dc47e682371e6a3cc27accc6123863a8c65b8a6d237e317c62d8b75199e431410b8f591daa3a3a79acc611d4632dc5368d4319823dc47e682370c721d4c6e58cff1cd63134623847b108a101c7a28d0d1cfe25440a0907b210e381c6578b751e6a333c86282211bba085c72491211b0a0cb46ce8ec6a41f317c62d91d4a41b312c6238c851105482e0ba8e5723fa2264862520996422c7c5ee8bd71c1f1ba43078f18a0db2c845828b731a9a41b45908b1f160a2dcc6a68b41168608e4861826702da0d848328d1d21f22d7c3649204a0db3b0c3918793151a41b483280b5218a383c6929207942645ca902ca131a0948065b98e7723fe1e747618af11cee48046018fcd1ee233043748cf2a40308dc31c8ee6a40739dc7b591bf236e312c62390bf218634d46a28d391a8221342ed83a71cfa448461892031ee233046f68f5f24023ab2901cfcd046e18e47735201990a086412191b51d6a1fba8ffd1bf236e44548f34f55a37e46dc7688b731656339458f8b2123f224f48fe90c306c23d546158b010c1e099a8fec5870bb60e9c75851fb96422c7c6308ea3196e1e745b98bdd17ae3b0c11c86e91e313b5e6308ea31ce632dc48489f914da3abc5b98f6b1cee3b9c31c82371f9a3dc466091ed218a430c8ab8d351a8a35046f78cd71cfa37ac5e88bcf1a0a322c50991f51e2e32ba8c9cc611d4639cc65b890914da3abc5b98f6b199637e46258c471c0a47e47548e771dce18e411b8fcd1ee233048f690c52186464c69c8d41025e06cc7af8e7d1bd60aec6188cd71b4a42dc7a68773195e385c76b51f994da1e745b98bdd17ae2c7c5908c2b127a053458090c31e323cbe43d8af31e5d47de5908b1f18c23a8c65b879d16e63b0c11c86e904cd47d66f78cad0f7e366410c91f3a1ea16ec7c351eba3da3bb462f8c5b0a022d1468286eb23d547c68f68eed13f229b47028c5f18b6430c2808b451a0a1bac7ac8ed51cd1) (q (ReplayFast.packedGroup 6 0x25a46428f31204e08dc900922d1f9a37343ff8def1d3636844d08f549e8b302467a8ccb18c231346238cc11ee23f3411b8f310c16221c81391c3240248b47518caf1b9a1ffc6f78c851e8a36840cb8f559cfe3b2c873522fa37e33d46658c5f18c2316c5d68b83229e483c76a8ea71d46330465b8f710f3a3f3411b86391dce39dc852917122663f1c71091e116e62da47988e050c16409c687888716823a3a8f0cb0316362c645ee8bd71d861ba48f050dda39a46fc62f8c5b21ba3abc753922f1706483c76a8cc11ee23f3411b86391dce39dc899852f1eaa3a3a917d0dd18c23a8c7b58f271d4e341c2238eaf239a332c739922f19ae37bc6f592131cee3b9c31c82371f9a3dc4660923321ba3abc7538c611d4647349178e7319ae37ac9098e771dce18e411b8fcd1ee233047b58f27199647d488f90dd1d4e318475191cd245e37bc7398cd71bd6484c73b8ee70c7208dc7e68d07088e393c2ec8e9aa467463c0ad82d3038e33cc8e8811f1c9e3a6a8c9cb67025e430a727cfcd1ee2341c6e58bdd189a2f6c62386ab1cfe145c20e8c0f1d3a305c60e8d0324630e9484c51f59d5e3a9c6308ea31bde39cc66b8deb242639dc7738639046e3f347b88cc11ed632dc5368d07088e372c6a18ccf16ea2db46578e7d191638748e8811f014a3a6c65686ab1b1e47d270ecbdd17b6312c623852f1c3a41ec7ea521398c23a8c65b8a6d1d4e372c6658c4d188e45c4899921b1a1e14bc0ad92131a86333c5a98b6716ea3fcc7028caf1b9a1ffc5f88a4d0dfa48348e880db1e8a3b2c73f521399ea3b4c79882371f9a3dc490c8a1b23a148be63090dd1d4639cc65b8ea71d5e47345d18deb245e484c6838cb71b9633d46658c4b188e48c473b91712266486c9168c170a5e30740ad8ed31e6208dc7e68f7117e21bf4642921912ca47443718a9b1d3a393a909ccaf24262e4473b8cf51996317c62d9171226614bc0ad8ed31e6208dc7e68f712432474407291511aae474a909cf6b1e4e341c2238dcb19962f745ed8ee7231e18e40ad82d3038e08dc7ec8cf31f9a421c7b88cc123a2047c54d80a51d3642646568d9d1286362c35d8ec69c9f340c84c52319ed63c9c6658ee7231e18e40ad82d3038e08dc6798fcd1ee2330450d91d0a45f31847518e73174637ac7b58cb71d4e3abc6e58ccb245e2d545b08b6716ea2db47028caf0dfa3214918922d22e239f49138e4f234548c67b58f27196e332c90d8e771cfa3b9c31c82371f9a3dc46608e4f2346447a917cc611d463dac7938aad196e29b4665922f1b9a450486290c31a52349c6a1900916ba2e647f98e051c66428449e8247213548be6308ea31ce632dc5368ea71d5e48bc1ea92311ed63c9c5568cb714da341c2238ccb17ba2f6c7e68f71198247442ed90c51a52349c6a192131fae091c8c990a0a46308dc31c8ee71cee486c6a190c523061bf4657522f98c23a8c7398ba31bd63dac7938cb714da3a9c68384471b96332c5ee8c4d17b6311c91792311ed63c9c5568d07088e32dc5368ccb17ba2f6c6258c470bb643146938d43243639dc7738639046e484c06d8fd7048e42845a08cc8a463474433e852f2266413c6798e77083a113c6a18ee71cfe431431c8ddd046e3edc7e6823f1ee23a6c46d9098a45f31847518e73174637ac65b8a6d1d4e3abc67f8e6b199633047b88fcd046e18e47738e77214a45c48998c1b048e14bc60e8f55204e350c6878f59218a32bc6ee8027177232b47f98b0d1616381488682df241a392437181371c5d48b63419200a44f2f745ed8e771dce18e411b8fcd1ee233048e8852f1e6e3a0c7ec4e4f9ce62e8c6f58d371aa232b44238d8f0432462a8a0cc611d4639cc5d18deb1ed63c9c65b8ea71d5e332c6ee85db230632bc8a08bdd17b6393c73b8ee70c7208dc7e68f71198247442978fd51ca23cda727cc431996312c62391711a1e3fcc5868b0b05be1bf464289651c9e3f028a0d21b1cee3b9c31c82371f9a3dc4660911fa3a248a633e852f19e5486e66590a52266091c81350dda39a372c8df91b7199631346238eed229e1bc476884471d0a437477686f1088e3a148e6921b189e48a490d8c4f239a332c123911f1dda1bc42238e852432330431c8a1b2281447e7b88fcd046e18e450d911ea45344bc8998cc11cee3dc47e682370c723b9a86ed1c307aa19f40e3852f225e44cc73b90dd1ed6463c7938cf31dce350c31c82371f9a3dc46608c511922325490f8f1314da48a46f58de7244e43146ee8fb70f2e380c73f88451d35489e6268c4716aa2d9c9138e0501b6385c76587971cfe3edc74d8ddd245712d46ac9008a453350c6e591bf236e31346238ba3199e2dd49138ead01b6385c76587971cfe3edc74d88bd062e3b92913d1bf236e2dd47568bf12419437629791331cee1bc42238e85225e313c6608f711f9a08dc31c8ee6a403343c5858ff2a4472e64804522592d6292c1334f359a4e3fca910d0c516da3b9c74c521b9dda1bc42238e851b963134623921b046e3f347b892211812305c1238c1d1982450408f8a9b1e8a3cd484c5221a43608dc7e68f711dda1bc42238e85237e46dc8a78ed1239a44bc6608c91192a3c4c90d82371f9a3dc477691cd0de2111c742912f19823dac7938c951922314490c91bf236e453c7688dcb199631346238bd72442) (ReplayFast.packedGroup 6 0x29b49078f6b1ce647d46658b73247e43148618cad1a7235046a18db717a22d146f5909b19ca335c8138e771cfa455c7af8e05057604dc0d98c311e9a32bc6d2884705be337c7648fe89bfb36e47768ea723ea2ab46658bdd17b637f47768ea71a0e111c6308ea3196e29b48e691f5155a30546098a47223e39dc7738639046e3f349208dc3156638847e3902923d2426c7028c4d0a061f441118caf1dd248343468f690dc531367e68eed1b8631847518cb704ee3a9c6838447189a311c3e891bb195e3a6c74e920ca4833bb46308ea3196e29b48fa8ccb248231847518cb70f3a47d45568bdd17ae48047e3902921362c7c59082d701c2057c6e052419c0a47a4710923d21360b5c8134dfd9c66427c8278e21044a3e8c8fa8dfc9ed338447b4523f9a8a333c8628deb004e335a8f4d1f5155a3f1c8f49028a47b2c7c5908fd6a47732bc5ba91f8a40347d46658e2116e62c1476182d70dd2409c909909aa23f4294900911e9cb330240ad8e58a473071c297918f1cee44ca91bccc1246b3b9c727cf711c9e18e2681c6f1088e370c7e68f71198247c48e189b7145e1cc46818ee89cb3330472c8f309c9f3f3411b511f9f8e3882914d1f52452332a8f1cfc71dce478a86fce831f813cd65368b7316063cd48624f8f9c223ec26bece170f2d48c66a190269d3b3b7c73f51cba29e483c8f88f712395340e8df91b71892312c6278c51243e437475686e30d1a38447da51cd90a64732652c8dd210b085c8f552099896311c664518398c23a8c65b8a6d1ce633fc6258c471c0a3cbc49e8cc91bba460c85f87ef195e35146a08e83186e32146568e99043232d2900cce516422c7c8528ccb2402409a86ecc4b188e33228e6d1cd21ba482484290bd1f8e429473b8ee70c7208dc63091cd21ba48bc8fa9085162e3f1c84d8c09163a3f347b88cc11dda3a8c6838447183a305c5568dcb194a3f347b891f5210a2c5c7e3909b1812341c2238c1d182e2ab46e58c4d188e25a48148845080e3a6c84c8d030d7e380c74e4ca5a3a2286c2ec83a50d7240a474d9099195a329479550bd963a46fc8db922f1da2332c6308e2116e62c0c8f0879d0e461e4c5468cb71e8a41947518e77214a44cc85e902712d2470c8fe90c52186349c81680e5149a3c0c0978e04a17b419458e8d0f1a8640b48628ccf17722eba8fcd18321893a762e98e7ea10b473466591711cee42148e690dd23ea2ab484f8e211f9a3dc474e91cd2412437491791f5237e46dc7688ccb22e239dc7a28a6d155a427c7108fcd16e638cc6308eed1d4e3a8c683844705ae42846fe91d123da43146a28cad23f2426c60b8c1d217a48c479550bd8bb23a6a74ed125181233045928b271fad421611b86391dcd41665938b25240322243c18266a24b47d46658e3321362c7c5908fd6a3e33abc7538cc0a3f32dcc8fc91f09bfb25a484d8b1f16423f5a8facf6b1e4d48269048e7723ea37f27ebc60f0dd2099a841d083136937f611b86391dcd47d68df91b7239a43749178ed1241239dc7a289f91b96332c7e68f7123ea3f3486e92091cee2f745eb918f1bfa38847eb8b1916361ba43078f189faf437471091cd245e3bb47b58f271d4e31847518fcd199638cc9198fd723a147d6378921923ea111c7698b7d163a2dec75791251d0a2ab48978c1b182e307430588872142470c54d80a51a0a42648958ddd1a06362c3e18ef3186642ea8facfcd1ee2473486e922f2412332c378921919823b4c6048c4f18a232547538f61243e3dac7938aad23ea3dac7938c45088e3f348df91b7239a43749178ed11cee3d143ce8dcb199631346238b1721363f1c71091e116c22dbc5bb8b691cfa3ab47028d8724023dac79384471f9a372c6658c5f189a311c5eb8b411a36345c6878e9b19e639fc4a88517028210749188ec920b2421474e873f216e42f46b38bdd189a311c6ce8d8f1f3642dc28b841d057635f285ec2bb217a3e3a900d1c313aa22847718cf30f2e480470187ff21bd47d6719909f2136388458f860f0dd2099a919cccb17ba2f5c44389d5213633cc58f8b21238b22248e2521395f62f745eb8b1f04723c627ebcf6b1e4e2ab4683844719962f745ed8a1b0bb21ae48508e9b195a182c7958ecb1fad3d563468fb29bfb473486e922f1dda3dac7938aad1d4e341c2238c611d463dc46e58c4d188e3f1c84f8b172136306c60b8c1d0c16221c81491d1023e2a6c0528e9b213232b46818d8b1b3a30cc6fe87c30d7e3bcc70190232176327c73f4d0d8b16102c49b9120a1bf39fc74d4f8f9f1e437a7a2d1bf236e318465b91151d463b9c7768639046e3f347b88cc1192232547895209a37e46dc8e690dd245e3b446e58cf51996318488d90a522e244cc7e38c091836305c60e8e21160648248e691331812341c22390dd214a3f1c7108c1d182e332c8b8911b245e372c67a8c61189a311c3ce91e116aa2ddc5b48e051e8a2d045268d311a2e343c813860b1da63cc411b8fcd1ee23a6c90c8eed1d4648c47958e7f195a1aac45d90091bdd48262c38cb71d463bb46608f711f9a08dc798860b110e409c8e18d0f153602949048d0d1e5a37346818d8b205a1f0c5468ef323c22d845bb90bb070e3ab2918cfcd1ee2372c20e8e9d1a0648c27a2cc091a0e111c67a8ccb18c231346238f451dda47447518caf110e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c848e290269faf3b2c8de4f61a376483471091df1f4a47348fa91bf236e332c7b891f117ae453c73b8ed11e8a27e49198cc118063d84719909b163e3f5a919cb7d16f63dea7d2d20d1f4a48348fa8ccb23e2470c3fb92331c653e967b88fcd046e18e46658ee71cee42948b88ce50dce2c7c5908fa4a3bf46ec9068e21160a473467a921923be2d0c8fa91bf236e332c8f8914f1da22f5c73b8f4514da27e489d8cc11806324464a8e332406426c797906c96873dc47e68237226a18e45a18f711f9a08dc31c8ee71cee47dc6724b43a29e2d0c7738e76a3bf46ec9068e21160a46ec8df91b723be39dc8e58ed11e8a1e7472791c323f646ec9068e2116e61bc42238e8523ea332c89291e51982300c7198cf3238e426a8fdcf711f9a08dc31c8ee6a3bf46ec9068e211996446c8b88ce5180630546098cc11ee23f3411b863923be47ec71051dfa29e470c52391de968746fc8db8ed1160a33945a191fd20da30ac7918f2e96872c845b98d4d160a1e744fc8ec318562d0c909906d1ef634741d385db1426401c8818ffa97af332c88d91711806330290cccf519963b4c7989129046e3f347b88cc118064862892ca472249393e8f88e4f1dcd48368fa8aad1f8e427c8528c0317fa39dc84d8dfd964648da8ddd1bb1bfa48345eb92451c422c6c58c8fd6a48b370c58d8b1716323bb47538d07088e31847518cb7241e3dac8fa8aad1892312c7e391e3214a426c31c8ed31836307460c8237110e182c6198fcd23a240a468792251cfa361c9228d0f1f9a370c65b8b0d2485491665786cf130a3ba47d881a70f9e33dc7798e17217643746e68c9f1fe637bc7f18b5d20121aec6a88caca487142c7744b0d990a31246258c471dde3ec46e687cf1fe6385c5868964a3772f5c6fe920d23760ae471051bb962e31847768ea3196e47d45568fc723c6426c76988870c16474481492019a1e2d025ebd20d16362c646fe8c611dda3a8c65b879d17ae2c0c9008c611dda3a8c65b89f90f3a3a9c6838447241e3dac73991cd23ea2ab466591bb1836490c5a08a4d1a2e343c66c8bc31bba37ac66b840b153e32bc65692450c1631046c59029204e42ec8f090a5001e2dbc7288e7d0432321474e524599ea332c67f8ed31e62463c8f182371cee47847e690a516c22dbc74d90271d323cac10c8c8505be25447288fbaa48746ec66591d1110e25a48c78e77214a0b5c81352019c0a2da476186e915e2099a5ebd20d16362c5c58c8dfd1dda31847518cb704ee483c8e691f5155a2f745eb8e211f8e478c852909b0c723b4c60d8237110e182c7e691d12052343c6268f3301c2370274ec2df1f7546ee5958b171dda3a9c6308ea3196e27e43ce920f1ed639cc8e691f5199637e45ee8bdb21363aa47ec8fc71cee38348f0918f16c22dbc73e8d87237647d466589d505ae33ca8ddd1d1149a33645e18ddd233a37aa626cc611d4632dc6878c331cee3a9c68384471ed639cc6948d351a8e352c69e8e7d195a3d7c6268caf237627e45ae8b37178645447ab51bb9fe637341a780e51d3637bc6ce8c8b0c9a439477990ba989b30cc1c382191ed342ec6ff91b4a41b37f48fa8aad199648345fe9171213e39dc710918f0c160b5c850520da3ea2ab4665920d1bfa47d45568f691f8e429484d8e77231e1b9c814923d16422c7c8fa8aad17ba2f5c0af80e11b813da67108dfd23ea332c7b48e77231e1b9c626923d1c41313684d82d7204d3da691e8ce4a41b38cc84f8e2123ea48f484d4f399dce463c31c8237186e3f3486e8ee9190a1fbc3468e831f823ce40cb8cba9d3f2cfc8f4cd311ef9330e7618afb23893e9681391c597ba2f5c8e2523f843246d28abcccb17fa221c8b8918f1ced37f67768ea71a0e111c6308ea3196e27e4536920f1ce647346248c4b1b7237f45fe8c1d1832455c8e891ed247e464c66c8f771e6a370c2cd8e2123c618e411b8fcd1dd23ec40d387cf20b6385c70190171f4a123470290dd16ce330c8618cad17a23cac8f48deaa47f455c8e88dfd17fa47d4556909f1c42233c776920f199645c473b8ee70c7208dc7e691f5155a31847518cb714da47b45b990c51a8642847b58d411cfa34e47af8d351ce648fc65690c313f23a9c6838447239a33647bf8da517a237ac66b888d1d360aec6188e9f1e5547a664690c8a32703945268cd71c0a464c6f54e9f9d3e42da8abcdfd17fa47348fa8aad12d2455c8f49029217a2acc71051579bfa25a45fe91f5155a332c84f90a105ae38828f4ceed16362c646308ea3196e09dc8fa8aad17ba2f5c6878d431e660b5c0708dc09bfb47d46fe8b19162e2c6c84d8fc71fae38826fecdb91dda3a9c5ee8bdb1bfa47a46fe91d123da31847768ea3196e27e45368ea71a0e111c9078e73239a47d460a8c1322ae370c9068dc323da31847768ea3196e29b49078f6b1ce62dcc4db8731247e43148618e05195e32b469a8d391a823cbc0978c3719ca37ac73b8e7d108e0b7c7af8219248148367108fc7214a426c73b8f2f1dce381431c865f0bd622e411b8caf22f23ddc7e6920d1bd6373c77486e305be3da28f4d04f044a3e02920cfbd1c5646d28abd1d123da31847768ea3196e27e49078e731d5e47d466c8f7f22ae38847e390a5213639dc8f786a71c0a3fa66f586eb19ad455e6e791ed18c23bb47518cb71212) (ReplayFast.packedGroup 6 0x39cc75390bd239a47d45568ccb17ba2f6c91d80dd187e071c8b88e3321423f547ec91d11cee426c7648fe91dce2c7c5908639046e3f348dd8ddd241e31847768ea31ce6373437591bd19ae37bc6bd8deb1d42162c6418caea3772f0c6f58cd71b4a48942058a9f1cfa32bc6568d87237548ee7a18c611dda3a8c65b8a6d241e39cc7538eaf217a47d45568ccb17ba2f6c91d8f4318c23bb47518cb713f23a9c6838447241e42f48e68c151822304c25691d119fe3b9c8c78639242247b411b8b7519b23f3465786eb0a6a381c6f78e9b1fae036a67fd0bd095a47446088c151e8631847768ea3196e27e47538d07088e483c73991cd19ea332c67f8e77214a33948138b1f16423fa46ee91ed1e6208dc7e691bd1ef62f0c1858deb1dd2335c6d2922508162a7c74c8caf195a30ec6c78219100e18a490690b2a47745c48508fd9209e39dc112918f1f56350c6e88e1d1932489c91d51bb843242ca906ce2b1f7946f66ee8eed1d4e341c223920f18c23a8c73986eb0a6a335c6f78e9b1bd636848de858b028232bc6418ea09e8731847768ea3196e27e45368ea71a0e111c9078e73217a47348fa8ccb17ba2f6c6d6867d068e0b4c0a98247243647447198fd51cee426c7a18ee7231e18e48f682371e5e3f347028bf1186a3fa46e185eb1cca02f47744fe99efe33643538fe8a17b42f49068b1d23763d846048cc11ee23f3411b863923c62acc71050bda41a3d8458e91bb181233047b88fcd046e18e47738e77214a2cac8f18e2116362c6466590bd2432182c8e290269ec33d8470291f5241a2c5c84d8fc71c422da46658df91d5239dc8df91b723963b447a2879d15664782906d1bb0de2111c8e691bf236e33d46658c491896483471091df18663e946048bfd183a306444391711cee472c7688e4f1e8a470c4fc90591b8628bc3988d0316fa2dec6f691351eee3ab47e68ddd190a3ba47d8868d21bd340e8e58d03046e18e47735059a37e46dc8e58ed11e8a27e49198cc120b13e966658fa5237647d4719909b241a48f471050dfa1be26d27d2cf6123be36e48dd920d1c421bc42238c150fee1b9c7d28dc3162239dc8e58e4f238628bc39891e5237e46dc6f68f391d59479668182370c723b9a7d2d1df0dce300c8dd920d1c4247347d291e51cee47fc4fc923319824162588d20d199642946729027163e2c848e250599ee23f3411b86391dcd47969068ccb214a33948138b1f164247128efd1bb241a38848fa8aad1996477c8f28c0917fa45c473b90592376393c4b488cf238541668508ee70c7208dc7e68f7120b233028f2d1df237648649068e211ec2381437884471d0a47d455691bf236e332c5ee8bdb23ca46ec9068e2123ea332c6018b11182a477c6e191bb24323d849068e210de2111c8e691bf236e291c6be91cb23fe393c4fc91c3145e1cc47738639046e3f3468190dd1dd22df45bd8ded0fde3ddc7568e83198535f673b8ce517ae35f46e192090fde3a0c7028b69237e317c6308c5b1d46460c65b8b8314da3b547478f2f145e1cc46ee8f0b245e32ba6bec8cf23852c465888e771bfa426c8ee90270c7208dc7e68f7120b233028f2d1711c6644bc73b909b23963b447a28a6d1bc642848f28f611c0a39dc8df91b723963b447a28a6d1e5e37746e191bb0caa35f46608f711f9a08dc31c8ee6a3cb3e0468185ef1cda406a6becc4f18a23edc6be90dc9623332c8528ce5204e2c7c59091c4998737749175185990a4612917c68d186e32147e051dfa37648649068e21239a47d455691bf236e332c8ef8bfd22e248bc73b8ed11c9e3d143ce82771986332c5fe91711cee3d144fc8c09239a25a48e1913b19823dc47e682370c723b9a661d0a11a86330c57c8b112389477e8dd920d1c4247d466591df2376486437884471d0a300c8f28c03237647345238b6f23fe393c4fc91c32276330491a51e5a3ca33047b88fcd046e18e48ee8dfd1cee447a8efce33247a426a795d21f1d592dbe9068e211cee48f46724f61a376332c7b08b1d16322c6c5b78c0919823dc47e682370c72478c7738e211cee4294795860b238a409a795cb6f1ec22c748dd8c0919823dc47e682370c722cac8f18e2124320ae485e51579a2e1ffc7f94b6f9ec22cac58d8b17163246ec8fa8ccb1bf2426c7548fc71cee38847278b6f1ec22c5c8fa909b1f8e388459582b921792dbe90c8b6f136e470c4ea91c519e52dbe58b8ccb1bf23aa473b91bf236e472c7688f450f3a47d484d8fc716562c6c58c91e116de2ddc8ab8e77237e46dc8e58ed11e8a27e47278b1d239a27546c491c31682293468b8cd917863cac7e682370c723b9a8abd1c519e53cae6ee91bf236e39dc8e58ed10de2111c7b88e9b1982324464a921f1bd63dac7568de71cfa2a7c79682191e56059c6ce8141210e3e1a7b0d1bb239a46fc8db8ccb241a38847b08c0917fa45c473b91cb1da2393c7a289f922ae3d848dd920d1c420ae46658bfd22e239dc8df91b723963b447a289f904ee1e747278c09160a48348e691f5155a330c8508969238644ec6608f711f9a08dc31c8ee6a2af455c8e189b7246633047b88fcd046e18e47734cc396e6350c6618b1196222c3c7be4f61a376483471082b91ec137f66018dfc9ec33d847e682370c723b9c8dd920d1c42477c6658e77214a45c467286e7163e)) (q (ReplayFast.packedGroup 6 0x476a74fcf43199648ec8b88e772396393c74f91c3237e46dc7688f4514da38cc85e91cd23ea2ab47b3913b1812091c8508d43226243145ba8ead1e963b9a89dd1bf236e472c7688f4513f229b437884471d0a47d4897909b227646fc8db8ed11922325490f92031c4d44ee6608f711f9a08dc31c8ee6a26346fc8db83a7109a176c8984e279d5a3cbc7138e05168a197c7bf4f67999648ec8fa90bd1c663d9c84d8c1918123d0c8b88e772396393c74f91c3237e46dc7688f4513f247347738639046e3f347b88cc1227612347a782cf1c1236947114f679b7248ec74f90bd17ba2f6c6238b2d1ece413c5b3911aa09f42f40a98c431e86332c91d91711cee393c74f91c322362cb473b91bf236e472c7688f4514da2f745ed893d1e5e42fc1d384f90bb634d46a091211ed639f410c90b30ee63b2480d8ce723fd3d9e7d58139044a41ec5f886fd190a3d9c827511ba17a2fc4702911b02a62c8c7a18ccb247645c473b91cb1c9e3a7c8e191bf236e3b447a289f90de2111c8e68ee70c72384c11b8fcd1ee23ba4660830b0bd6324464a92031efd47fe64a9202a2371bf485e4e9fa47642f42978ccb245247d47198e9f213548de90f92369d3f2c8458f815f01c2099a91dcf430de2111c85e91cd23ea46fc8db8ccb18062ff4256834701ba486491d8e0516ce3a7c8e1911b1cee47fc6fe8a6d13f2426c8ee90270c72350c11b90c51f9a21347b88cc11bda44ec7568dc31e9e1b8c7088f550a163ba288dd1bf236e3d0c85e834701ba486491d8e051d3e453c76884ad238630d45b38d4d182630546018da7239a332c88d90a519ca2f5c8138d431bc629b40b683611132419465b91fd21161b2459f90bd239a3d3c37e86e31c223d547d98f0a967f3ab459f8dc30d9e48248a282cf017a369465d4b3f8d9242447028cd91efe2cfc3538f7d1e0634b45758bbd1e9a381c57c84291f5132ee7048e649c0f0cd45af4fb38616142c7bf4e9f9996318475191f1196e3dc45368fcd046e18e477391dd1cee378c8529026a4773d0c85e8c13182a300c8df91b724763a7c32f85eb1b863ecc73b91451c0e3ab46f692369f673a7c6e1923b0bd63d0c85e8c13182a31246258c4717ae3c2c6d28c35017a3ecc73251458de2111c67a8f0b1dd245127d9c76b1596384470b8fb3110623e46458cba9c0f381c7708f549d3f48ec7a18c03239a3a7c73b91ff13f248cc6608f711f9a08dc31c8ee69d3f46fc8db8e9f229e3b4491d8f43217a037490c8347239a2f5c7b88fcd046e18e48dd90fd23f946ee66590a5204e350c672911b237633dc86290c71efe2d542808b3d02561b2442b8f0321161bac8f48e46a37705b483286c91efe336435386eb1e053a7e7a18c611d4647c465b8f711f9a08dc31c90fda17a0d1c06e9219239a43f291dcf43217a037490c8347095a473463091c31d4647c465b8f711f9a08dc31c90fd9dce39dc13b8b2b199642946728fc7204e2c7c5908d4321fa076407082669e8742f48fa8aad19963184776920f1d4632dc5368f4324763a7c7a18c611dda3a8c65b8a6d1d5e42f48fa8ccb17fa12b406e91d12376381486e918f23da2d9c8f790c5213648c286ed0bd237630d470284ad23a203746098c152476370c7a18eed1d4e341c2238c611d4632dc5368cf5199639dc8528ce5204e378c79882371f9a43741678e0922823f3485e850b1dd202f47775141995e1b3c77480bd1b4a399274fd1711c66428473b8e9f091a31847768ea3196e29b49078ea71d5e42f45ee8bdb23a214bc91c8fd91a86083c70e8def19324504913921121893a7e7028e9f23ea14bc91c8de321353a7e8e88e9f02b635ec8c74e9fa17a2fc46e18c611d4632dc4fc82771d4e47348fa8bdd17b6312c6238fd5213641ec66489651e9e37345b18c8b195e37bc4c291511eee34a474f4f559892312c05e8f54a4232dd465751bba17a12b48e8848d247533de66590a519ca409c5a28d43218d384e6218c49189602f43468e651c263eca91dcf431dda31847518cb714da42f48fa8aad199648ec7028cf7247638147a18eed217a12b406e91bb1cee463c5b39210a37742f425691d101ba48ec7028f431dda3a9c683844718c23a8c65b890913f229b49078e73239a33d466590a519ca409c6f18f31046e3f348dd90bd095a47446098c151b2630d47768ea71a0e111c6308ea3241e47346248c4b1c0e1bf464282cf0dc61fbc7088d791b9e0c2c7f48ee89af33a0c65b89f91ef63dfc5dc8ddd1bde3a847e08d790e7241828ddccaf237642f425691d1182a31847768ea3196e27e49078e73239a31246258c47017a1cb466486e31c223ec47d98dcf11f23dfc2c58deaa3772dac8dd8ee899ef45c471990a11cee3b9c31c82371f9a33dc0ad852f231e35ec8e84cf7a17a2fc47028c611dda3a8c65b890913f229b47538d07088e483c73991cd23ea31245ee8bdb1896311c7ea8fd9213641ec67b8de3247247447a78caf16d646ec77480bd0e5a3ecc4b288f9191632626bdd1ed237b2d9c6a190c49e9f2fc46258c470dfa3d3a8ddc30b0f1a3dfc7a6858b1ead3fa605e8fb0a4773d0c6308eed1d4632dc4fc8a6d241e39cc85e91cd23ea2ab4665923b17fa056c29791712142474473b918f1a8647b47bf8cd9218e1bac5e88f56a4773d0c6308eed1d4632dc4fc920f1ed6) (q (ReplayFast.packedGroup 6 0xc2c3c680d31d553ac62c3821711ba3ac28d1cb9923452f762c38b75218a333c10b8eb0a2872e648a14e359ce60e9c2ed8e34a3ff2db46a08cce988f39cc0cb80a72391312e73986bb0c9a4722912c8311bd5486e4188f7ea487490c7e64ccb911a3a6a8e1cdcd1a09393e64192379b3243d2913c921213132661858f7aa4331bac5cc8a9f243147d68fa8e72a43335448044cf59aa233d28fac319053e47228e5d1cb1ce53d165a48ffaa2af2c2c8ab51cb934228748e44cf58e7640227a1cf431ce53bb65c781451cc53d0e23e856d239142f671590b2a39b46fc8db91cd217a3d0c58c8b1b16563bb467a8e7723963b447a2827723ea486464c8d0f244e3ccc0708266a44f3d0c67a8e77237e46dc8e58ed11e8a489c58e8eed246e3ab472790bd23ea48640e391c3199634a490d8b2b193234f47b591cd16322c6c68792251cfa361c5a08c3f13f21bc42238c4b188e3b9c7af8639057608dc7e68f711982313c6488c951bce37ac9148cc9059e39546d290b6a453370c3968f7f10623ba2665cee70c7208dc7e68f711982324464a8f4aa3eb46fc8db8f4319ea39dc8e58ed11e8a09dc58d8b19239a47d46878d431e66038413351f59e862c747768cf51cee393c59590bd23ea332c91491c31dce18e411b8fcd1ee233046048cf3217a054c7a18b1d1dda3dac67a8e77237e46dc8e58ed11e8a29b491392371d5a34246a08e7d23fe30d469c8b2b17ba2f6c6258c471ebe0aec66f87731c2e406c62791331dad486e0728b91201144ce6e18cc8a3ff3d0c7768cf51cee46fc8db91cb1da247fc7a289f914da489c8e68b41149a34c46938f771a12431c8628ead17a22d5473991a31c6933d677692271e862cac58d8b19163a42f48e691bf236e33d4899921b0a5e39646878d431eb2373c7028c61237a22648458f3301c2099a630cc61109a44c4657914e9b9f343c5a08dcf196e21347564f5998c2470c7ac8cae9ddb3d0c58d8b19239a31847768ea3196e09dc8f68d0f1832483c776922718c232bc7518e73196e29b474f8e0516d647b48fc8d07231e47347a18b17199637e485e815b1d522cac7738639046e3f3491c91d11a7a3d7c15585831899306679980e104cd341e7a18b2b241e3bb485e922718c232bc7518e73196e29b474f8e0516d647b48fc923923a239dc8998583217a3bb47538d07088e3a7c907922718c232bc7518e73196e29b47028b6b23da47e467a815b1e6208dc5f88fcd183230747a18b2b247247447ab89f9239a31246258c471efe33646e680e519ae37bc6f58c8b1062090c77486e30e5a3e3a7abc58b08163d5a8fccd4323f147b69138c611dda32bc74f8e0516d63a8c65b8a6d241e39cc7a18b2b217a486c9148c991cee47448c791ed1a12464c8618d291a4e04bc7f98deb16ba454466b4e9f98c23bb47518cb7241e3a9c7a18b2b217a3a7c687922d168237bc70e91d09d3f3a7c73b8c611dda3a8c65b8a6d244e32bc7a18b2b217a48a464c91d1231e2d046938d089d3f31847768ea3196e3d0c59590bd2266486c2978d0f16824742913cf4316362c5c58c8b1d217a47348df91b7199637e467a92271ed63a7c68790cb23963b447a28277244a3d547a48f551c0a432c8df91b723963b447a28a6d04ee3d0c74f8d0f244e375c58d8b1916f22c748e68d4316ce46f479990bf221a333c8ff8267027e34745838ffb1fe62ef45d790071e06081c88282a52002433c6aa8ccc9e93486472c8ea91cfa359c6c38f491ece352c8dc4f49988a38146218c4b188e3d247b88cc1189e2fc437e8c851e9e38a43f78e0d0b1242ea7a4cfcd1e913d568e68f431d3e343c58c8b1b219646fc8db91cb1da23d1413b92271c9e42f45a091c3038e48646a18f3301c2099a865cf431d3e489c85e8c4316562c748e691bf236e33d46308e77226630642978e5921963d0c58e9227165639dc8998e9f19ea42f472c8d431a1e2c6c58c91cd04ee3ccc0708266a19732dc751914f23863b448fe8dcf17e21bf47a782cf1c1236947324dcf9a86343c58b8a4d16163fdc677902d20ca373c514857c9b9f02d421587dd237a431c66c8f771efa2f442f58dcf1582432a6e7cdcf16fa0a3274fcf43163a489c7b58b2b217a46fc8db921b2452326473b921923963b447278f45238629b48ff8e9f1e86489c59590bd243639dc64c9219237e46dc8e58ed12452393c8e191ff1e8a27e48e68a4d091a336274fce0516ce431469c8d411cfa47d46658ee71ebe18e415d82371f9a3dc47a78cc1059e302472a8f3f19e547fe58e8ee70c7208dc7e68f71198232448ff52279e862cac85e8bdd18c22f6c7768ea71d4632dc9138e9f1a1e2d047a782cf1c12303c60c8da51c453a7e9138eed1d4e341c2238c611d4632dc4fc8a6d241e39cc7a18b2b217a473490d8e771dce18e411b8fcd1932463c8f6919319b23ddc6e1859b1dd23a7c7aa8ee11e9d3a7e5368b411a62349c86290c716aa2f448d18f56993347d4665815b05a633ca913ceed18c23a8c7a18b2b162e2c7485e8ccb1bf247442978ea90a5e39dc8e58bdd18c22f6c90f8fd91c3a489c64c4f439e863a7c90c8ccb247647d471990bd02b6426c55682d31c4e4282827cd511f3944ee7a5865f2275389e5908b1f02be03841334f4b8b16102c8f5513b9efe336435386eb23d53d9e0538197070e) (ReplayFast.packedGroup 6 0x1b242eb92049e732e642ed91cf21894796883809896230e9c2ed8eb8a47b2e4c32f8f16a1bf386400b885d1cc944168828fcd1ee2450456c91051f9a3dc437884471d0a3a2c31c90dd0dd22f62681c3a70bb63c0a82cc4e5137e3dea882cd011c82489c8af8cab15b21ba45ec4d6b986242da8e7c16d06c243e45af4fd78ee63f5c8e751e996d224f478ac4ef217d489e7678fb2a39f1dcc70c8e271fcd3a3e7678fb29d5f04d428f8ec2a0d741ac7578ea719823dc47e68e411a023b3c7b18e2d1cd6428c6fc915f19563a3c374824717b13a3e7578ea719823dc47e68ecf1c5a39ac8518dfd19ba41ac6808e411bf2457c6558f63068e1ba45ec514d974a4532833c02723d541ae7578ea719823dc47e68ecf1c5a39ac85190251d5e3a9c6608f711f9a34047208ecf1c5a39ac8518df922be03846554d799cea0f7a67fcd8717bd46e68dc8fcd1ee233fc37884471d0a35e46fb91411d1618e4773906b1b1a12c474c506b9af2303460591b91f9a3dc46018c090de2111c7428e8b0c7243748af8cc51dce39dc8a08d1d15b237dc7358c9718aa313c67f8fa91ee63f3c7028da515d22bb4575906b17b230d45f8885d1c16419c536881905ee24241698f311a9a2d9c2588e991ace198c66f877307be38647648daf0cfa385c00b88c71dc239947248dc30e5a1c2c774904d1b7a3a3c84c91cf1b7a20645b18c891ff6408443783350932489c78a51cf8486473c385904d1e3635840438f912042066c63991e91f4216246b58fdaa39f3a6c70e8cdd1d52473c5cd8b9f1df5473e64b8c951922034c79791cf24064412833cda523723f347b88d790de2111c7428e8b0c7243748a08ad920d62f646068c0b22be331442e8e0b17e230d47738adb1bee2cbc64b8c95192233fc7d48f731f9e38147898f0d212e3d4c77b8b6b05a63cc42588e990cc6337c70c8ec91b5e419a77acb6b1e2624247a585831de947168e28fc09c432da478989090e623d2c77acdfb1c8a2e445c784411de934ee69d8e209f4b0d1c123912ea3bf182465a51e197562e9c72c51c59e3a42ea747cb671d4e325c7b98ef1221a3a9490f8ead0f1a3bb47474e2193a23dba835d1b91f9a3dc43749140a4530a5c188917ea0cf19f400b88c723e239942c1884d21321cb4774878d20ce0d6401c86c91e1e2f6c66c92291fde039475c5067a0ce3bb483551e389de11bc8bf4f618d1a2b72870cc851cdf12f471c4f0d992e32546488cb1974a2ea46588fcf17063c347528e6e9af346e47e68f710de2111c7428cc11af247ba67fd1b91f9a3dc48a086f1088e3a140708d791d16300c6048cfea07f40fc78d90e0a41b1e246cb4fd79916407267fc6391cf245928f8cc9519223c4c7b98ef1192e47c47528ed1221b2e0c7474d79a3723f347b886f1088e3a14745863921ba038456c8cc11dce39dc89f86e91af22f62800c415200244327f4cd6d1f2135e61a38247232935ee5fd8f92a133372c7b88447074a176484c8e9b14ee48466b08f909ddf198c85b51418de2111c74291ef1982302c6068cab22be43747458638a4633a2c31c515fa2be2b8471f51efa22639dc7738e8b0c7143766fc8cf7163a2c5c7738cc11cee30247544e479e363e7c19691e9a0863c6c8268f9f18e6435a59ecc89010e1dea67bccf719822c8c7738e77223133de6018e7922e146ee87e9195180e30148dd50fd98022ffc8ddd15f198939be62b8e6ea23344646fc4c19817e30627d4d1d7198238ec6fb4e07852621745f88c351c4a386400b89451cca0d9c7d551cf8d9e473a733c80f0dfa1cb47338fd29e9b04fc71b4cbb95462f7c72a90a6a10731ec63e8eff21062b728dccecf23713f2671590b0a1c337cc76680cf21c146e68dc8d011c823d8c7d9915f01c232aa8dcd1b91bfa2cfc7e48ecf1ec6451c7d9834717b145166f380271e59427629884b11e31399e6388e66967f3b3c59f90249f9346e47e4909ca4132c6c58c8e0e9bfb2c5c7678dfca1e71c2c7144fc99f8e3b3c7e44d219a4243ca8a3d147219d42767678f631c821ba43078a8f215e3c646fc8b1f1c5a39ac84e4f0b9c76433a7d9cdf9167f451c8514bd7986233964cb866319bd47764cb8cde9bfb38ec6744e2798fe31e480e51b99c4e46e2709ca8f1e31446e35590e49c4f3b3c7168e6b1ec6390468086e91956457c8518df8a47706d476d4ee19a724432714c39d1d993d3e5808ffaa3733b3c62d8e2d1cd6091c85190249d1f3bc4324909518ae3a3a75bccb705ee3adc75e8d55195933365cd8ba11ffd433e8518cdca0031de486051059dee425a5d7cc351a6a35047128e98a2bf457c71f4c5b9d9e3d8c5ec8df91c5a39ac8514bd9a2be2f628ebce3b226d317e6d791cca37f46fc62f8c5b23ad3d2657b86529eab21c4865cb9721dd38761a78ff2a3270f4c77d4f8f9ada3b3266bc8b3216531265cb91529eaf3d1c5e38e44989b3a6c7e651d19a9e3fea91cc58b08823c5a683c47d0ada3c4a8fcd0670f2543a627490e89d3f34946918ffaa41f35648174c1990ee1e3475551ed9c5632d28a7ccef016944c627e8cd8a47f30dc7358d351a8a34e46a08f2d1c9248fc74c508b96162d9c86290c31a52349c0978cef1fea3c0c630cb99201d45563418b0b1a52349c8aa8ff69b9f350c85f4f59943a26847894e59943a44ce4d091ea97b7)))) (q (q (ReplayFast.packedGroup 6 0x32aa88fc58f1db336447c34f39831a46f2898cf7314da325464891309def30d414986631c9944c65b39066a0cb31546278bf1110532667528ea72372399c7688c0918063bc464c918f1cee275c8b24c999ee629b464a8c911a824212778cf6b1ee629b46fb8c95192230246018e991cfa463c8b28d432109399e5c18f06a21b3a947b58b83243e3dcc64a8c911bb6354c8ac8ead097a3ef471c8fb916c643bc19c8e7d1b0e4662658cdf91812300c90b4f739ee63a9464b8c9519223c4c6588ed0a2b32e3c6a991589e5739946168e38a093320c7e0506b9b361e2465e8fa58ee23e1a8cecc3323392f6666a8bd8a3af37e48968e6b214544d66598ea30c9137f66fe8ecf228d46de6808e41198a457c7678fb2a37f2e0c8df922723713a9621c8ea518ba3dcc8db91b9212a3c02752cf73236e46e47528f009d1330247938c0322c13dc65568f279ed63c9a7b9cf731ee23f34744913523ad2b8656f8adb151e2b84857514199aa2f648a08cd511122f628a0c78322b93c666808e412209334e85680da9f972cf4734517b970645ea7b1cb1b1642448e8919118a25b38b47458f30a46348c47548ee71ced489e66d909322db315c76a4f0580de3c1276bd0971dae3cbc8b6509786220a5c8b6522b973248aa91dcffb045a3dba8a2c587228a3cb4646923a9ab3356463052258bd627e46ee92251ecd453e6878b0b091a286c526914f1785489690c8f7f244a379a842cb75199e4214862503f8e4a40fa920cd81248133de3538f02a32334e48c84cc1908e3c4a7a8cd45199e43140138f02a3731bc42238e85237232547a88cc1163a2c9c745863919ee3b9c73b9097244e2f648968f5123721bc42238e85192a330407091eea25b091c89f5227a37232547a88cc10de2111c74286e923dd35e66bc8a18a12f46e464a8f5119822c9c37884471d0a2c74745863919ee2c8c84b9227225a3d8c7a886f1088e3a148dc8c9519821ba48f74f63868e2f62800cd392001489e7a886f1088e3a148dc8c95198203848f74f51a3723d447b88fcd1a0239049138b2d1ec6489c7b88fcd15b23a3c76786e917b203841238e3a9ec732ac8af8ecf151e3d8c7e58b1919a63c62661ce2d19c538ee71d9024a44f489c7b88fcd1bfa3b3c8a38e8f15b2330c5ec914101c2489a8a0c347167d452625a914899871ba491351b9a372330c7e691411ee1330e6618c05180e46e4655915f1d9e3eca86ec1971d5946e666186f1088e3a14745863923723f347b890dd15b21ba45ec8c0919823b9c73b8b1d165a038412391389623228465a51b9a372330c7678e2d1cd6428c12380e120493ea66db90be9f9f025c5268ff8a3731ba462d4e3b9c76428a661ccc3244f45047b88fcd1a023904655922722bd47c65cb8ffaa46b2d9c7704cc38de2111c7428e8b0c72330c86e8ad90dd22f6491a91f123723f3c7d48ecf16223e946fb8ee710ba30d46298c4f17e21ecc7e6906b05a63cc42588e991b1a198c712877307be386475a8e031cea3c6c82090432092005c7328e230e5a11c47748f2b1b8616cc33e8daf1bee39ac6018ad921ba48d47b98b091a3a27e468c9157212e443442e8c351b6e088450c8e490e16399a886d10d16ea3bc42ec8535193144366a6867d1b5e37dc42e8c351cd60bdc53690bf1a5234e4724870b1cce11e45a48ffb1726284c8868ef09e573a6c6b08e7f1f3600ac0cd8d6f209a399c86b8a1918e63e8485c510d8bb23af27d2c6f1088e3a147d28cc09de3325c778910d1e563a92588ccc30de2111c7428e8b0c722c446018ee71cee03848b24b118de2111c7428cc101c244b2833d1db1a8a431466790669ea72a8c4e49020a12f337473c8ea89e1b31bc71c4eb99c9239aa8f8ceb323713d167a2901c99873dc47e68dfd1d9e451c0708b3f068e3dc47e68e8f15b21ba45ec4fcf9f9e1bc42238e8515b23a2c31c8cc323e23ae47868f711f9a37f28f8cdfd1f9a3dc486e92349f9f45047b88fcd1a0239049139105a2be32aa75cceb9220a19f41698daf0f66330c58b8ce91cd62c747448fcf1a2a1bc42238e851d1618e48dc8b091bfa3b9c7168fcd1e623dc461a8cc11922325c8f89097149a3d4c8168b110a86419474c8d8d1c4a3b24463848d213244c2832cdb31a824882898d02d22613ae666186f1088e3a14745863916563b9c73b80e122c935f65c987d123813c367b98bad1e1a33027b0cc5518a23d82661cad919863f347b886f1088e3a14745863921ba48d47d48f731f9e46e45848d1d220a36bc6be8bf11d721ecc16983471f4a19f479890cf19ba33048f88d4d1cd6324464b8f0d1e263b9c73b90971d5230d442e8f53162241941ef8e19002e388c7328ef70e5a2e4c5ba91cf1e72430c69a8d411a7235146db85011d32392476c86630e16391a75cccc31f9a3dc437884471d0a3a2c31c8eb901c244b275cccc118063b9c73b80e122c9419661a8baf1e722db474c8d8d1c493ce679c90651d7148d637884471d0a43f48978cc1181630345b7d15f198935f675991b8998744146618d7ca45f31fc63d80a2a30731fc63d847899873b3c1a391469afb038459f520598f631fc6b386631c4e15ac23c4f399a9a2c2468e8ad91e713ca6331829310ba30d45f886fd1c3e388c86f876b1c9a0b1479450659a9a2c2468e8ad9199e1a9c1d39065239e) (ReplayFast.packedGroup 6 0x493479188bd0f1230fc6428c431596080c7868e830b1e32d261fcda5187d49367528c9519223a9c8dc8e671da23c8c7b98a6d1b5e19540e3918f20ce2db47b58e05151e310c8dc8ea70c92302460185b301c22c348b28e691c3e39f261fc85d1c45421624f9094a26336bc0e39131231d3c8e75391b91e0e3c8c8428c4323723c047538c55189e30346059095097a2fc437e8c850c0e0b3c3f7905f1d062a3c7e08e39015a30fa791d0850dfa3a948428ea72372399c7688f011ee632546488f07212a3c8c6e9849f249a476a791d1b91d4e3c0484a9085097a3c8c75391b91e0242547839085188647ec8868a8f15ca2a3c8428c43192a30246398c7717ca2f8c5f09055151e42146218c95192230246128c2d1cca1dac00b82031e3639d48208d0b1c323a0c844864b1dee3ef45a182d31f7242e46c88fe8a0ab38e41a290571d02395482a8e0920ba39347328b4318460b4c32590b91b063fa2572cae5184a30b442e8a971cfe0d1403d8fe11f7a3cac42e8c43192a30243d98e650ed639d4820904d0c961c2c53b90b9070e436a795cb4305263cac77b4ae5951e42146218c95181238e41a28e5520aa382482e885d1dee2a5c5a187b305a639945728c230e1642e4325510d9d4a3c9c8dc8ea70c92424c7338ed11ee627e46068c0b1812300c80c8cc50ee6182429b915f1f7a32c46ee8e771dce18e47458e3113da12342ec8535221a33647b39097231d49366a991c6987f1d9c5864f0da022385c6cb90649e5738047324e7f90ba2a3c72a8e091dee39943d98b429fd33fa47d04f239d4a3a9c8dc8f07192a32447338ed1210a310c78090951dbe476c6a98b9723f63dcc6fb8c0d18163c8c7528b971d4e46e47338ed11ee632546488c51189e3a2c71889ed22a6374c4388e7f23b53c8e31c8ee71cee32c45708e3f198a32ac3b390ef097a21747918dd30672395470c8e99068a005c1498f2a9dbf3144627849f1cff22f47db862504d639447438fbd18de3cf27b0cea5192a3a9c8dc8e671da232447b9922b1bce37ac29a858f19023dcc4fc848d0bb23de44188f611971491e6c690b2a10f3dcc64a8c91138648648f550859d4e46e48428f069cdb3dac6048c03096239f40709164a10b3a9475391b91cce487c75691fb0c9242146e183670e5a424c7528c91192a3b447a58f73121239b47e68b2f028a3bd47228e05238e356c6ab8ebb1bce01946f550859d4a3a9c8dc8e67243e3ab45c78ed11ee629b46fb8e6b192a32446068c0b1812300c8428ea51d4e46e4733921f1d5a2e3c8fd8f73181a302c71890871d4a3a9c8dc8e67243e05147565087a10e454a842ce8b0c7205147738e7719622b8471f8cab0ece43bc6948daf210a44b41699246a10f07fc8438a8f20ee036a843cc55189e36ec5638cc8994b32546488ca4a4a319b42208df0a48b379c3368deaa3f73a9475391b91cce3b4490f8f731212192464a8c9118aa314c62791fb248a2a3c92891db210e49449228bf123f631546298c4f0dfa32145868dbb1cfe3b7c44150879d5a2e3c8ac89551b760fd473f8e0512a22dac83d8cc91b860d9c6fd893721252c367528c9519223a9c8dc8e671da2476c6a98f73161a374c865885d1b4a382a586cea5190a1bf46218c9519223a9c8dc8e671da2476c7809095161a3a9c8dc8e67243e182470b9212961b12f471c52519d4a3a9c8dc8f01212a399c7688c53189e30246018ddb1b3a494424f8c430dfa32145868c850dfa310c24f8c091806254428b81411ca2416c8438cb51e1a0b9c45e8d911f552c367c98d731ac2462c7b388bd161a39447374b0d82723eaa928d245151e49446c78d91161949467528ea72372399c90f8ead1b3a3c0484a864918a2313c9288e03187e314c6ce8c4f1f26358473f92451d4e46e48fd86491bba49349228a8f0e2a2c346048c031c0d49369269092987f492c843897f187e3a946298d9d189e3e4c6b08e7f248a47ec75391b91cce3b4464a8c911e96493261fd09306ce3eda928cea51d4e46e4733921f1d5a36747809095192a32442dd853724a230fc61d924b19fa36bc33e8c98a4a33a942dd879723f63a9c8dc8e67243e3ab45c78d9d248a2a3c78090951da219246288c4f24a231a44e48ec71bba3b8c29b8c9519223a72771d1c121260d9c77184b11b5e3bc2928c5370b761dcc6ce9245151e32546488bdf1f0e3a74586524f9d3230ec5ef524d9d4a2e3c5478bf11d4e46e47338ed1165e325464881451dea47047028c3b052611c486f9162a4973b1c6348f86a49337dc2588e98a3833dac7b989091812300c2c191c11cfa491e07091649d3b0b4c33e8cfc961b12c47b58c09180639f40709164a48b3c9c7528f6b1d4e46e478091fb212a399c768921f192a32446298c4f181a302c6048c03203233146ae90770ee616ec8af895101b632c473f8dbb2426476c6ce8f931ae6358467989d71cfa30ec4e490b118ea3e62786c49f18861bf46428f0d1f31484e7528bf11ee631546278d5322b221c475690cb0dfa32143034b4389622d0a791cf731bee354c8658dd306723bdc74c51c783ba432a892cd531ea947ee7538f07237147de745850b19712d0e7b58c09180639f45a191649ec3461c05e82451c223d82836cc45181a302c80c8e430ee642ec20290b096873dac6068c0b1cfa32c45708e3f01c2)) (q (ReplayFast.packedGroup 6 0x30b46c38c391ee624243248e631dda2d8c5c98e691c0a2a8c3748a8f20d9491664a8c912489419e7528daf227639dc6168ea72372399c7688f7314da32546489067185a361c5865067a31e419c6c78b0c962332145884b0d9d4e46e46168fc3187a303460586e9151e369480c8b0c9f6b3a9c8dc8c2d1f8630f46068c0b1c322f7c83b4b0d8ee642ca8e0cea51b5e44ec73b8ea72372399c7688f7314da325464891c1150222f4586918ea3833a946ee8ea72372399c90f8ead16ee421c1cd8c979ee624246fd8c971726381289dcc0d19622b846058e3f0dd232aa616cf6b181a30b473e8cb115c2302c71f8cab1bee1ba45ec52499142424a67acb9119e92c365b99066985b37dc258868124992ede15590ba9a772d9469d52159d4a3b447b98909165e32546488e210e624854702524d9d1230346058a8f1cdf443c6555097992a32444e18a9f23d53c8e3db8e1c9bef3a9475391b91cce3b446fb8c95192230346058f231b96425c73b8cb115c238fc6558e6f23b6493474c8f071a923dcc1f08c951922354c19c8f9d1eca2efc6f58de7176e2bb4877524d9d4e46e4780924d18ae4252926cea51d4e46e4733921f249a3ab46218fc3181a425c73b8cb115c2302c71f8cc5052630b492387731c2e19247348c85161941961f0810110e21d9c3298f471b7a41927e1cf01058a4252616cea5181a425c73b8cb115c2302c71f8cab18063a9c60491651a22325464891b91cce3b4473791db1a963314149921f249a3ab47918dcb1e023dcc13b885d1dee198c84a83df1d92395470c83c5068a005c6168daf10263df47e18dab09324132832cdd920a12c367528e6f1d4e46e4733921f249a3ab460690971cee32c45708c0b1c7e331437e8b0d1b764192737cea51d4e46e4733921f249a3ab484b8ea71e02425424f8c43181a39dc6588ae1181638fc6628df71cde30346588ae1181638fc2588caa9cdf3a641498d8f11a642dc72a8e19068a005c37e885d185b310c7328c2d1cdd49369268c0d212e39dc6588ae1181638fc9248caaa49b46e47538649249a424c60690971cee32c45708c0b1c7e33141498c3b195630246018bf106ce21743318e65002e386466f80e122c9493675290971cee3c8c6e58ea72372399c768924d1b5e44ea926cea51922325475391b91cce3b449268b2f1dea381264bcb6b1ee624247538dfb171e3c1a926cea7210e46e289dc65f192232547a58f7313f230246018cd9227629348bf5087828a3c1a84bcea723723c1c7528ea71dce18e47459097210e38c48dc8e67243e49347568f731993356c5c78901210b051487750979d4a3a9c8dc8e67243e49347568ee70c723a2c7688f73121219245978c951922370c39683671972424c7a58f07028a3bd47228e0500ca471c6f58d571bcd421e7528ea72372399c90f924d1d5a3c8c7688f730c9232546488c0d1816421c84b8ea5210e3a9c8dc8e67243e49347568f231b963b447b983e11212192464a8c9118aa313c6068c0b1e9642147528ea72372399c90f924d1d5a324464a8ed11e96421c77386391d163a147918dcb18a6313c0b389a51b3a3a4c2c18cc91d963e6c6b98f071d4a302c7538c0d20ee2a3c70c8c91192a46e47338ed11e96325c5c38b8f20f2470461d89c917bd33267b9890902023a9c3248c5518a2313c06d82b720ca33246448e6903ba051472286531baa36f41418fb5197142168ed908520ee036c8328cc91912197c90c8e691bce25547ab8deaa12f424c3c491db212e0b3c82f8a8f24263c1a84bcf731d4e192462a8c4f20ca33246448e6903ba4562922c73b2489484e3b39158a10b3a9475391b91cce487c9268ead1ee62a3c842876722b142167538f072371421e7528ea72372399c90f924d1d5a3b9c31c8e8b1d0a3c8c6e58ed11ee627e43248c95192236ec0438e69171e45640a291db21de1e244d28d5721263a4c6f38f4b0b0637ac0888daf1efd49367528f231d4e46e47338ed10c9232546488c0d1816493483b80db0dfa32148329087212642143c4921323b542168dc8ea70dfa302c606924d20ee036c64290651cba0dd47838b871b2d421e7528c0b1d4e3034926907701b61bf4642906517e231546278607198a457c80c86091fa2310c77386391d163c8c6e591b91cce3b4464a8c91210e3a947938c851d4e3b9c31c8e8b1b9646e47338ed11e02325c6048c031bb6421465a8e391bba3d9c8c790971c1638c404384bd18c5421e8ed9087242638c46d78e0aa42736ec75391b91cce487c3248087242639a2705cf271ee627e464a8c911812300c29a922b22ae379c7198deb22f2426a926c6fd151e310c7538ee70c723a2c7918dcb23723c047b982f70c9249348498e0b1c0a321489890851cda46e47808ea71dce18e47458649249a424c7058e05226242146428dd71b4e366c42e8c3f010e38c46d28ec51bba3d82736ce691e1a42547188167097a38e41a28e5522c639b2705ceb310ba36947054f0d87ea346429a8d5b1d7930fe6699064a2633a9c8dc8f012262315c84a51319d4e46e454786491cd20fd458650859d4e4212926d24d190a2a3c6218ea71e4646e47808f7314da44c445e83530f1236bc0e3918f16ce3b847af8d85187e32146218f0d0b1e32d46d290bd1cd930fe3049085196944c67528ea72372399c8988ed0a49b) (q (ReplayFast.packedGroup 6 0x40065b390009f9f2c2c6878fce99af363461d8cd69c273c4470951bb964e46ea876cba121d943ee58990fa9a432fe46904c7d98fa2fb46df4b7f96fe2e7c6e24caf9e0232bc84a4ea39e023a8c84a5029995e19226c1cea30c91391e6c28e46a47f3b9c91f4cb38f7e32ca920cc312481471662091c4a40b30c490251e78622479a88fcd9b223d438661b90e09d5f2c1475750f39b0643ca5edc6cf17b548e65b592389c3f30f470f4f239a2e3c8a70ecd171c3945565cc91549e6b11bc79a5199986246628a8cb9122a1389661d8e24a3232d9c8c84d59896a3562623cc470ea5393e3df8e4ea22340a488851279b72449a88ecc39223940a68148ae0a2bb33548ae50fd99aa43f2648c84714a617b47df8e531e7946a67e391a9213d3e3e7c78f90a42f485c6fc4c9597ee2fe4766516d996245b475251d3a372316462e91d29e0f32c43248ed51bde31747514df78b0e44547604e3f9816433c7738e9898172c5c7738e9919d13c0678091b998be46e273ecd45036a38f2814d02716322c7c85091a997fa426a8dacc311b0246d28cfcd45218147c668f91f09cb706a46fd51979aa639a289ad09b1c65487657e8af91ff5472673988470f7e4722659cd991906462a753cea7170632cc76a8c5d243a44d28e8cea7196644d48d591d1196d458675391349faf3a9c7eb4f279e4e458277ccea719663be43248b6318f23a8c65b91971cb607748cf8d5721de05146428cae99e73c9c6794e919d4e1bc474891a921253a967538e5a9d5b3ab47525115a22a3a927b8cf71205137067b88dc0981f3a9c6074fd59d4e3f5284dcf2721353dae7b58e7c9fc73a9c7f14fe79d4e3f9a7f2cea71fc9414e7539052a0473a9c8114fd99d4e3f6284fcf71213d406e753901a99633a9c65950a19ee24282768ced11d49453614b8311223143767528cb721ba3c4a7b3cea51da23d9c7568c4b1959311e6238197014e4532606cba5175244828e6ca0f125644627ffcb0f16263ffa624cac718913a9e7538daf23993a9e75386391dce39dc6068cb115c2302c71f8cab1bee1ba45ec4ea79d4e46e47838f271d4a32546488ea72372399c768912523b630b46048c031bee47045ec924d01c233cc6c68da5181a3a246058adb1bd233147458f01212a272446990b50ee6380c6298e311ab63a947938ea71d1630246018df723822f645978f73249a03846798c95192246e47338ed1224a476c6168f01212a27246d28d8d181a3a246058adb1bd2331446990b50ee6380c6298e31243e0bdc32491c7210e1b147568c3d1e1a424c1a988a11dbd314e6298c4f1ac236740b38f92a24b37dc8e0924d15da2cbc7b991251d4e3c1c8dc4cbd9b4632f2597cea51e4e37dc8e0924d17b23a9c8dc8e671da2487c3248b2f192a32446048c031c0a3f0c75690871dea424c7da91db192e377489d835301c233ca64bcea51e4e3a9c32491b91bee47049268c951922399c7688e05243e3f0c7568fb523b62cbc8438ef521262dac5ec8e8b1812300c64b88631972425c7528f27181a3a246058df7249a2b6c6f48cc5056646e45b58ea7210e325c6e18c2d192a32447338ed11f6a476c6c78649165e3bd4849866318622f646588e771ee629b462a8c511812300c38a89dd231e369407090b719e60f7c7648f1b1c22231c56e8fb110862f946d78f911dc235b48798f5ea12f44ec1a980e119e544ee7528c9519223a9c8dc8e671da237dc8e0924d243e3f0c7568fb523b630b46c78ea72372421c6188f011ee63c1c84a8b8f0ece43bc4e491991a6e3e967648fa49f6b3a9c7b992131e0d3f0e7538c0d1d12302c6fb91c1249a2b6c6f48cc5185a198c61891b91f863ed47538c85237230b47e18c311e02192472a834522763a9472a83451d4e32148dc8c2d1f8630347448c0b1bee47049268adb1bd233143318e671da2325464890971d4a39541a28ea7190a46e46168fc3186238146fb91c117b2399c7688f011bb63b5c25e90949daf3c9c6588e771ee629b46048c031c723eec6e18ed6a12f476c84b86b920ca370c8c391f6a0cb3c047539065097a4252832c3df1e023dcc7538f0720ca425289dd093114238e425e90949f6b36947264ed79bba3d9c76b918e9977363c6cd8cbaa3833a9475391b91cce3b443248c95192247048498fb522763d2c8439214a2773a9475391b91cce487c7568ea51f6a46e475386492382424c89d8e771cce3b447b98a6d192a3244652918f2406158c8628d35161932966168d871619419e6428fba9f6b3a948dc8ea70c924704849913b1cee3a2c6168d671cce3b4490f8b6116ee2da45b98ead1c0a463c7e18c85188a361c7da8ac312ce419c1cb818f19723f6c6528b73231e2da47028f73192a32447b386b9144a4892652d0bb03623eea833cc2d1b0e3ed44b38ea723723f0c7808e39097a42528e0cea5227639dc6168ea72372399c90f91c120ce2d845bb8b731d5a463c7e18c851142361c65a8fb512cd419e6058c0d20ce41dc3748a8ea0cf3a9479382b715863a9c8dc8e67243e419c75691c11b5e44ec73b8c2d1da23dcc3ce8c091806421c1cd8c97194a463c61c8d871e4a2754922906d160a1ba416b8ec3151e33cc57d8af1215d41b66ea8e8b18aa314470284f50f1a32e44658adca48b3a9464a8c911d4e46e47338ed1210e0e6c64b924523b6) (ReplayFast.packedGroup 6 0x26047818ed11cae22642c3906f02e635348a28f2d232235146a88f5121f6430459c8e7b16622cd45accd3316b2403a73dcc5f02ea32dc88a8c5322c2111c7428e8b0c723b9c73b8f7313023a2481d4c6182ea32dc926911513023c0c768858720de38145cc8c6118be46e473d8fcd1c0a313c0ba8cb7249a44544c08f0318a645842238e851d1618e47738e77214a360c0b9902b206a448c6e5911f1ab2340c5da90930f123a6c4f691491cce34648884d5998be46e40ba8cb7249a44544c08f031c0a39ec7e69123223e372c6278c5322c2111c7428e8b0c723b9c73b8d831cae215c8378d591d361e244d290931eb612343758f7919b2139414b913898c345147968d451aa2318441f8edf0ae643c48014edf82ea32dc926908f130641bc7ce88712005447e8dc817518a632dc6c1911522c2111c9268ed120de0d4c0b390931d3647f46ac512398be05d465b914d189e493488a8c5322c2111c7428e8b0c723b9c7e189811e0638145cc8e77214a3dcc768906f1b72448c6fc902721463a64618911f1d5a3ac476f8b0b01363a2467d512398be05d465b924d222a26047818e051732313c6299161088e3a1474586391dce39dc852914d1ee63b448378db915c2448c5848b051616026c9248bd922223a6461d911f1d5a3ac467d512382ea32dc926911513023c0c7028b991cae3dcc875914d02e635348918b611c6e34748359248a247317c0ba8cb7229a313c7e1924d1da23b6c62991231dbe3ab4642884704320b7c7dd83450c12259c72a8e8723323e1c6cd902099f733ec5abcd29201d41ae6188e989dbf46e473d8fcd02ea32dc926911513023c0c7028b991cae3dcc8758ed11db6314c6c19161088e41bc0b98d4d16ea3ac471b8d591a5e347c74d8edf1cd2424c551831920d5448e0ba8cb7249a44544c08f031c0a2e6472b8f7321d6313c8a681731a9a3a648519025223e3ab45ba8e371a3a4926547910521fa459a88fd1b91c0a05d465b924d222a26047818ed11db6314c6c18c85108e0b7c88f8e691aae3a8c76f9249243d447e2c7911f1ca63eea7e1cd911b1e409474c90a29cf7317c0ba8cb7249a44544c08f031c0a2e6472b8f7321d6313c8a68d4d1a0239047678fb31c76330c78c915f186234745848cc51ffa198c5b98e7b17b21dcc12383472035313e8dc8175196e493488a89811e06314c6c18c4f1f86355c8438e689f8705d465b924d222a26047818e571f86343c8918d0f1a8605d465b924d1cae22640b989811a9a48d48de90fb177234cc5ab8ff8a24738143418b0b1ff13f0e62f81751ee632dc88a8c5322c2111c7428e571132423c7e18de322453f0e8dc8c5f02ea32dc72b88991a8649347688bdd1d5a44544c08f031db6314c6c18f7322c2111c0b98d4d1c0a3b7c8498fc3217e431c5a79145162640ec8768d131a222a3c8db8fcd1d361e247f650ed82e62c4c4508175196e3214629908f1a6643b42d78ae318be05d465b911518a64584223908f0cde372c3c48f7d1a26344474d8a8f1f9a46da571d21f1d45313e62f81751ee632dc88a8c5322c2111c742908f1256283c891cff122462b82589cb0f162634ca744cb1f1d113f0e6a681731a863f0c62781751ee632dc926906320de400c68f8d33161e057c3338ae29f8705d47b99115211e260458990ed044240ea627cd1d1a2234ca76fcb9902ea32dc9268ed120de47f4375900e9fdb22846428c53196e3a8c90fc49f1921453662f91b902ea314c65b8d83222a45842238e85249a3b4472b889916da35042588a8f1d1618e47738e771d4645348ae90fd220a487c8498daf23fe2f748628edb1d5a37748a285ed093e3fb44b591649fdb0d4c79e87711ca23cda90fcc5f096245348828a8f21fa05d465b924d222a314c8b084471d0a3a2c31c8ee71cee35045b68ed12452482a8a6cc5f237205d465b924d222a314c8b084471d0a3a2c31c8ee71cee35045b68d831da2453462f8df902ea32dc926906f2006314c751911522c2111c7428e8b0c723b9c73b90a509622a3c6a08b6d1da2423c4c18e571132161c90f8b171d5246c42dd8fed1766333c7898a0f204e3c348a28f2d2182354c19c8bcb1f193fb662f8175196e12c45478df9249a44546299161088e3a1474586391dce39dc90f8b171d5246c48528ed11db6149c7f68a0f12d2409a7f6c17518a632dc7518d4116da49347688e5711322f7486290bf1d5a37748a28db714a617b47f6514da12645349054f0d853e36646c883532495421e6298cb718ae3a8a90fcc5f02ea32dc2588a8f1a8249347688e57113245c46008bff20ee259c6d791ff17ba3b6c79b8eac9ee7317c65b911518a645842238e851ec63352882cc07180a4412597c353223d314e65b924d1da2323c6498f129d134464570524da3722e0c8e0d1d3235f360c8d78ea2980734546994c09991a3b6c7684c2d96f62e042b351259d4e45ee5d38bab23d53c067808c5d1d4a45ec5c18cad22564582733c7ff1a2e3af2752d1b918ba315c7348ea51bda360a84ac39701e23efa6b9cf3d1f0e14346b98d7aa26b2c7459191349b8b30cc62e84bd2046320c0cb8fba9b7f2f648af834b049632a267dcb5b16a633ea790cdb91bae3c828a4cba5174e4522762cda71bae3b128c2cc37072e46126e0cf11151e37027aacd5303ba3d52791cb031e45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c7bb8d051b96370c8c54f519e5a35147a8908f218e2d3c5b085010bd22f4473d90fb1806381442b8a4d0ae63dda601d09309d226844508cb50c12462487a8a8f1a6e300a847d1b91e5236bc0ba8cb7249a3b446278bb31e26457c6458e0518a6360c84789831cae226488a9063130235147a890c716a62d842808bcb1cf63e3475f8d371fee373452690931342228487a91de97bb3ab45ba8eb117262f748618d250a0238dc5858e7aa3133b9c1a286091caa37d47358e991dbf46d4724511f949a3fda905cc5f02ea32dc9268ed1189e2ecc78987bf1e5236bc645911518a645842238e851d1618e4773914d1cae2264274902b1142393c6a18609218a47b65b08cb49e53317c8dc8daf22be38140ba8cb7249a3b44627911518a645842238e851d1618e4773914d1b06423c4c18e571132161c83189811ba635648a28f2d1a8a3d448638b5316e614045e58e7b1f1a3afc6a98ff71cd229341d690931d32302c851852f201d40ae7e18d9919160a7c27492370ee623442dd8f891f0e0d4c460902521463a648cc91b51dd5457e6d791b918be05d465b914d0b0e49347688c4f1cae226473e8f2d222a314c8b084471d0a3a2c31c8ee722be39ec6f18fc31cee40ac7588ead1ab2360c4c08d03212637745d98f131b322d9c852806d199e3ca462f91b922be05d465b924d1da2313c5d98f1320563ac47568c8318a6360c4c091151a06424c6ee85871cae226473e8f2d1b3245842238e851d1618e43b885bb1d9243d4186923f219d3ca67c38353204e338479484ad17b13ca66418e77214a40946708f2921460c346158e99246e370c61e91dea2bf46e462f81750b0e32dc9268ed1189e395c44c8e7d1e5a40ac7588ead1ab22ecc7898c8318a6360c4c091151a06424c6ee8d99025e2d9c8b084471d0a3a2c31c8ee71cee42948a69063165636bc6678dcf1a6a349c8af8b031fee373491b85bb1f0e0d4c81391650dd244128afcc5f02ea356465b911518a645842238e851d1618e47738e7718c2301c60289691cee4294813902517b2457c8518c431026331474c91ed17bd40ae6278e57113204bc5b38daf218531865958c0b242e45945ec83531f4a335a927ce77214a409c8128ce117b2428c92790fc989f05d465b924d222a45347688e57113226046a68edb1e06313c6308b672056482c5dc911f02ea32dc926911513023c0c9058bbd177231845b38ed11cae22640b98d4d1dbe318472b889902ea32dc926911513023c0c9058bb91b5e3cba76fce7b166a2cdc8618bdd1a4a3d3288fcead223e46e40ba8d5918a632dc6c18b3501ca3b7c849511f9cf636bc797520b98c22d9c0ba8cb7249a44544c08f031da2395c44c908f241639ec49e9123223e36bc8dc8c5f02ea40ac6ac8cb7249a3b4476d8e57113244544c08c61241639ec8a68c4f18a645842238e851d1618e47738fc31cee42946c18f2f1a06424c8c48c5f237205d46298cb71b06260492691151cf6395c44c8c611e5e340c8498b67127a42fc8158ed11db645346279161088e3a1474586391dce3ca41a98ea318be35644238cb7222a314c8b084471d0a3a2c31c924d1da2161c2f68a531e7a1dc42dd8ec91ca22cbc6148fbd102648fc8518df51bf22d645475189a312317c8dc817518a632dc6c18981249a445472b889918c23cbc681909316ce24f485f902b1ab23b4476d884722c2111c7428e8b0c7201b42c383531e120b7c75185ed1e7a1dc47648e51247e3ef48518dc3102637e46158bd8a313409c8128ce1214643f474c8c3d17be39541a28f36a23f3ab47588b912019403e6fc8bd896b32c045ec4f2998be39dc8529027204a444467090a3160243f474c8f2917b1482e8dc902b18c22d9c6278175196e493488a89811e063b4476d914d18a6360c72b908f1a9a482c62f91b916562c5c0ba8cb7189e493488a8c5322c2111c7428e8b0c723b9c8158ed11db639dc8528d83052e11bc849831916b2403c7588ead1d4617b424f8a53223e46e462f8175196e49347688edb2056314c6c1829721260c642378b2b162e4534627911522c2111c7428e8b0c723b9c7e18e77214a0d1430489671caa3a1c79e8353204e45948c48bd923623a646218bdea23f2cbc6148fbd1026447c5ec520ba41605d465b924d1da2395c44c906f1d622e445ab8bdca4173ab46ac8edf212647f49058d291a4e40345ae8ff89ab3314c65b849f1d453b7e62f8b2b02ea32dc88a8c5322c2111c7428e8b0c723b9c76f8c5f23720c645958175196e44546299161088e3a1474586391dce3f0c6c18b63185232047348d1f05be3a8c2f68d592292395c03681731b86204c5ec8b031c6e21bc76151499f7a0d144b38e551d0e466479e8e9906a6452276fcea31ccf317c18c8fc31cee17b45298b2f068a18244b38e551d0e3cf41a9902522ca428c8d88e99187a2f7a8a4d0a32049356673b90a5223f409c4b49216965f30dc7dd500f98be46e472b889902ea32dc926911513023c0c6308b6722463b4476d902b0632314c8b084471d0a3a2c31c8d830b0e41bc860900f16c62e545c88e691d5a3c2416f858f1f760d144b38e551d0e48fc5979188a24734a45da90c096b305d465b924d1662445463089811e0641bc6a68729072a105487d8b591aae400a5acd06f16b205ca815cc6116ce05d465b924d222a) (ReplayFast.packedGroup 6 0x3f3465b924d1d1618e47738e7718a6360c768911f212647f48278c5f15fa111c7428e8b0c723b9c73b921723621b345658da51c45413e7949229209e302473d812f1b9a327c35590c3230a3a6c83892430bb202d466c4e7b98be32dc9268afd088e3a1474586391dce39dc91491671da247f47028b670b0e302409790c3113241c484680b51cf6351491f8f2d1c9e1dca73dcc5f196e49346048afd088e3a146428fcd1d1618e47738e771da2161c73d91b9190a314c65b8d83249a3b442c390131c2e393c3bd86071e5a31f435c91871ba631948cb8f9c9cf716ec73d8dcb14361ae42ec91651e5a3a6c6ac8d9d0f7e3b6273dcfcd15fa111c73d91871dd2490c90d504f996e493476891fd0b0e3c4c16f8e391ab23cb46a290c5209e423444c504f996e493476885871e26379c16f8e391ba6356479686b9209d39ee65b924d1da2161c6e98d591e5a3e74707cd531d192dbe62f8d011c823a3c5b7511f902632dc9268ed11eb230d46298c851f8212f47514ff998be46e47028b67196e493457e84471d0a3a2c31c8ee71cee42947e38c531b063b442c38c0117fe2cac87e8cc520ee40647a891b71bf2036c3b9893d21463fe4756923f223e374c6ac8f2d228a43040b6889920e2423405a8e0f221e39ec8dc8afd088e32dc75686fd17e63f346298d8319ee26a47ce8d551aa630547e58e9a99ef46e465b8c531b0612b48494e7b9cf632dc926911506221ae466c8f7f1f3a2eec67b4e7b895a424a7fccc5f15fa111c7428e8b0c723b9c73b8c01198a2ffc8528fc71ff246e46598cb7249a3b447588e0516ce314c6c18e7b06c2424483c8583095a424a73dcc5f15fa111c7428e051d1618e47738e7716563d4449e8b671b5e430a7fcce0f221d41e66fd8b8f1d1932ce0a28e8c9c1f317c57e84471d0a3a2c31c8ee71cee2ffc89e90a51f8e3dcc707511f98be2bf42238e8518022ffc74586391dce39dc83b8cc5227a42947e38f73223e1bf4707910ea23f259c6298cb721c23a8a7e7cc0117fe417a905cc5f180e301482f5063a3223922660c7bf198143766eb8cb7249a3b4405390dc95fb314c57e51af9a2a0a5c5a0516da35e45b28e0d1c1237146be8dc91d31bda46ba746d1b923a632dc8438d831cd12eb662f8bad17063b9c8b68e8ca0d3292c7094afd996e44548b04da9a14637e4812888917b12b7e87c8e36a2b73a648518df9178a43f48675111a14a409c8129111220a456a87fcce117bb409c87e513d96322c7c7a84e8d9d1a18e2879c753249a3b42605cc5f22593a8629784ad22cd452e8a591b8a3ab47548dc50f198be3a2a7fbd21717b143ae76a8ded196140b675690291bda32c28e7cc0517fe39e673c92169bef317c7678fb31e3141265d48bb31e263b42840cc5f1142321464789a109d2438c7289081196a319c824510ba186317c5e78501174638146a6910b14da0d842a18cb71ee637dc8488ead088e2e4c78b8e85041e24bc74591cf0c7234746968ee7205a39dc7fa510ba3722f3c2f485011b6e2ea45d18bb3175638146a691ff199e34a46928d271a86351488590eb16362d045858ff722ae3fcc7568dcd107e284c8af8ffb2052440c6589093088e453431c8ee721e2317c7738ba917462ecc6448def195a366481591f521ca3a8455190570282338c74c8c0b1c5a39248518c07180a3b3c812905f1f9a0d4c8798e9b1ada44f2878ce6921e2374c6f7902b195943ae62f8909175638148758e0516ba2c244978f171d5a3fd473b8ee717ba18e2875d0eb172637c47fd921d1ba643fc7f78adb15be36a454780711fea3f4473b8f6b1d6a46d47af50eba3722eac7028ead22be40a48758caf0c72315c7738e691cee47c47fa8afd21fe2b6c7f7510b98be34945d18bab1c0a32dc7b98df71d5a111c5c98e851d1618e47738e771fee3a245948ff11fde191c8858f17125e41a28f6cead22be40a25e2ce991816428c6038c051bf22dba681cc5f0ee60f7c80e8f1b17d6325480c4f51a23243f466e8ea91e53301c6028b6ea2ff14bc256917ea29b3ab45eed0eb22bf2ea45d18c8f1bdd43ae62f8bab205232c42238e851d153fd65479119220a43f48bf4ff79c0a2e4c6938b0b1fee43e435790eb1fe93fde7028b0b1726349c692906920e63fdc32390eb841e3c5a7fed0eb1ff9313e6a6817502e6395c65b8899249a3b447b98c4f22be38148758daf17ba317c8dc8daf02ea32dc9268ed1189e2ecc7898c8b222a314c8b084471d0a3a2c31c8ee7229a360c72b889913023ca47a88ddd1a0645145e290931b3213a481588a121ea373c30491ec9ea3317c8dc8f291b5e05d465b924d1da2313c5d98f1322be322c88a8c5322c2111c7428e8b0c7245346c18e571132161c0b989811a9a3d448dc8f291b5e457c7028c4f02ea314c65b8d831cae2264831920b21263f3c69a8d27223e317c0ba8cb7249a3b445d98f130f7e36646458c5316c232cc23886451c9e439c30485bb215a3eec7c48c6f20f132ce5b08b5302ea32dc9268ed117663c4c3df8d991cae215c65a8cb30c12372c87a8dcd22f23fe473d511fa186140473d8b0b223d3f3e62f91b902ea314c65b8d832416424c9268ed1189e2ecc78987bf1b323ca46d7915f1916381488a9161088e3a1474586391dce453472b8857113243148638b610a022f4473d8fcf149a)) (q (ReplayFast.packedGroup 6 0x3848b2519789622a3a7fccc5f15fa111c7428ff9232e3afc62f9197243639ec57e84471d0a3a2c31c8ee71cee44f483491b91aaa314c65b8d831e4a424c9268ed1211e3c4c2c38de72316465c90d8e7b1b0e2eec6698f2d1a962a7c0528f9d211a448c7a68eaca0d341a48ad4ebfa25a475c7358c039e52459a6aacc5f2372314c65b8d831e4a424c2c3924d1da2423c6f38f1315fa111c7428b6f1f9a3a2c31c8ee71aaa456c6c38c031d5a2e442058cd31d7e1abc5088ccb18be46e48c58587196e4934768908f1bce314c6c18f2521262bf42238e8516de3c4c74586391dce35548ad8d8718063ab48918f73206e3c3c81c840b1722465c90d8e7b1f9a39dc89e8e05205e37340728f5122e22f6c8a08ee917e21cb459e8e6918be2bf42238e851d1618e47738e77214a3f1c7b991070ece057c7094ccb999640ba75fd1b918be161c65b924d1da2423c6f38c531b063c948498afd088e3a147898e8b0c723b9c6aa915b1b0e300c756840b172238145b5918b0b0637ea669d1b9186631146298cb71b06493476885871a6e35446ab8f2d1cd23ddc6448e4323392cf664480871b46334c59e51239c0a2dac8918e8c9aab317c8cb921b1cf62bf42238e851d1618e47738e77227a41a276cc6fd21c1448e5ca80990816160c6fd4f2598be32dc9268ed1211e3c4c2bd9197243639ec6198afd088e3a1474586391dce39dc792921b038e448a792d15b1b0e3c943b191b1242e071c8a0508f98be465c90d8e7b15fa111c7428e8b0c723b9c73b913d211e41a48ad4e439ad2390a891cc5f232e39ec57e84471d0a3a2c31c8ee71cee44f48528fc71ee6448c444896b1c25423e8c59197243639ec65b8c53211e3a8c8dc8d87196e49346048e0518a6360c62b8ed9058a355276cd1991cd23ab45b58441171e32dc9268ed10b0e2eec7968d4b1aa619b423d8ed91f39423e62f8d871ace2bf42238e851916465c90d8e7b186631147028e8b0c723b9c73b87731d9246c4007921722822fc480e8beb0b123f5485d8bf517f2326c7ee4ed99db237c28c5ccb7249a3b448c58c5f1ba632dc9268afd088e3a1474586391dce3b446298587211e456c6c38c031d5a31947968f77233a003c7648ebea3173c4c8dc8c5f15fa111c7428cb71d1618e47738c531b06421c734918b0dae456a75fd1991d45300e64290dd1e39423e6e98cb7249a3b442c391871d5a321486e8f1d1b163cb419c8e8ca317374c65b8d5519663ab26aacd87191630cc86e8d551f9242ea6aacd55001d3f267028843080a3f247dd4f77996e493476886bb0c9a3c4a5ddcc53196e3f2e4e48ea29aab43746428c3318a632dc7288fbb097a3a8a78ecc3305be467478e8fba9c871d8c7218cf797ea2fe480f521b98be2bf42238e85232e0b4c8918e8b0c723b9c73b913d16bd3b668468098a0cf419c756519798be2bf42238e851d1618e4773919722b62ffc73b913d214a3f1c7b9909ca32f317c57e84471d0a3fe487e91d718022ffc72e83df232e314c65b89bb1d45465e6d2911ca14f32246d190a698cb255474651878a363a3273dcc5f15fa111c7428e8b0c723b9c73b90a522ca409c794506998be2bf42238e851d1618e47738e77214a3f1c7b9896b20d13c865c78f209f9f317c7e751c3a146459c921cdf921f9447e2378f509ff3317c57e84471d0a3a2c31c8ee71cee44f47fc911f16be448a7a6c2c51d452d7e62f8afd088e3a1474586391dce39dc8528fc71ee6183c3748e12a247317c57e84471d0a3a2c31c8ee71cee42947e38bd91fee473c864cc07209f443c662511f996e447c7568cb3209e32dc88f8ead196649347688eb11b4e38145b38d4d06c242448649123172237c419a8e8d1a3e355c77e8b5f0ece4422891ce05196e493488f8ead16ce3b447588cb306c242440b691151e0611046f88b8f1d19413e6d7904e966738145b38d4d166a2ccc8178d2f1e9a448a864ccb7223e3ab47028b67249a3b447588cb306c242440b6911521923c0c2208df1171e3a32864c3612122150c65b924d1da23ac47028b671a9a2e446f883351d1a347c6ab8b5f166e40ba827cc5f196e49347688eb11c0a2d9c6a68afd088e3a1474586391dce39dc2c390c51e5e430c6948d251ea204fc0d9812f1812379c5c88df1142240bc59b8e36a02f0c44797511f98be2bf42238e8516de2fc47fc8db91d1618e465b924d1da2161c64286fd223e0d143048e511caa382482d920b2022404c70b90171bea48fc82790c9223e0d1470486092026385c37e8c8517e2490c8e185d3223e182480890871b2d490e4b28c7d017a369471150c99f5631f44b286070aa243228e1cc5f237232dc9268ed11eb22dbc7fc911f1ca20d14704905b2416182480890131c2e161c6fa8afd088e3a1474586391caa48fc8278f131bce189437e8c8517e2314c6c1877b0c0e36ec63e89611f6e372c8e18b3d0f1239a479691451aa62e5443892431f39470e8438d96a48743dc3cc504fa3721bf46428bf118a632dc6c1924d1da230248278c5f15fa111c74286fd190a2fc46dc8fcd1c0a32dc9268e8b0c723b9c73b8ed11ba247f49148e3d20e202d47d58ee9248631f441891c30c0d413e8498f5909d2438c3bd8d9f1b42365a7d5c0bd1f56054c711511f98be46e457e84471d0a2dbc37e8c8517e230d47fc8e0516ce) (q (ReplayFast.packedGroup 6 0x41a66a981dd21ed383e3368e0e96033fe466c8f7f149a1a9c8be4f419ee6445408c8f4096d33acc7fc507995fa111c7428d8b1b1e489e8968ce29e83025c81d4dad9b5a182c7a051f798be47da7b1cc5f1ec537f662f8dfca36f317c8db51b9a44e46e28ebcc5f23ad44b662f912c9ea7317c7a94e8f98be3a3a8f7cc5f23dd46c662f91b0a34b317c8d2519b98be466a66dccdb2371417e62f905ea0ef317c83b4e5d98be3972849d09323713a2e62f8e8a9fbf317c7ef502198be40827e8cc5f1fa139a673491b89abb317c6ae501998be4062767cc5f1d9d398662f8e60a32f358465e808712a23e528e1ce6b1e52470a5eecbdd1cf5348664590f49ff33fe469084b1151d341e65b924d1a0e3b42690cc5f1a42465c83c8ff9151e2bf42238e851d1618e47738e77214a056c5b48ff90dd22a3a5b4cbd901c2409a690d1970c1641e662f919715fa111c7428e8b0c723b9c83c919718663fe46c386631a423b246d290b69a43317c8dc8afd088e3a148cb8ff9151e2f545e98e05196e493474586391dce39dc8528c531b063b442c38fd5165603743738d2121262da47fc80e1151d2da689c902717b22da4580883b20d2377486e8f771d5a3cb43988c6523f230aa834cff9001e2fcc33191971b0e359c6198c451c0a467485d85891fae369485b50799c7e3a648518df91e82465c06e9140a3f347e483c4d218fee465a80fcd21203d465e62f919720d23fe45478e8f22ea2f641a380e1167d41a662f91b9232e2bf42238e851d16314c65b8d831f9a41a479892312126421c6aa4c2381c240926aad1b91c0a2d9c5958ff9151e2b6c6298cb71b0649347688f73222a161c73487671aaa3cb48a2921b1a8a354c6118587196e49347688d551e5a351490d914518a63a8c41a8e0516ce2fcc7fc8afd186e32147ac88a1097a3f0430482452026385c708860718fa0acc0638daf1f5e4314218908d00463d6a611cead171e308c88090c1127a3fba6aad1b918a632dc6c18e691ff22a3c6aa8ff9151e1d9c7028b67196e49347688cb31d622e3c84784411e4237c469491e4a11f38145b38ff9151e1d9c6598cb7249a3b447588c23171e2cac56d8f73222a161c6048de71aae44048478fee9aab3ab46428d55148e3afc85180e12049308e5c78cb7249a44540b6836121223bf46f88d5708823c0a847cdaf1e5d48c662f8b2b196e493476891fd1c0a2bf42238e8517fa3fe45478adb1ee644549188cb7249a3b448fe8e051ff22a3c1888f2f211e0d848488cb7249a3b448fe8e0516ce161c6118d331e4a3ab435c918a9e4b0d848488cb7249a3b448fe8e0516ce161c8468f2d1a663c94756508f9d7e428c84780e121f548c691890310a863ce45af90faa11f3fe45478adb16bd308e65b924d1da2161c659921b1d5a462e7968f25990a3552699c58320f1423644c908d1a8a3e746a98e8c9d7f317c57e84471d0a3a2c31c8ee709623a6287dcdf9204a0d1c5ec50699ff22a3c56d8fb320d22d7c5ec50699ff22a3c1a380e11c75465e62f8afd088e3a14745919720d23cc48eb90faa2ef30c44cb9176a1f743ec1238ebf17b143ee7fc8a8f01c238ea75fcff9151e2b6c5af4e0185260b147118e011ded3c860978f20a0d341a475f8587196e49347688f2d1a8a45147028b6721f6465c59690690b0e32dc9268ed11d7e3cb48a28d451a9a3fe45478d1d15b638147b991151cfa05b42a188992076423468a8d331aa63a3287dcc0921f636bc86250fb8b0e32dc9268ed11e5a379c6a88ff9151e0d847468b9515da3bf2699cd331f1a291487d4ebf9d1a32dc8cb8ebf1e4a3ab4702924d1a9a2d9c7fc8663186241a45dd8d8f17be0f7c70c80171da23ac48c58c23181211040978d951cea423c6b38b2d151e2e3c6f8912316922ccc7ed4c2398be39d47fc8487165a2a3c7028cb7249a2bf42238ed118a6161c7898de700de2e443258c231692448c83c8df11b861e3475185ed20a22f840638e651dd23f3462d4ccb983a38ba891cd1d15b63dcc88a86af142240ec5838e36a31732dc9268ed118a6462c7028739232e3afc8348d8f1ff22eec6188bdf07be39d465b8f251d5a423c9268e191ace36546048fdb025e2cca8c5cf1303aa3a8a599ccb7232e3afc7928ead20d22fc47fc8a8f15b62d7c62f91b9196e49347688eb11c0a2d9c7fc8a8f15fa111c7428e8b0c723b9c73b90a518a6360c5ec8daf21860d84848907901c2160c81389692125423e65b924d1da23ac46188ff90cc638145b38d4d090e2cb45478d1d15b63dcc88a858716c63094847864b1baa37c43578a110c8e40ec8388b071c6e04fc8618b331916379a847ccb7249a3b440378c8b1e25316e8ba8c5a9e4b3fe45dd8c311b1e2f7c1ef8e750cc6121c65b924d1da235546128c831e0a3c4a6aaccc11ff22eec6188d8f17be39541a28cb718a63eec25e8ea2a0d3465c75f8c311ff232dc9268ed118a6161c6e98cb31d5a321490d8f2d22d639541a28cc11f7612f47514cc1996e49346608ed0a43721c47464ebf98be3fe45478afd088e3a1474586391dce3afc6fc90a309623a6275fcc5f1ff22a3c57e84471d0a3a2c31c8ee709623a648518ff9151e03843749025048e2f62707ce0f1f39465e62f8ff917a62f547ea8ec915fa111c7428e8b0c723b9c73b8a8f232e38fc3318c3123ba) (ReplayFast.packedGroup 6 0x414c6188e0523ca359c6c88e8d05ee474c5cf8b9b1b521dc48f28d9117063a348e98d6f1b32366c7f191d50bda26ec79e8ddd23d60c6465391b91be6418c73590cf2062459a6d4cda91f0e3e6481991b91bba47ac8118d95193a2f9c7928865065a47547ad90fb21553c965c18e8d203e418c5fa8e6b1faa40c4867520999ae33948da9199216247542028d9b191248245ec8f2922ce39ac7248f25181631148f58e4321753c965d68e7723c648d2904cbad1cee42947e38b8322da111c7428e8b0c72485c8e79171180e3314904910ea1f726fc6dd8efaa0633c8c1238bd8a0c72e0c8b684471d0a3a2c31c8e8d14da418c89650a99d921dc43b991e51ace36445c191d31b3a35848545053a3ca359c6c88d331f9a2e0c8b6844723a6414c81890fb22ba47946c88f2517063a3417b8b9f173614d42ec8f749e4b46fc79291e517522e948798d991b36379c8ea8deb0bda0c6479e87711d922f22792cda919ae183c5ec50539d3636746b091970ee63b243b890a99f0e3e6481990231b2a327c80f832d1af5465e6ce91e51b222e0c8e9919923aa322465e8087232e42a43b886ab2066414a87dd031151e47946c88d331f9a2eb473b90a51f8e2e0c8b684471d1a474c6fc921722e2428c75b920b1cd60f7c0f38cd71cde43ec6ce8d991b363a6c7f291d51e4617b479291bea1f72e0c8b684471d0a3a348e98f87206647ac7f2912d053e11bc87d5031975a39dc5c18e8d2062485c8b88daf12d243ea818d0311a6636948f28d671b223f345c1916d088e474c7e28e9b1b3a358461890b30ee63b2446387711f223e1c8198bf7182e408c7ea8d95193a2f9a818d1bf0cfa1ba45ec50fb968246e28c5c5ed1e4b0c6479e4da99706474c3b98ec90ee23e1c819829f204547964e48aa323a93f165c18e8d05ee2e7c5cd80130a6a3f12699cecf1f6634cc7308f191a3a2e0c7468d4d199a350c8f28e3a9a6734cc7678e2d1cd636b2699cecf1c5a39ac8518fb31e3240946998ecf1b5238b47358b1701ba433a699c88917b13afe5bc8ccca3d743cc5d48ba50d7619348f54da99d9e38b47358ce902b63b3c7d98e2d1cd636a478c51e59d1e1ba45ec8247068e37f2790c58f093e4752847cb8323a632bc8148c571cd149065b18c851ff62dd47564de396d229b46f14fef9daa32c2868cb6914da2d9c6a18a0f1fe62ee486250359b0a04dc7c44eb7980e301472e4dd1980e30146ae4be797d62f9c80e4add97a62f547ea4cf99d0a111c6e5838911820a8c71890f319f232c457e8ed51e023a844388dc915ba2e548d54dc9920221c48a94adda1e633e46588ed518ba2b748928bb1170645848e58e731bd63c046ad8dc91ba22bf41f082f7177e349c69f8d4b1a92240475b8efb16fe40d43ab90d116563fbc25e8e771ed63d7c16288a124813fbe85291652222409c374852f17b144068758ea295bb45b45c18afd121243cc8168cf9171e45847398cad1bd645644aa9251158e381267cccf91a32344c8d64bed97da2fa456e4e159ac635846704fb7943a228479b8e151f6d3a8657e916d17063d547808ed51da244ac6584ad795ae428c6fc92489cdf2a3c6038c051cdd403e8518ea1201d404e2c1858b1c8948d65b48a6d24693c5669c82211e292c067558ef69f4f2bf42238e851d1618e48e78ee71cee3b245ef919b1aba301c90b4eab98a632dc7a650a7810e429a6ffcd87233a37fc8cc50ada15a259a907c4b5241d3ff66a8902ea19b046450d8f7e9f7f3b3c7164b3b99b22cec7bc50339f0e32847cc5143996e49347688ff9222a30248a190329d132bf42238e851d1618e47738e7716323a227decfbd18523efa8c3caeb1c252f7657e84471d0a3a2c31c8ee71cee42945ee4c4f989e35048c38cec9e2732dc9268ed106320a7c78951078cfa291c7fb4bc99b1e46626aacd8b233935ee80a8e031af53bf665b8ff90b66161c9268ed1179630246f38d511732486c77e8e8ca28b161c65b924d1da22f2c6048de71aa23fe45cc921b153e1bac8068efd1d192f2e90d8ff917961e648348e8c979732dc6298d83179645146aa923116d2486c7fc8f730d7212344e18bbf1e8e34946918d4917922f1c3728e8d172e077487b9107071e13f451d874f0ca63de457b90cd013627947fe8eab0bc23e9a5e5d093228a355490d8bcb177e352c632921b1aaa2efc6a49145196e48c4756904915fa111c74291c3225a2c046714bcb95fa111c7428e8b08f63194798912d1c7639ac4b48a4722cd45166aa8cb72436376c7fc924d1da245146a28f8d17963a345cb81dd21ee150c6d790c69aab354c7464e0f875a30f465a5231a43648c47078ff924361e648348e8c9c1f383c69492311ff21f443368b9324363d1c7468bc703ba43dc5088e44a4633fe43e8866d1726486c6298cb71b061ae423d90931d1a354c0ee90f7142237ec5ba8b7718ca2cfe57e84471d0a3a2c79891d71c7619f45ec525196d64942580cc3d1ff22a3c2d98c83243632dc9268c0915fa111c7428c531b063b446948d351d1a2e5c87b8ea309fa0b145ef8e55068a45d46ee90dd1eb244b48498e6b091a36bc5805175858a30f425e8fbaa0d32e5c8344c2ba1ea1dca8e1cafd088e3a1489691d723852efe7ce8bbf1ec947e66d0892521e9319657e84471d0a3a2c31c8ee71cee27543fb888722c9)))) (q (q (ReplayFast.packedGroup 6 0x36a45478d1d165a3c941c99192990f48246e58f9f04ea219409b91d52046321c87a8f75215532fe6d48b3320a62a3c68e8be1165a3c948c981ad23ca489c6d290b4a3272e0c8b684471d0a3a2c31c8bad1cee3a348c98b8322da111c7428e8b1d1a32fc8968f311cd6397c8be8d3d1d7d464e71d902522723cc48518b791cd6333469c8e489e4b2ccc9138be11b5247ac61c8f251d92003c7eecc1b21752cce6d48a8f16662eb42588e989eeb37340418f749667414c6d48a8f21460384812522797c22cb46d48a8f1a3a2e0c7468d351b16363c666903116f245f25f0cda9151e414c5f092271b1e2cca913cbe1244e36a45478d1d170645b42238e851fba464c65f91d72246392a8c9cfdd17c2489c6d49053204a428c8b59030a2472a3c5ef8c3b11122f627eecfdd17c2448c6c98da9151e34748298b8322da111c7428e8b1d1a1dcc7648e190272005c927919316123e0c6d480e1151d3e0e71d90251e62428c6a690311ace2fcc6188f8310ba0a4c7118e65211e266c5c98b751e89464e8918b8322da111c8298da916562f847ee8ddd1d92493c8dc8a8f1d0a3a2c70291931e62038471d4e4b97c2414c6d48b33151d464e5d68e7717063a345368f39202e44e2927cb8323a60c6414f8fe29fbb3f745f092271a663f345c1916d088e43cc5d48ba51b3a36646cd8e9b1bce47546f5924f0bda36a45478ec90ee23cf46e591929fbb414c6d48a8f17c23f745998d67244e448c6c9924f0ee63b2480f83c50ee2358c7c38f891c96212c7d64b339a3a2e0c8b684471d0a40c48519025197e44b45258ce2a49f2f849139123165636a45479053249d3f765f092271fba3b248918b2b1b522a3c829924f975a12c407086e9249d3f766d48b8323a60b1c7ee8d6f1b32366c7f191d5026e01f43928df29fbb1dc45f09227224634cc7e68b8322da111c74682f723a62e7c5cd8f871f1240d46e588651fc6475464390e31b9a02447bacf751d35489e6d48a8f1a3a414c5c1916d088e3a148f290312146409465f89d7244d2f868918d931b52362c8f58be11ace479461c8f250ee63b240078771217630447ee800f23d62e0c8e98d991aaa3f8a7eecf891fba157480f4be197c22ccc6d44be1a0a62eb474c90a3204a36a40708a8e966712c454751239b522a3c68e9053170645b42238e85175a39dc8b2916715ba32fc7358ec9225a3c945258e989e4b362c8f28c3917bd36a68298fc501c236a2601d0a31bf243f46014fc5975a39dc852902721fa3ca48b24c0b8d5634825dbcc33176d32fe5c18e8d1a9a350c6664f69970645b42238e851d163cc48eb90fd228d464e5c18e8d05ee2e7c5cd91929c97372c6998fcd170645b42238e8d05ee2e7c5cd878923263a6a6d4cbad1cee44f48528fc71b523d445908e1320a6057c8884da9a0a62eb473b9111227a42947e38b8322da111c7428e8b0c723a3453686ff04ee2e845ce8b791636384c56b8e6b1b522eb473b8e4b237e414c8888bad1cee44f48528fc71636384c5958783038e2f126d4d031225a350c5078ccd1e662d3c6e590c51bba36a48f28d8f241246d26d4ce4907962bd657a8f8a978b2eb473b90a51f8e39bc7fb4e4ba0a62eb473b91111436414c5d68e77222244f48528fc71c962f148298bad1cee444489e90a51f8e2e0c8b684471d0a3a2c31c8e8d04ee2c6c04b8e131e662b5c69a8d431a7a39ac8968da91c91392e7a88b2102be384a904cec91caa48225e2d053175a39dc888913d214a3f1c5c1916d088e3a1474586391d1a09dc6e58efb1fea2c6c04b8e131e6625ac56b8d351a8634f45e28e6b23ca30c48968e4923d6392c7b44efb975a39dc8528fc71642057c70950539a663f345d68e77214a3f1c5c1916d088e3a3434d82f7173a2e7c5cd90531b9601841a981671eb646e474d8f751df60d3c1e98a8f1fea44f474bcb2109ca384c1f78e96a0a7414c65f90fd151e0d1c3748bd8997f414c5958bff18022eb473b90a51f8e2e0c8b684471d0a3a343ce8df91ec644648518b1f197e37e48518e6b20a62cac5d68e77223236445c1916d088e3a1474586391d1a29b468e8daf0dce475c8188d4d23ca333469c8e49181637e48518b8322da111c82986e72062291c8dc8d331f9a3f1474d90a9232d302e70291b51e5e3b2472a8ddd241132fe5478ddf195640643b98cbf0dce475c81891e519ae443c11c8b0509de2dcc76189b7181532fe7358d91197e1b9c8184c0b948e46fa65fce05170645b42238e851d1618e474686ff173a479461891b5216239246d8885b001a32fa904c7712411414e5d68e7720a6302c6fc92172146182c8184c0b9816441412386e917b140c65d68b8322da111c7428e6b1d3240c48964c6b98da31ac8264c0ba0a62e0c8b684471d0a3a2c31c91671c7e39ac8188c0b20a62e0c8b684471d0a3a2c31c8e3f05a6418c5ec5031968e2e0c7468d4d1a823332831cdbf04960d2c7884da9986647ac62282ab21762b0c7798cf11d0e48246d4924b23aa32247214da99ade366c3cd91d518da37ca904cb8323a63e1c79e8d99026e3f92829cd91170645b42238e851d1618e48f290531c0a30c49048d331f9a2eb473b8b8322da111c74683df21523a6c6d4921722e23adc5478b071b5e25a470e91b89b532e0c8b684471a663f348548e9b1d921dc41ef8f1b0ee6) (ReplayFast.packedGroup 6 0x18e45d69243151e43f468d8f8b16da2dd45b9915b211e2f146b3917d1166335c64286fd17e23b2472a8e1906a20d1400b8cb51c7219f47118ca31ce223647eb4f8ba1e63ea46068d4517063a341f08b9d17363e2c9218a8f21fa44145d48ba521e62eb473b8db1245246fc72c90f31f5230346a28ae12486465c92491891a362a3c87e9105175a39dc8f18bc510262bd48798fa9181a2e0c5d68e8d02ea36fc1a28e5519ae3a643ef8cec9b6343cc7d48c0d1a8a2e0c7468a6d218a43cc7d48c0d1a36490c9248ae1232e351457a8b83175a3a340ba8db121e63ea460684f9237e37745478ae1232e35146c68af31b6536c674c87df19d93e2e847812314723e328c4cbad17063a340ba8dd322fa33b474c4dbf996a3ef46408dbe9b6745f46d98b8322da111c7428e8b0c723a3437f8ba1173a32144508cb5068a462472a8f8b1b6242c268dd24324922b848cb8af5175a39dc8888d1b21e63ea46068d45175a39dc5c18e8d14da048c5ba90c516723c8268dd08f1a362eb473b911124922b848cb8d171cd645f46d990f3175a39dc8888a8f1f5230346a28d4d17063a3413b86fd189a33345a78fbf190a43cc7d48c0d1a8a2e0c8b684471d0a3a2c31c8e8d14da1bfc5d08b9d167236d46ee90e09f7f3fd4507847b1e65345e3c18bd89a3725ac74c4f21941e3fd26dfc4bd23a943868c48cb4989b45f46d98bad1cee44445478b8322da111c7428e8b0c723a3437f8ba1173a343c6268ff51b6a39248c491b521c2395485391d4a48735348798fa9181a35145c18e8d1a3a2bac666517d858a0eb48ea4ce599ca0d1c7648adc95eb2bd48be8af5186243cc7d48c0d1a8a2d845d68e7717063a345368df9214640c492190f31f5230346a28b6117063a345368b31218a048c61b908ea487446459c8123186e423a8becae1186243cc7d48c0d1a8a2d845c1916d088e3a147458639175a3a340ba917d21e63ea46068d451a9a2e0c7468d1d15d633328beca8f232e456c67680c9186e423a57acb8322da111c742912d23ae2bd473592491a3a43cc7d48c0d17063a346a4917d1cd62c5c9218bd5186a36fa8becad722f92bd66188ce295af2de468a8ccc96732ce486250539b22059c7c34fa99f522bac8295243a146490c8674fa9a0a6349c58791971f522e0c8b684471d0a3a2c31c8ad71cd62bd47244f93970645b42238e851d1618e48e78bad1cee46c480c8c01242d2bd65c18e8d0dfe2e845ce8af315e9465e5d68e77214a3f1c5c1916d088e3a148f24fa9a0a62c3c5d68e77214a3f1c5c1916d088e3a147d491971e423e4a8cbd1971a363ea45d68e7720a6345c7a88b21161e42947e38b8322da111c8db8fcd1d3634647098ad71d0a3a2c31c8fbf22b6349c7468a6d1bba47ac7b48b6d167248828cbd1971df636147c38f3d1b363a5a7c9caeb23cb384c7b1915c96732ce48604fbf9f523efc77d8d8520a6349c5d68e7717063a3453691d323ca3e4c3b98ec9215248249278d171bba47ac8dc8f511ed20c448628b752066423a7c9d1e5236940ce3df8847204536a66f48cc49a37465c77d8d8520a6346c5c191d31b3a36a47c390331f320bfc4a88fe3065a2fec64f8f929f53414c5758a8ea32f3efc77d8d8520a6346c0038e81232e36947c85197a0a6465c3b88ec9000e3efc5c1916d088e3a147458639175a1c2c8db8fcd1d3634648d28f211f523efc3859053232e345c7ad8b6d17c23da27adc00720a62e0c8b68447232e3efc38591b71f9a3a6c68c91a500963d6c68b8bad1cee3d446d58d271d1a1a6c5368b9d173e2bdc74a84e51e7646fc4ea8f689f5346d48ad4f21a0a6349c5c1916d088e3a147458639175a3a340ba8dd31e424794847915b16e233b28cbc7711f7e414c5878bad1cee42947e38b8322da111c7428e8b0c72465c8f28fa917ee1c2c6ae915b15ce42727d4c0071d023efc77d8d8520a6346c6d28f90a32f414c8cb8aeb151d465e8298d1b1df6001c7df8d850b7636746bd804b1b5e2f843b88cbd23aa219482b8ec91a4e2e0c8b684471d0a3a2c31c8bad1d1a29b46fa8e6b232e44b4399915b16da3ea47cf4d7b9c0640546bd8bfb0aa23e5a792c1531f212f860038ef31b0a47ac5db4fbf975a39dc7df911120a6343c7fa8b0f214a3f1c590815f1c2536a66ce8efb1b0a3e6465e8e9790ca47527dfcaeb20a531365c1916d088e313277dd053170645b42238efb1a2e31345c183532372018477d8dcb20a62c3c5d68e77214a3f1c8b684471d1a1a6c5ce8b9f1f7e3d6c74d8d191d2e3fd27dfd0531f9a3b3c7d98aeb1e3131366268d111a262a3c74d8fcd236d31365d68e77170645b422391111c7634646264d17961e2eb473b90a51f8e2e0c8b684471636345468b8e131d362b5c7e68fbf1cd531366268ece9df7414c77d8aeb151d3bee0b39053161e2eb473b8fc51a22343c77d8f50a0a7414c6d48a8f1a3a2f845968f2523260e4c5c18c87197e3b2492791b907be3c6c3b98da917c2414c5478d1d165a3c948c98425166606b48f292271a663f348b684471d1a0bdc8e98b9f17363e7c766898708a6328419688651ada408c7ad91d5193e32746bd90ab21f63a6a643ccbf07be3c6c3b98da917c2414c5478d1d165a3c948c98425166606b48f292271a663f345c1916d088e3a3417b91d3173e2e6c6438be120a6)) (q (ReplayFast.packedGroup 6 0x314c65b8d8905a6418c8ad8eab23323a8a7e2d1dd17ba2bf42238e851d1618e47738e77214a3f1c7448f7301c2057c70951dd9caa2bf42238e851d1618e47738e77214a2a3c8ee8fc516023f147048e551886405457e84471d0a3a2c31c8ee7182540568518df9151e1ba45ec4b01a04a409c8518e9916021ba45ec4fc589622a3a607cbd517a61b9c3058c0e98871bf43d98c42a3bb03845474c4397e2310c42e8e6498272f5c74c524d951e0d1c0708e3aa28b161c8a28f2ca32f198c8cb8c391b0e364c6b387731d92003c6df924d2046304c71351979b4a447277bd12522d949366c98c11249936fe35d919ca49b3b2400787731b3243cc155901e9e2b2dcc78a4ad79f9a398272dcb771726396a831d06317b12bd661b8b10a37f3b246ee87711f1132ae5478bd91cde473c7fb910f180232aa88fcd4516e6423c59c911ea20f25a48834f8d9efe2cd47bc4fa9910e3ea25cdcc8f192637ac6f34fd597aa2f4c6c98fd4999b2da45368e73195a39f46f5517d9d1618e27becc8d1bdd2e7624f914a9da3321437e8cb4a00f397c5368d4d1c0a2e4c5ba8ccf218a3fec10b9103200d45ee8bd8ed0a24b44947684c099cbe30228e4ce5f23913d9e72f8f66a3c347847684ef59da2397c77a4e219da2397c7104e359cbe38d28edd1db1da148fe91f8ed09eb33d647684eb19d623b428face5f23e934366868ed09897397c6254f439cbe3d0a8fed1fd1da1472e72f91ca9bdf397c6f74ee59dca3b426f3cde71da1400e72f9002970b397c5c2503d9cbe40f2739ce5f1ce53b6e76d8ed0a00b397c8024e8d9cbe401a781ce5f1e0544868908ed09e5b3cb47684cad9cbe32b2895d12b1da12eb614b91389707468c7305201812e4802606cd99191613a48714fa98fee3f52879c64d186642ea575cd7f176d423e6a28b73218945e6353917911723dfa66ec47b1f39488e3418d51244533a65f9901ca09f463c73b91189e033b448958f011daa32c27edcd6718723f6a783ce5f1e0d3b4672f8ed09a1f452c62e90229cbf397c68780dd209e33a45258cdca09f2a3c8274ce99cbe2cac6878ce9211e2bac8798fa9181a2e0c8b684471d0a3a2c31c8bad1cee3a3413b8b9d1cd63a646c38f7d19d2423c8be8d0f1b0e397c6208ec917be466a7bec00f01ba2f648278daf0fee337488c8a8f2372352c68880a51efa16bc6668e48973b397c6878aeb214637e406e8bd89cbf43cc7d48c0d1cbe352c66e4e5f9cbe374c8798fa9181a2e0c74683e1173a2e6c7c68f6511762bd48df4e5f9cbe2a3c57590f31f5230345d68e7715ae397c9268d0f19d2423c6238c41170636fc0ad8d0e9b7f2b747648e511b7e204c8dc8ef723ba465a56bcbd922e22b5c6a58cdca32f397c5478d0f21e63ea46068b8322da111c7428e8b0c722eb474c8e3f2146433c56b8d4b0c16409272fcbad1cee44f472f919702be337272fce5f01c23f128eed0f31f5230346a48b831d1a0f845ce8b9b0fbe1ae47b24ce999d246fc57acaeb1a1e2eb473b87f7038e221c7fb504fa09e2bac5d68e771802301c7fb504f970645b42238e851d1618e45758bd9239e2eb473b90a51f8e413a674cfa921e634346068b831d1a0f845ce8ce914723d1a674d0f31f521ae46064cdd95d6343c5d68e77214a397c8138bd901ba056c8b24e5f95d6343c5d68e770c160b4c3738ff697d72fac5f4829c95d72eb473b8aeb227a1ba43079196999b343c9268c47176d2b5e68e8b8315ae3a32575c6e9151d343e5c1916d088e3a14687912d23ae39ac9248aeb170645b42238e8521e6343c8968fa9181a33346a48ce31d163cc469f8e5f23ae39ac66e8b1719d23ca40d68d4b1c762bd48ee8ec9118e0f7c78d87731c0640544cb855724922c1c69a8e611f9a3a342438393048e41346d789691f1e3b347cf8bd9146e3fcc8dc81271ade31cc7918bfb1b9a475474d80871f3533768798b8322da111c7428e8b1a1e3cc47d48c0d199a352c71d912d23ae39ac92490a319ba0d1c3748bd8999b2e0c8b684471d0a343c8968e6b2146475c9248d1d1d1a33345bc8cdd1d163cc49218e3b0dd20d1c5ec5243970645b42238e851a1e44b473591d701c24922687d0f31f5230345c18e8d07c22e745cd8d451a1e490c6fc90a321e63ea46068d451a9a2bd45d48ba5175a39dc8528b831d1a346c8df8f93169e2db46668e9922fa2e8445090271b1a3e2c6df8f3722653e4e9218df9214643cc7d48c0d1a8a3e4c8be918920622c3c57591969f27490c8798fa9181a35146a68bad1cee42945c18e8d04ee3e4c9218df921462e0c8b684471d0a43cc7b18fa9181a351457a8bad1cee42947e38e8d07c205d45ce8b9b230e2bd49218d1b237e37e485190f31f5230346a28bad17063a341f08b9d17361f7c2b98e991eda36346ee8f8b114236fa8c3cf8d230e377468d91bf1b1a3e2c4508dbea30f3a648188ced161e461a7c9d0271f262e846668d1d151e44f48cb91cd08f63cca7c9d2431bf2428c5d68e9920622c3c688896b232d343e847812314723e328e6cbad1cee47325d0cdf9214639ac5c1916d088e3a147458639175a39dc74686ff17422e746888d0f151e44647c98db50ee63b7a7c5c3450c1239545ef8f929a3743cc7d48c0d1a8a2e0c74683e1173a2e6c27c86b91ed9490e7d48af5170645b42238e851d16) (q (ReplayFast.packedGroup 6 0x2f7657e84471d0a3a2c31c8ee71cee37448cd8bdd05a63fda87cd15b1d32428c2bd8df917b2217487c8ea2a49b3cc489691d7238639ac9248bd9214649348b382471845453e57e84471d0a3a2c31c80dd02b638fa87cc1d5152e286288acc4f1af23fe465b91dd1d5a1f446598b9315fa111c7428e8b0c723b9c5b48c531b063dcc88a8dfb0d5e284487c914f1e063fe465b91dd1d5a2e4c65987d11bf6453c6278d7915fa111c7428e8b0c723b9c6298d830b0e41245e58f2d20f2338c0708f41151e424c8ad91c3181a30e45dd8fa721fa071c4ea8bd905ae39ea671cc4f0b0e2f2c7968cb7229e41245d98afd088e3a1474586391dce314c6c18ce30b0e2f2c7968ff9196e47747568b9319661f446fd8f5915fa111c7428e8b0c723b9c8488bbb1d32428c6d69024a123161c5e58f2d1ff232dc8ee8ead172632cc3e88dfb1eb2362c5b49049191642441928f730d5e43e43238d791d1244546d791f320762de45858a4d19de34b48394ce3a12640ac5dd8ce318ca44b2781cedb1e06353c9078e37151e37dc8ad91c31f9a30e46c38c451d36334c8ce902f107e43dc7348c891b46390a8a7cf7315fa111c7428e8b0c723b9c73b90a51f8e3a2425885311c253d0684883250d5e3a247fc8f73222a286c7a08097229d3d067a091791fe147ce6cc86a722f234146e58dcd23e538de7fc8cb723ba3ab45c98d1d161238da627cff9196e477475687d119662e4c57e84471d0a3a2c31c8ee718a6360c5b491150b0e36e46a68b751bf61abc50886472122313c8388adf1e263fe465b91dd1d5a2e4c65987d116ea37ec508906923813c4e7968bbb1e2641c47b98b6921f232dc8ee8ead16ea35347fc8b931d1244548b98ff9196e47747568b9316161a0c8398d2f205d45ce7f88b391a5234948b94f139bce4014646910b1e262bf42238e851d1618e47738e7701c224ac7904f139eb240ac8495173a2e640ba6bccff9196e477475687d119662e4c6298d831d123dcc88a85871bba35e48498f131e5a48c46048de71a0e2dd46a28dfb1422191c8488ffd20e21a0c59c8ff09a0f161c6298cb71b0635e48498f131e5a477475692311812379c6a88d4f1a0e37747fc8b9316d23dcc8e18a8f1a3a3bf48068f770d5e28448b980e116ee2cfa7bbcafd088e314c65b8d831af2424c68391dd1d5a3fe46ee8e85225a39ac6598e5b201d35e66ee8ff9196e477475687d119662e4c57e84471d0a161c6bc8bcb1e5a3ddc7ac8d7d1bf6396c7228b5116c22dd40328adf1cc2475c8e18bbb1f9a2f648b48ee917e20a4c39690de9af337747fc85871db630246518ca71bce353c37591451eee35e465b91dd1d5a32cc7fc8b9315fa111c7428e8b0c723b9c73b90a51f8e3a247b98b711afa284404c902f1cae34a467684b11c2535e656f8bbb186245147fc86eb1a9e32dc8ee8ead0fa22e4c57e84471d0a3a2c5b48c531b063dcc6bc86af1422191c84890f9241e40bc83883251a5234bc6ab8e6915ae32dc8ee8ead1d123dcc88a8d0923ce40ea56bcc891e623fe465b91dd1d5a2e4c57e84471f6638b46618e6b1806492465d8b09010e38dc74d8b7515ad35e67fc8cb723ba3ab43e88cb317262bf42238e851d162da46fd8e5b16ea3cc48eb91c320f2330c5ec866317be21746bc4f599ff232dc8ee8ead0fa22bf42238e851d163a247b991150d5e191c8489071064a3d64526903b0d4e43348a38cb723ba3ab45b48b750622442a8a3cf3123ae470c8a38e3b151e0d1c3748bd89eb332dc8ee8ead15fa111c7428e8b1eb22ddc5ba8f31225a475c8e18e6b17b22a3c851924d01c2409412391669eb34244192864720e23fe465b91dd1d5a1f4457e84471d0a3a2c31c8ee71cee2da47ac8f7316d21abc87c8a111ff232dc8ee8ead17262bf42238e851d163a2468e8b091c6e2d7c6a68b791e6244b48eb91c31cd62f6492690ce9eb32a3c8e1910b23ce0a5c7a84c4f996e47747568afd088e3a1474586391dce39dc8528fc71d123dcc5b884b1151e384c62791c295bf3fe465b91dd1d5a1f446598b9315fa111c7428e8b0c723b9c5b48f7322b6338c547912d1a3a2c245ba8dfb0d5e2b7c50851459ff232dc8a281dd238147766298cb71b06161c64291dd068a30dc7ac90931d56330479690871ab22f2c71c8ca31db5421e84386fd0b0e3aac6608f2d21ba37746298cb71b063d648498afd088e3a1474586391dce39dc8528fc71ff23cc48a2921b0d7216cc8468a8f223e32aa843cfb31c5a39ac9248eab1982314c65b8d831eb2424c7fc85b322893aae7558c53196e360c7ac8d5921253d664508f5923ba0d146428c53196e30dc7e084bd1d4535666ac8c53196e360c7fc914503ba421c7344eab986e47741a28c8518a632dc7dd84bd1d45477657e84471d0a3a2c31c8ee723ba3aac8ad8fc5241639dc7e792171886477458091c315fa111c7428e8b0c723b9c755915b16da2d1c6018e550b0e48fc6a68fc5186e482c73b8fcf242e2dbc7e6905b1c123a046298cb71b063fe484991fd245248842a19071016a418c5f886fd1f563ba42f58da51cca2fa482f8bf517ee481c66c8d051b9620c47928d912285310e33e9062a40f150c0b68b691ff23dcc9034eab9caa3f1461b8eab1b1a36948594b019f8a2bf42238e851d1618e477391dd241639dc7e792171caa) (ReplayFast.packedGroup 6 0x3a92847cd790ac6423a8cbcea722d92b866498d8299d332146744c1f9432307c35b4b8396b239ca7a4ce8905b2371a56ccc4b21752d667be8deaa06732148198fbaa253403c5af8b6b171e347c7458e850b06421477684471a560cd46588ffb22522d627ead00f16d60cd42c18eec9a03470462e8d83226e424c6c78e05172e30c48cc8e55068a2d447568d010cbe2a3c58483f5185a45842238e851d163f5456c8b7716ea03848798f3123ae38ec1238bd895b3381458483f515b205147a44fd596be317470291c1172e360c89b90931862363c8cc8e55068a2d44756865f1a022a3c58483f5185a45842238e8515b21dcc6b38d1f0ee23f5456e8bf317062ddc5ba8ae117b2465c8eb4b839706403c62e8b97222a05146ce8d631bf6377483c4b839e922e245c18ffb1a9a465c73050f3801e36fc0d190f31fc53c2e5bc8f0a97072d7c702800f1692440c80e8c8b1fc62ecc6df8b831d193d265af8e05172e197c6168d1f219634ac6ab8f4895c33a2c5478c3119ca037479880e11c7534068e08c5d1b0644dc8498c311b1e466472a834516a23ab43b98e050ee2300c68091b11cd63f3478c8ae116be403c6c791990ee63c648d88e55068a2e5c7458e8503ba12342238cb1163a2c8c5928b27185a46a484d8b5316122c147098e3317b23b647568cc9028a38c46fd8d9d1bba41e40af8e1495c33c9c31c8e791c5a2d7c66a8e050cbe47045cb8d1f18ba1dc400781dd199205148e38d2b1aae2b846169161088e3a6c7a48b751e6236fc7f18c8b0d56193491b4b5198ba12f46428b511f753d265af900f1c0a197c7fd8dfb2206162c7464ae196be403c6048145238e34dc0ee8cd515c2197c5cb8b53161237ec7098ddd2496372c7a44f1998022ffc80c4c2d98ca30b25a8c7bf108e3f8a6b2d17b028a3bd289bd137238231746c18dcb13ba1e241a98d6516a23b3c7d98e3b1e32292c66151378ee2462c62e9137053e3f8a89bc7712316317489b4df390ca37ca842cb5f171e1d9c84251ef9b320a7c7c34cb3828a3ab289bcc0d1fc52d4662e8c571f9a2d4489b83f501c232cc8128e8b214618e42588ee71d3144de89b8447196247bc7188ac7189d44de5af8a8f18063f347428e9b1d16312431c86d71dce3a625a8cb510ece32cc745863909623dac85291371d122d7c68c8d5b0dd2332475e8ead1b9a2bd44508c850c12404470b8d970ef62fc48248bd8a26f3a6c2238cb11dce3a6489b4b5196be3f3454791ad22c2111c7428e9b1d1618e46648ead15ea0d149058fcf234a14c471f504981c2409a8d6d113235a445c4b58f6a9acb363c1a988c10f12277462e8771186246644dd877307be395470c9043002e35948e08a8f0ece2a3c6c791991c32005c72a834518620d4c8248ecf16a20a4c7fc4d659aca41e46cc82751fc607547f090d517da02f41388bf11b4a39925f6c77113ba363c8cc87730f120d4c6b2907904ea31746cc8fe303aa0f7c82188c11caa26ec7f090d512c237fc8d88e11027226c45f6901917fe3e8a83ccd8f1ace31747c485ed10ca408c6ca901e9acb2fd46b28c0120312f2e6cc8f889c83363c8cc8e55068a277425e89b11f79313e7428e31189e111c68991ad196134066808e41203141265af878913ba1dc47e68c0d15ea3ab45c78145199243bc74d8d37088e3e242f69124996738c468c8c4e96a33ecc71d888917b144565af8c651f9a332476e8e9b22c2111a627ce891d0a38c42238d5b19622dec75e4ff997e221741b38e64a4930f845af500f92122d7a758c9f916bd3a2617b8b5e95fb20645af4c6589a62d7a604c10116bd35e65368b5e996f05d45af4c538f3a2d7a8eecbf517ee3e425afcb5f23ba314c65b8d831af2302484980e118c92d7e5af91dd18a632dc6c18d791812424c57e84471d0a3a2c31c8ee71cee42947e381c719552d7e7448b5ea3bb314c65b8d831af2302484991dd1d5a3ac457e84471d0a44b4735900f196e47747568d791d622bf42238e85225a39ac8eb86e92491302665b91dd1d5a161c2c5840b1812379a6bccd79196e47747568afd088e3a147fc8587189e44545a88b6116ee2dc465990491796322c796907923864454659858717963cb465b91dd1d5a2dc45bb914f1776314c7d68ec917923a8a7d6c58719662f2c7968d79222a2d8465b91dd1d5a2ddc5b89049189e41e48a78bbb1b32322c57e84471d0a3a2c31c8ee71cee003c1e28771181a438c85d8f891f0e11a43558c1b10963fdc1698faca387475c8e18adf17b22fc41498e2521be1dcc3229236a49b306c85d514f95fa111c7428e8b0c723b9c74c90a31bf2453c5ec4cb3996e4774756911516e2313c6598afd088e3a1474586391dce161c6048de7249a34d483c8f2d1aa245146c48d8722b63a6454790a31dfa40944c18cdca28b314c65b8d83189e4774756911516e2493483c914521262ddc57e84471d0a44b48eb8e6b2492038459f524d996e4774756911516ee313c57e84471d0a3a2c9268edb196e4774756911516e22ddc5b08d7915fa111c7428e8b0c723b9c5b48c53233a003c83e90f91af23b6c8ce8cb723ba3ab488a8b7715fa111c7428e8b0c723b9c73b90a51f8e3a247b9800f1d922f7465b91dd1d5a2ddc5b08afd088e3a1474586391dce39dc8528e89151e3bbc070918097bb2f740af80e11c25))))) (q (q (q (ReplayFast.packedGroup 6 0x471c70b8ea11a6e3c1c5c18d8b038e3a442c59013179a43543b88fe121c5434e6588e052472071c74850d5951e35746e8919b21a944266ce8789249548e6627858324722e3c8b6523996d648e46fd8b3788162e0a8e8c5831a1a37ea67ad15922c239cc6588e0516d6313c68f9213171e33249288b831bd61cec67a8df1066a474459b910907fa434a5becbd517a6361c0ad80dd1c4a3ad47ec4b7b96f62df46d381c71b5e449c7488a1b0b063dea8bdc6bb0c9a45ea86ad0d5189e385c8b650d5a1aa365c8088daf05a6057c5b89164a1ab071c7484fe19b9a3fe69258dcb1ef1365e7808f5522d940468ac916118963a82615d159205a3b742d991611856312c8088f009857456481685b31dba30ac8ac902d05a6038476e8c4f1b5e056c0e380dd22ca3a445b88e1722d930ae7f78f0096e33be465887d11726313c7838b831b322f042c5901316e22f347b58ed51a0a27246e68c2b1791385e6ab91c6a02345648b08c471fde40b257ad0a31bf2300c5478af5204a1ba41698bd895eb300c0708a8e989f05148b64e899a323a22892c6391dce39da744c4b51d1132464508c85117a330c6488f3d224a16ec2748e4e9987456424f9100a3df3b243b88e5522b247bc7f2918b220138ce3df88471ded3a3661b91592476363c5ef8ec91caa0d145a89100996b127c6428cb51f7619145298e4f20452bf60638afca2a31bac8a84ae18dd22a3a91dd159247530668ac8c47032e029c8bd9160a1970fd4865523b858a44027ffcd951ace363c6cc901e9f4b36747d24d5d951e01c47888d5c96b71b5c7b54ccd9e0233340138f7ca09f0b148584fa9842e23745c1508ba14a409c6f191bd141e4462629d13f222a22245ec5249a31e46447af4f8d9aa61d9c0708871227e43bc5ca8f069e2b35e478a4e5ba01e396a758ceb11f1945e6758917896773ac459d5007a00e2d7a59ccd791671467e6bc919ea447488c5af5241a4822d7a900d20116bd404e8079012977f49245df5251a01e49428c8cd79232133d667a8b5e9cfb35e473e510b9af2442a65bcd79202d46be8d78b5ea3e347c45af521da43a2d7a915d22b16bd432e8658b5e989331245af5213a4262d7a7aacf5516bd48f6807923c999333245af51c7a38e2d7a69dccb71a7540066bc90009c3b38745af50599d6241628f4cd7923d13abe6298eae9b9f35e46e74e9f9d3e2d7a72fcd791cbe422a91cd00f2471371e8078eeca3ff35e48ff4f2f9af23cba8d1d1a316bd486690c8b5e96832d045af4f359e6a2d7a8abd15716bd48ce7589232a37b35e48de522da45a2d7a8a9d15316bd43be8778b5ea2a345445af4ff39fe62d7a75dcebb1f993a6e74d8fcc9c7b35e471e4ccf9af2333a774cee91f9940268048b5e98cb3fec5af4f3b9af23cea663d00f198d3dbe65b8f6e9dbb319476e4e899d12371a5e1ceb1178533b665b8ceca18f35e486350c59af243126efcd7921853e769248f9ca18335e486050a198ca159a7a3d2491e8d3af67448ebc9eff3ac47bf4f7b9d623dea7bcceb11ef1386e7448e1a9ecb49247b24f17a01e3c5a6fdd00f1bf533667588cd89a0b3ac46824c099812194a722d00f1c8937c68078df09cc7403c7314ec398a63b0a62fce5f18be23226f2ce891d1638c46f28d1907a63c1c5dc8dc695db2bb48b64d23996e38145b58d23171e45b2691cd23042e3c1c88b91131ed642846a08cec9a47348c71d916c9a472d7c6bc8e0516d63dac8898f071a4635e47028b6b166a3fd46d78f2e9a4740246948daf21892cd66bc8b5f1c0a2cdc59a90c3218a04fc74f4b8d96be3a2c8c5878917192d1e8078d791d4a2d1c7b58c8b1c0a2dac5b18dd31a46374c7528c8b16c6375c5a38dfd1d9e085c0918e911e0e3c044e48f6b222a377c5918b1d22fd377e3748bd89a47444c78382171be206cc6d790c29bfb403c6bc8b5f1c0a2d9c6a68d1f1be206cc19a90c11ff634a457790ee9a8f35e47678f38a37744548dd4fa593922f246c787891f492be68078b6b088223746f84b47991632dc8078b5f15da381428d8b71168e31e45b18ef71c762be42c1900f196e2d8c71d851b1c0a2bb45b88e631bf60b042058f6f1e0e351c88b9113049637f473b4af99d222be45af8b4716c6348c90e8531151e457478880711bbe357458c8b1f1f52413a57ccf6f19da08b416091171e2247446f88f0715f22d6c5da8fff1bbd37f6893918e9c7732dc8078b710a3635046768f6f1c0a2bb416091171be2085c7834d2b96be059c5c6ccc91c61428628d916c9fcf31ec16f8fe69a23344468a90a09fa7155c4cb8fd2a31b31e4641918c9c0321747004aed96be2e3c7028b6b1a3a146c57690ef15d234a46958b8c9d1f12f48e24bc1a01e37ec5e08e62a36f3a246948d271d793f367e691b69d9f38d44268eaca2df2d7c6a68b7522dd46de8db8ecf1d1e038471d4e8f9d1e091c1a38dfca3db36047124b8397362e0c6c15029a052324c8f64b8d96be32dc5c68b8924752e066b291c0a3db3ab48f68deb1ce53a3e8db8e8f0dd22f6285fcd79217e430c6a28e6121260e9c2ed9120a36f2a3c8db4afd95fa3a1465c844719622df45c08c189cc332b47308cad17622b848ed4e619dca323c6c1507986ce1bf48498d0d1d59358e60485b30ca5445658e8b23223145666478c931ded3fbe5af8fef22b2) (ReplayFast.packedGroup 6 0x3b9c745863896bb381467c8b2b1e4e46f44b48f7099f32cac7938fc7163a33e48528b5d088e45648b08cb11d220a5c71a8ff322b22c748b08e35052e32c473b8b1b161629345a091af1cbe34c46968d27151e401c8d190c7218a3adc8168b8316da0f7c2f48f6b1ebe48ec8da4ff39c0a2d9c7f94b5d9f8e429473b8ee70c723a147454ff3a18a377c6948d27025e2e0c0728ff316ba402267ccfc719f2463c77386391d163a14875844699f339dc8524bbf981e3a828bed17d1ced3d9673c8bd89b13330c8ac8f870ee216ec7288cb5220135fe6458fda9cd739ac601517da2fa3b9a744c0131d1138467308ee50ada424a59bc58b166d459e5cb8d570dd6402278ecfe71f7537e66d78ff299cb30c41238ce4a1472e4c6fd4c0398062a3c8518df91e3a300c54791672146038412390249e3b1ba45ec4f5d8dd22f628b3cc03151e428c6fc91670dd22f628b3d167068e3d72617ccb1205a48e47484d699ad23224617524b9706424a620d15922c12bd676790931f5240a27aed0a318062a3c070902499a333446468f5c981f434c5bd923b183245648808c0f179143ae5bd8d8721a648ec60c915922024664607cdff0ee639541a28dc496f745b48ac8b7b1ed6303c88991611ce643ac57a8ef921a63a846618d8b1832310425e924b1e3a3eec6e58ef71bd6182491b8dcd1b5e02ec748848d17852bd68ac8b7b1ed6303c88991611ce632c457a8e991dce18e47458e8521a6384469a8d8b1afe36247808f5f222221c46a9847b1f3a3d945df87f1170637ac7498b95153e33e46e48b5e99f33a447188cf9047e174c7db4e11a1a62dec6428c0f1ed638446e5924b1e0211ec35c911113aa3a42708d0d315ea2dec74c8ee70c7232148ac8f6b181e444c8b090eb097a38145c38e73151e30646208e1121a62bd45bd8e99190a45647b58c0f2226458487584bd1ce632c460c8c4110e2354c78f8a8f1a7e352c7af91110e662edc155860b001e1d8c561907d233633c46f08c9520353c7e7ce8bbf170637ac54f8f1f11423a42708cf0119863c747dd8ef71bd60d143048967048a366484092371de6482c7438e11208e3a446e690bb1f1236bc27a8c730a1a2f0c6758dc31f5e47da607caf516f63a6477386391d163a147b590a521a630646209159181e34d46ba916d0ece440425e8c85238a32148ac9101097a34d460c8c4119863c747dd8ef70c1248dc6e686ab236e38c28e2cf011a7e352c4388f5f0e662edc155800f158647147288cf11b861bf41cb86e91f7630245ec8cb918d20a0c8138f9f00963a4a6bacdcb1a6a434c6428d7521a632148ac91011a6a306469f86b91ebe3a4415588a11d1d35d69258f00981f2dec7b590d31882303c6ba8d8b1b123c047c686b91d2245b45c390789f1b2dec6078d8b1e0236247b590d322b245b47c68d5310e203848808bb1097a37b283cd0811f19303e8ac916d22021d9c57a8b7b1d323b9c31c8e8b21a6306462084bd190a303c8698b7b190a45648b69101097a1d9c7b58c191aa621c407090ef172a37b435c8e9111421fdc8e289d503464592607cf0119863c747dd8ef70c12259c6cc92371d0e37343558f871c62372c6ad8d191d79492e66191592202306462084bd1e3a3eec77b89671b323a1c9254ded9bb6434c6428b7b1ed630646208bbf1f3a2e0c6588ded2376445489f8c0f068a3f0483c8ae117b1383646885bb1f0e3e244258eea96f712c48b68b7b21a6306436b8531234a35741a2800f1c1a34ec7af8d7f176d38368ac910121a631047028ea119862d425bdce7709622dec4eb911096f739dc2588a8f227a42947e38a8f0d020b4c56c50d3a2b240b48698b7b1b1649448b64b7ba1a632c48ac8b7b205a383484d8e0524723a4444387f713aa1ba45ec80e119e5426e8ac90d3196240b4627909b180e2cb45bd9159205a434c70685b30dd22f64070901117463fbc7808daf1ff23a445b890a5242e1b9c813509b9706385c8b64ff993aa1fdc6794c0796f6456481690d31c1a1f4465885b30dd22f646fc80e120223be46198c0717662e8c8cb8fef1e023fe485d8daf03463aa484d8b71204e27547484c07a2b240b48698c4f19622e0c70b916c9ff336646278763158643d47438dcd09d23a442c59013179a3fe476a4ad995b2301c6028da89c1b38348b64ad99fee30045ff8da89c1b38348528fc7151e456486991611ce632c45bd902d189e2e3c8758cc924a2312c56c863919562ddc1cd8e631bf62f046ea8b831bd6385c2058d550af617b47028e9115860f34717878d1d0e25848848eba95b3456481690d324a233247458e311b3a458462590eb16f62b62706ca8f21a645648b08b7b205a39dc77386391d1645b48758cc91c6249446258d9d15b32b640078ac31c1a37448cd8e870a1e34aa56cce8b22b240b46648e3121a645848758c3316f6312c56c8d5503463a9c64586ab1b3a438c87a919b0bde16ec6955251971e32c46278f011d4238145b5923924a233d46638b829a5744249258d2b1f09331e1cd8cc6a1a72dec8698b23163a27543fb8887226a426c5ec82d719c1445e88b911319da3daa869d159205a3a442c190d31d22160c3749126a1a7434c893cdaf224e286c9194c2b9ea633fa869c60f222d2dee8ac902d16f645b4658915922c240b462790eb21a61f446158ef92022)) (q (ReplayFast.packedGroup 6 0x26ec6458ef7185231e48dd91611e0e38d410b80271d2240b478091a11d921dc4720918aa02f40247208e911af2039480b8ff49da72a3c6ed8f011c66330c6079159220212f461b8ed3190a3eec1a28e55234a482c7e78bc90a6238fa6edcc8522da21c46ed91592202381471c82c516f62d948c78b671a8a354c7b584b11ede445c60c4d539c0a45648b691011c720b145bd8b65231e39f44388d53199a03843b390ef172a2e0c658913f1a9213e47488a4712d246526a4d18f1a8a2d9c6d790c4999b381473e8d4516ce354c6ed9113188232c46668b8316722e548048b351fe92d9660188711cee3a6485284b116ca35246768fc7151e3c448ae913d213a2c6c59091189c73300c8b6887122b244047028e391952300c71c8b7b22da21c46ed9159220212f461b8e051bba3eec1a28f9d1d32463c5b38d4509f233347488c41222e3dac5918b1d222a45fc3748bd8995332a45bd8e05231e2d9c6a28daf218932a673b8e99214a12c45b28d4919da3e747e38a8f0d023c4465483451db2443a7cec87109622d946a48ced234930660628c41199a467a71ccc3722b244044dd8e391c3236947264e39a2b245b488089bb10e2354c25e8c37128a259c7dd8e391bba30646e183d91d221ae47ce8f471a6a3764827877307be3b648288dbd18121d9c54791b11e323e0271ec8dd1c7940ce10b8b911be13c7661b87731caa386472783451e3947fe6018e6b1cee303c8ac916d220212c474c8d8f13922f246188ec91caa1dc41a291ff206637348ac910113922f246c7916d176647bc63a8dcb16b92ece6e6916d1d2243947489159220227245e48e55068a3b243b883df1862363c8b68e05181e1aac5058b51205a30bc6278bb3247246ec8ca8b5f16d62e3c5478bfd1a3e44a48078b6b090e26ec1498f0b1e623a2c2c18eed0f1a32e40638c1720993c2e5af8b6b171e2a3c5fe8d1f1e163f545748ffaa25344a47988fb31e163f547a78bd8a06744b45a8902d171e313c6fe8bb31d9e40ca8ffcc0322b244048b684b11d3227245e48e19002e39541a28ec91862363c73b8e05181e47948ff8b4d16a240b46648b6b1c6231d47488c2f0b0648e489491bb1b8e21741498bf10f1a39943968cb8a3ff39ac6078e2d0c723cc47738b4ca06713a474850e59c62176467c4c758f1247ba5a6cc0322da12c48ac9101169a3a6463a8c4f205a30f48728c3d22b244043b98e551c9e0d1477b8a53206543966d28c6c98eb300c8b684b11d3245648808b4d0ece31d4601916d09623a648ac9101169a46648b690851a6e3b2472a87711766322c5bc90e498eb40b47198c3d18ea1dcc7278ef70bda294c8ff4c759b4a31b25d9d16d210a355c69b8b8f22b2440477b8f070bda3b747c48ddd1bf947967359159220245b47458639181e3b9c8968e7723ca300c77391592202322c6cc8b7921ea439487187730b762ecc6e9849f139240b474c8b751a8212c46768d5c97673b9c73b90a51f8e3e245d98c751f9e374489e8e79171212c48ad8da521692e268ae8b891cee42c461d860f15b12e26298915aa3cb3bdc2f68b4d23ca2e248df8e6b18062e2474586391dce45b48ac91011dee47942588e990ece303c8968b4d0bda39dc7198a53187a47fc5d991bb1cce355c78351bfa05a2e3c8428d371aae3c1c8dd8edd176646fc6fe51ff9d9239543b883451f123eec69b8b6321dd2e267358c031d1618e4773916d22b2440477b91e509623a64607912d169a313c5c4902d1c66294c61e8e6717661dcc72a83452065399e7358c031d1618e47738e99187a294c73b8c0f225a46ec783903f01c23be48d18fbb1d220d147e78e66a3cb39ac74586391dce303c8968b4d1cee42947e39159151e444c89e8c411e0e47946ab853122b640fc70b8ef92346313c748902d23ea294c61e8fbb068a39548cc503f9cd631042f68c0f225a3a2c31c91591c0a26ec5e48c310ee60f7c7648e5523621dc41a28b51205a30bc10b91f5231646447c483531c9235bc81f4b4d980639dc8528fc71a9a347c8ac8dd3093e27248168e9916ea2e3c6a084b119da4874547913d1c252ece6018a8f09623a644698da521692de68b691591bba38cc14f902d1d222dd45c78c4f0b0637ea5aece3119f334640ff8d5b9ab63af2636d0b318da42da7eccbd317aa3f62793d17d214938be7e390a51c5e39dc8c78b2b1e4e221c67c4e2f9c5e3a142239159163a45845ae8b791bde2ecc5a68f709767283c9164b4d99f22cac4b48f2696f338bc742844716f238bc742844722b22c748b08e73191a37ac67c8b5d16563c9c5a68b4b176633e45958f2701c225a47b84bb3951e2ecc746902c96f32de468f916c96f333e42748e2f1d0a111c6459159163a45845ae8b0b22de40b48e58b790c1248dc7504b7999f238bc742844722b22c748b091cb1f8e42945ae8b0b16563c9c5bc8bb3151e47fc5888b6123e245b2746cc4f0fa22f028a6cd43141e333a8ffd23b09623daa5d9d1cb1ba230347504e2f9fe63f1a5aecdaf16b93fce74586391dce39dc8524b5d9c0a33e45958f271f8e2c7491a8b5d1bba3fcc742844722b245846588ccd214a39cc73b8ee71ebe18e41c98e2f1c0a45648b08ccd1bba2ecc8ff88dd229a465c7b58e8d1ba23032717cb831bd6085c2938137205a3cdc16f8e2f04893fce7e390a51cee) (q (ReplayFast.packedGroup 6 0x3f0c5df8b7b231e38d48748bb117322ee45da919718823f0c5df8b7b231e38d47489159189e40b47808cc3185a30dc77c8cb11dce18e48b68ed514a62cbc1a289671d0e462c6e58ebca1d33a445918cb11e0e45b476a8b871e0236648ac8c4f205a330c6168c371df2228487484e9210230348228c2720f6394483f9095165e31f46378883241a3242780cc371e023d548b64c2d98824564627902d186e47247808f5522d92c8e61b8b23161216cc6168b9722d92c8e58e8b2323522c9c5928bbf1c26444c2988f6a989f300c7e18bbf16f6463c61b8c4f17261f448d38bc11bf6085c5c18cb11dba445c8898d411ed52efe7e18ee70c723a2c61b915922da44045df8b97231e3e9461b8ea122b2440461e8e33215a30dc7508c3d1b1e45648808e551b4a31b2856c345215a32d43b94fa5a05a313c3e88cc916ea38c46fd8dd71bba3b3c0918e911f4a3c02856c9c91791368e6408da3010e42b45884fc39f8639dc8898cb11daa300c7e18e77214a3f1c547913d1636384c91d8e6b186e3a940ee8b971cee3f0c8898ef919622a3c58b8c0f22b2359c6c789c920563a348158b171b1e3f0c73b90a51f8e2a3c89e8b1b1c2630dc8898ef9188230f48e48d891b32183c77b8ad90dfa487a746d02d189e33248778e171a6e3c1c5c18d951d1a2d845ba91990ee63b245f38f190ee23e648968e312362339c2868bf51af548ee2988e98a0573f0c73b90a51f8e2a3c89e8b1b1c262c5c8158e6b2476372c61b8ea503ba39dc7e1911318822a3c58b8c0f091a2c2c7358b171f8639dc61b8dcb1d524444030848d2476363c8898c41181e36bc82c912d23ca38d46e68b3a96173d445858a4d166e0a5c5988d5a966f39ac70e8cd91c6238d4896502b9d220d4c0af91109ab744b46ad8e30a0b33a147188e930a6a4162754d0a51f8e2a3c89e8b1b02be384a91dcfc31cee42947e38a8f227a2c6c7098b1702ce057c8884fc3980639ac58b8c0f1cee429461b915901c212c474c8fc3247640b46278b931dba1f446208cb11df23aa475289c91992421470b8d371e0e3df45c18e8d1b4a2d845ba902b18da44b44dd8e910ee60f7c7648e851c622cdc80987710d5637545e690e31c2a372c4c38d631b7a414270acf990a1a3a4c6bd83a51d623852754d159220148ee6018b1709623a6461e8c3722b24404719923b0ee639541a28cb4a477300c58b84b11d3230f491d80e11f8636948594b17986e3c047aa916ca04b429487f9027204a2c5c7948ea896372c6c5908ff4986f45648b68c37205a48dc73b92511cd6300c91b8e771c0a456461b902d22da33246278b8f21a644048ff9113188230bc73991f51a3e32346f58af9225a38c47d28c0d1d3214c46ae4d1f980648dc73b916d23fe444c6208e0522b230dc61791f5151e44f48528fc7205a2dac6648b8f2202347c77b8f071a9e487470985311d3227246c78fa51c6240fa928cf0124a2484c8895237a2b230dc8168c4f22da2e3c86991011c0a463c57c92371e02446c4e492491d9e085c7488b8319622c745918e3b186e434c8c78e0522b240b48b68b8f189e48dc7808ec11dce18e49248ecf1d222be410b8b8319622c8c58e8cc91d1638c4880911b13922d1c8fc85bb1e1a46b45768f6b22fe314a71dce3b1a463dac88c917f0dd22f62924cc3721a6463c8ac916d220238148168b8f189e48dc780911b13922d1c7608cc91dce18e47458e3116d649246fd8dfd1b0a160c6918e9123f216ec884523796d6351409190c1036637c288dd16d22b230dc8168cc91dce18e47458e3121a6463c7028d9d223630dc869918f22b240b4627916d171e440472a8bc9246e37745bc8dfd1a4548de8ac916d220239545e48c37205a332477386391d1638c4869918f189e2e3c70292371dee38ec2f681d51ed6415c0f38d231bfa3b3c10b8e9123563c1c58e8b232376445454b917f20a22bf45ec5057a2da30dc8ac902d189e434c8c78ee70c7233247458e31220239545e492371dee415c6ce8e05171a414c6f291ad185d446e0038ec122363b9c31c915922022e3481a8f5f1d21446e77b8c8b22353d7e8008f5e9d8338148ac8c37205a2dac627916d171e37745bc8dfb1dee160c18c8e909a47456461b8d23205948de6ce9159205a2e3c7028af9220232345d88c8b0d5637ac91b90e71d8216ec83a8ecb20a635cc8d687891bfa3b3c7484c37a2b245b48808e05186e12f46ed8f01181e330c7198ed31dce18e47458c851f760d1430489671ca2415c74391a51bca303491b8e911b9a1aac87251a59bb63c04661915922da440471984bd186e3b4c6428fbb068a39545e489671d0e3944607918f1c0a2a3c8d2920b1f9e14c47b59113188239cc6898b67191a30346f58e91025e0e9c9148dde9a273c1c5ca8d5722b2440472a8bc920ae3b9c31c918f1dee3c1c2f68f3d1b9637cc7af924920022ee475e8e909bcb3b9c31c918f22b2440477b85ed1be63cf47af92491b9640046f287891d213af63c483531d1637947188a8f12023af49058fcf21de344c5ad91649be71ccc81a8d850e4a35bc6f94ed3980645b46ed8f011c66330c8ac9101097a30dc68f8e051cee47fc8529113151e3f1c89e8ed31a9a2d9c6418c031caa46945e485311d31320e1a280071f762d8c641921d1dee3c1c70985ed1aae14c479e8e99202e) (ReplayFast.packedGroup 6 0x2ebc60151039ec6440a74dcd551d352c7e7b18b1f1b8137a658f8de895df3a147454e999d32300a897ce85225d3ba66aa8ee89c273d8c58f8e129c9339247354ff19ec62c7c7f84d7f963e3d8c4448d7ea3333a146018e8b0c723b9c74c4e3f98063a1474586391c7e466471f8aef18663d9c6258145238130ce7178c33163e3d8c169902501c243ca619cc331b163f7456e51999dce3a648cc8f67028a2c628cccd87213e32b46e98b191d4646646ff87731caa0d146e281451d5935fe3c18e1295d73ab48af8cae988b359c6c58c331fba31146cd8c8919ee1dcc5e48aea9c7f300c7428c3315de38bc74586391c7e3d9c7738e771d32359c6c38d7f1d0a35546b38e2f1bba3a2c31c86bb0e2a312c3268c9b15b239e48a58e5b17b23bd44e48ea31aca160c7028e4522ce2e6c0328ee9017a48ba77acd550e2a312c35d864d2296361c6b38ddd1dea197c8b38c4f1c8a379c5b58deb00ca3ba405e922f1fca3a8c72a91989937312c8e04d7f995a427c58c8ea31afe3a1474586391dce39dc56c8c33188a1dcc64d8e111ece2e3c6468ee522a238145b591d09937326c8ed4d7f9b4a31b271fcc031d0a30cc5778e8b0c7238fc7308cad1e5a3b9c73b8e991ace361c7ee8e79213e35fc7a68ead16322e3c7518c6918ce46745c78c331fba398462287631de645046aa8b8f1e5a39845bb839b1bf6371c5e08d0d224237ac8498e170af63fac70289610f1a3ba28a0cbd92282471c70b8d371dca322c67b51419c0a2dac8e881c7212546768ce8daf1bd6450416981c7204a424c6868a1b2026160c5e68f7e9937327464d8cf69c2339847089093176211f48ed514ba296424c62e8d82a45f2fc46198c451c4e15ac405922e9deb3bd47024e5b9cb638847024ad99ec62c7c8528f290c16056c8138fe715b135fe742909f15de30cc6c38fdd1d1618e47738e771e5a32b47308c4516323a8c6ff919923b637ac3b98ec91caa38640078345217637147568b8f228235fc6aa8c491b423a6a6bfce0517e216246bf51419d0a3a2c31c8e7917b22ddc5e08731212627548a0509f991e324c8ed50f382be384a56ece85163e3d8c7178e8b0c7239e45ec86e90c1e384a71fce2f1c7e2c7c7b182d3204a03840af8e12a04b3a14745863915ba409271fce85163e3d8c6198d8b1c5e3a2c31c8fdd1cf22f64374860f1c252b767738e7695df2b74577515f9ce6324c8af8dea95bb12c454750539b3a414a577caef1ba630cc56e8c031d0a30cc5778dd31d1618e424381a31c7e3d9c7738e991b0e198c5ef83df1d9239d477f90f3195a05148e04e3f9d0a30cc5778dd31d1618e471f800f1d9233fc84f4e3f980649347738e9895bb3a14745863915ba38fc7648cfe95df3fd45775159a2e22f627fac4b1151d2c6665691c095df300c7428e8b0c722bbc5be8ee71d312bbe7428a8f1d1618e45778b191fe92bbe7428c03151e3a2c31c8e0515de37747b38ee71cee3a646f88c1d22b12bbe7428e8b0c72427c57786631b0e30cc0d190bb001e3b246d290b695df2b747648bd722823b9c73b4f43a3823d0c8dc4d4f801e2b74926cd87187249327facc331fea3a146018e8b0c723b9c74c4df196d6347465691c1171e37c419a84412242353c6ab8c6515de43ba60ecd550346121c3318b6b1bba30cc35d8c4b0c9a470460e8b8f1be237ec3c68dc31dd2420c8118ea30ee627245e4509f9d0a300c74586391dce3a6258ccddd1ece396c5ec8e791dce39dc852860b01c2409a7facd870cc63fd456e8ec91b4a42da7fac6631b0e30cc0d190bb001e3b246d290b69c1b2b747068e3ea2b32b748a08e0d9d922f5a8a0ce851d1618e473c914122c92c7e7428b1e9ec73d8c742ce851aab30dc2234da19b42302a575c7631b162bac6aa8e0c9707378c8c791bca1c713bc8714e3d9f5238f48608b83206706cc8194fd99d6a3f62871c46f1ea13f9e44487831c25348611090c69fbb46c43b18fdca2a3355c8a84cf79e322f9c67b901a9b3f367c690518f941e3d427afcf5f231d320664083ad1d92395470c83451f76383c7f38d9f0c8a438a716ce2d1cd52b6e56d9159088e3a147454adb8c723b9a58fcb1f1d1618e258fcb1f1dce39da58fcb1f15b62c647fa4e2f9c5e427a7b1cf6319a9313e5c9865f1bf530de8ac8c37189e40b45df848d1d223f0c8f08c2c9f874564627902d1f86330c7804fc39f863b9c31c8e8b186e2efc1118cb91b864564627902d1f7a4564627902d190a394431286091c623f0c77386391d1630dc5df822319721234748915923f23f8c4b091b30f123a827decfbd01e24402718cc37177e3f0c77386391d1638c48b6832118912efe7e18bbf16f6463c77386391d1630dc5918cb118822ee45c190e91c362c8c7808bb91e0e36648748cb1170631048ac8c4f205a330c6168c371df23f0c5df8b7b231e3b9c31c8e8b1d0a439c2dd86ab21e9439e82986ab1c9e439c30490751d9645b488081dd212a35cc65c8dcb134a20c47498f7f1d620a0c188818d22722d6c6044e1b9c6227b42ec8535236e386c5e18f7916762c5414b8bd1022243045bf8b5516a616e48508aff16512ee66208c3717723f0c77386391d16310461b922b1c622c8c5d8919722b2313c8168f01198630b477c87892202294c8c58e53165d2ee6748916722d931065918c371882)))) (q (q (ReplayFast.packedGroup 6 0x3a8a5e4cadb17923a8a7becc3b1efa39541a290091efa3b243b883df209639d43b991b117e2363c61d8d6715de38b47988dd716ea322463f8c7b18ba324c5b18e271aee3e1c7c4884b1dd60aec3de8db71b9e43049148d4322960d4c8124c899efa340475150099da23ab2680cec91a013df67178cd7204a03840af8e129b9f377c6e78ecf204a19f48a54e6f9ce62d9c5778639246a39bc7248deb05763df479f8217237a409259ace05226e409466b8773236248a433e9092972338145b38e6f2242085c5c890c51e5e34a47a88b35201140ce5b18e0516ce39bc6ef9033173544de6f1918e9ecb38bc85290c91cf139be09788dd1bbd432637491cf8c1e384a6cdcc311b1e359c8da87731d921dc46cd4e799c5e2bbc31c8bd91cf2473c8644b059c5e2bbc31c8b09160a39bc7b24f5f95b637cc7518f5f1792452c76491369be730c46c78d67236a1dcc1ef8ec91e361dc46cd8bcba04221946f98bca9b3746c46cd8c89206a33dc6ca902299772a3c070829318762fc45ea8bd30ee6386480d80170a0a14bc7328247133611c46708cbb235e336a5b1c8dd16c542965778639214a2e3c75a90a5171e2f545e98b071812458c3b9901b22c63b243b883df1cea1dcc14986631b1e30d442e8b871ba63b1460b8c1b028a413477f8ead195e36646398c711ce62e8c6658dea9d6b32b4773909f1d323a8c6598a8f1e4e32b484f8ea31eba198c6188dd317aa2f4c5eb87731caa3ad480d8345090e3f4c638814520cd32ce7008cb2960f2c1c6e98b8b028a2f4c5ea916b0ee6406c2438ec90ee23ad43318d8f170e2a3c8958fd320a63a6c68c8e8b0d8a3d2467c8d991b9a3c74756512b9e4e1ba48958bd897972f2c8114f1d990a3c72583caef0c723b9c74c4b8f971e2c1c71f9085184a398a5c7ccad238130968b18e19002e2f4c5ea877320360f7c149866318492c1e58390a5171e454a583ccad2381344671f912d1a221ba45ec4b8f97a62f546e9916b0ee6406c2438ec90ee2198c6c78a8f2092155c8bb90531d3634641e98e8b0d8a3d245c78dd322d63b243b890531d362a3c1e98d19160e1b147a48773238237bc6cf8dcd1bf12e3e6cc91c0a14b42945478e3f15de18e45c78e051bfa2e5c8658d57172a30248b18dc31fb12e566568ee7213e44847518e99225a380475687d116ea2f026fecb8f1c0a38fc5778639210a39846568ee71cd23a648968e1f1b7942965478aef0c7242945478bd517a637f45ea8bd315de38fc31c8b951e0a38345eb87732422406a706caef0c723b9c74c4b9595de18e45ca8e0d1c7e155c2438a8f15de18e4773912d1d322d9c618866317ae45dc3b983df1d92395473a86e917b245f47e48a8f1a2a2c1c5eb8e55068a3b243b883df20861dcc6188d9118ae366c6448aa31f0e32ec8538dcb00c20d4c6dd8e9b21ae3d248c28e1d18b22d9c6c190291bde38f46cf8dcd236d387670e90929f9339a47e482191ea644bc8144fc9868a2d9c2438fc916a2031c8148ee91f52218c3c68e449f933f7c63d8c7922be3bfc7dd8ead072638f469c8e48972b2a3c79386e917b203848134dfd9c0a37f45ca8c310cc62f5c3b983df203639d424391831ea61ba45ec8fc922f942967738e99214a2f5c3b98c6b1c0a2c6462490cb1d3634dc6ab8ee498132bbc31c8ee71d3136f67568b930fa22dd45e08dfb15f3085c890508597e2381461a885d17aa2f4c842866322c60a4c3b983df1caa386480d8e75002e305c60d91831cca413460f899b08e231c465d8fdea10b2bbc31c8ee71d312e3e5778e3f0c722e3c71f8e6322c6386400b83df17a62f543b9901b0526198c6124b8f9dce3a648968b19213e32b47518a8f1c023ab45c7908515f2355c8904dc3970e458c70c80171d921dc41ef8e750ee60a4c3318c3510ba2a3c5f88e65182e306c3b38dc3209a3bfc6de8f53204230246398dcb1e79309661a885d15de18e45f88e651b5e305c60d872d1c8e44b491a8e489cc72bbc31c8ee71d3131ae3318bd317aa42945eb877320363ad42438fd30aae39541a283df1cea265c71f912d1862427c6568b6716323a8c63580c718e23ba47318c251d59398e5c788630f1a398a852caef0c723b9c73b90a5151e3d7607090271eb934465b38aef0c723b9c73b90a51a22409c8b8914d160e43448904fc997ae3b243b890531d3636bc8ab4b9595de18e47738e989bfb2a3c79380e1204e1ba45ec515395de18e47738e98a4232a3c4cb8bd71d92155c3b3866307be121c8268e55068a39d43b9912d2422454c10c8f5322be3ab45c78af91bfa2d8e10b8b9aa2a71dc46188d91170e414c74d8cc922a62d8c5ca8d991d5a3f245a88eff1d4536668af8def204236646398f889e0b2a3c79386e922562f62612cfbb184a3c148c6512b81c2409a908c5571b223b9c74c899717ae3b244639211151e3a2c6d79156a4233a6c0b392109c3b0a5c70e50499e4e41243748bd8a25f38f477f8d390726392271fcaef0c7238fc773912f22562e9c5d58b9b22f62c748be8f291a9e3fd474c4d4f9872353c9268ec918561d8a772cc0b1dc938fe71f8e2f096214c47094ea981c23aa2793ce851e4d3fce7428ff2a2fb3a148be91709d173a1474586391dce39dc5fe91710dd22f62878ce8521e1475e74291d6a25b3a148968e6a986f30dc84c8fcc975f) (q (ReplayFast.packedGroup 6 0x463c8638db717d6350c57786391dce39dc8c790c7057626ec7249157044217a474d8f51245a2e6c7a990a720412fae5f5901917ea32547ff8e49044217a47a8922d173637bc6b64ddf87be39d478d877315de18e461d8daf218a377c69c8db71c920aec6c050b39a86463c8624bcb95de18e47738e77179602b44e48ea9204a3cfc15d8e491a7242cc5ba8b84a16702b46ee90b31672431475690291ea20a5c8fa90929a4f2d9c6d7867d218a377c7978d27025e3d448aa8b412495360664a8beb203146465778e3f17aa38b47989199214a377431c8e0516ce46446c08aef1c5a3cc46c78de11bba38145b38aef0c723b9c73b90e31e5e377c7a889c116062acc7614de19bc239e26c0cee71cee39246c08de11cf2438c79790c51bbe3d4409f812f16063cd48908bbd1d3d37865f88ddd1c0a46445b38c311ace2bbc31c8ee71c9239dc15d8b83204a3cfc3b983df1e3639d46d78ddf1b6e325480c8be91bc23bfc65190231b2a32746814bd5a14a2f5481991631c7e422c8968aef0c723b9c73b8cad1fe62a3c67280e122ca33848d7852f22952f565ea8bd3214a377471f8aef0c723814688916905262174612912d232239248f687731d92386480d8351002e14bc66851699c0a2a3c6ee9169195a427c7968dd31e9a37c47564f2da2d22bbc31c8ddd1c0a38fc89691911c9236045b38f2d0cc630c45ea8bd317be1dcc1ef901b1e360e4c2128f9f194237ac0978daf1bbd344657786391dce3a628b1ce3f211644b457786391dce39dc6568ff3151e2c2468e8bd517a63774618866322c6198c71f908b225a2a3c5ea8bd31bba2bbc31c91911a2239246c6899717ae1c2c3b983df1d92406c78d904b118e121c1c991771f1e3e7c6508c7321b1458e8b1877307be3b2480d8f1b1cea412c46384871eba36946c6855722ee3c5c75690490726307c7c78f9f097a0b7c86c50499c9241245b98bd922e246bc8ed914aa09334e46ee8daf2189460e6508ca71f3d37565c987d11bf5476e50e89a123b53c5e5ba8b9322de1f445a48f171baa11e28b1ca8f17ae3d72845d12d21160a4c61d8f271b1e2f545e9866310ba458c3b983df1d92406c73a88c7230639d478d8aef0c723b9c73b8ddd232239241c9842520923bfc7cf8edd1c52328475690291ce647d48498deb025e35e45b38b2d1e722eb48615183a30632ec5c38c17183640848268c71183d422e8968a8f1e4e363c5848d1d17aa2f4c6ee8aef0c7230c4331908b0ee60f7c764901b1e3639d446384871cc247d48e4903d132e155c8248e491a7246447b29029212646bc8be8bd916e6158c862503d951e3c9c7ae4b859d5a457c6574edd951e2c2468e916f17262d9c59687d11dba3c5c6fd8441129e05145c2903d218240147f88d290d06402a859cb931ba61f446fd4e6197a62f546c78a8f1e4e422c3b9901b090e3b2446383df1cea3c6c3318c31161234746ee8aef0c7239844cb85572092392469c9191230638a47b28eac9cc32a3c7938f5c9ecb2dd48b790c1169236dc14e504987263e7c4c38f8e9adb3ab4714c7bf108e408a845ca8f17ae3d72819caef0c723b9c74c4cd19c4633428b4ca8f1bba2bbc71f8639225a45a46e980ad139240cc8af8ee71ea639dc3b98bd7211540ce7568ea31b5e40ca8b4cddd1c0a38fc577912d232230c45ea8bd30c7245a43b9901b186245a476488c707be3c6c6c78663151e39241c984251c523e7c6b689872092265c7c8508b9c0a1ba48458bd8a14b38fc57790a51c5a46647988f651cc242cc5778e3f1c5a3cc47be915f20a6374c4e48219195e39cc5ba8b930fa237ec5e090a2a0a72bbc31c8f7d1dce39dc8af8c3b1c7e38b4798905315de18e48af8d8f1792366c7248d391b5e3402829cbcb1d9239546cd8771068a3924768902920a638bc070815f1c25414e81290530cfa3a6c8498e351b5e455a859ccad213e42cc6e98f4d1b7942ce65691991876343475690b31caa0d1476850b39d5a466461d8d6717e23b446428345216635c48308da51d8942ce61d8da5216539867b28aef1c7e42947168f3123323814730915f195a37cc4e482191ea61dcc6d78e6f195d37ce57786391c0a37cc7248daf246939867b28aef1c7e42947168f31233218e47308aef1c5a3cc48cc8df51cee2b6c7e58f5f1c0937d68cc8df51ba6272410c8ea31d5a36bc8194df59c0a466461d8aef0c7237d48cc8bf11c0a30ec6d38c8f226e409466b87731d9246c43b8922920a619f474d8cc92371323e8cc8d8f1c0a359c5778639246a39246f991b518fe31e46478c9316c61dcc80e8b811a1e3cbc8de91b11aee31847a84df59d5a3b441a286091caa335c6fa9025226e48d26fad169236a3ae46fa4e619dce427c73b8e611e9a3ab46d78b909cc32bbc31c8ee71cee39847028c3b1c7e38b47988b35246a2e447248ead236a38ac7684ec5987639343ec8ec49a1b2bbc31c8ee71cee32b45ba8ccf204a36bc33e90bf2296343491e8b19179e45448904ccf96ea350c8c78ccf15f243128abcd3922ae40266908f509797363c61d8da52165366e764877107be3c6c3b98d8f1b362f2a680cb751ce6333c85190c4979330ec6d290b2a31f24ac8c750a3842e2d627becaef1c7e38b47988f7d1ba6272410c8ea31d5a1f445b18b7521453df671f8eb31efa39dc56d8bc91a02) (ReplayFast.packedGroup 6 0x3cea627caf51d5a313c0a291c0a2eb39541a2917519023f7a896c6e9151d2d9e70f8caca23b2cac8138a8f15de18e47738e771d3244746c9904f1b0e2f5c72a83451ace2fcc61887731c4e0f7c3318a47132e2d9c8968c8519d21ce465b8d871bba387c7dd8f53195932de6d78f2e96cf364c8278d87127a2d9c57786392296475c8008cb7062233a47248ddd217e16241d1870b230a391a88ed1190dd22f6257acaf51b0d44b66c38daf15ea3cba8ebcd8722963ab44268cb6a04f2a3c577863923b2409c0708a8ea04f409c3748bd89a9b35346c3d04f1b0e475c373912d223a275c7b8511d9b0e4474709902512d644b258fc7fb12d62c7a88ecb2b1b0e44b4577863923b2292c87f4d87a25a12c4547512da25a46648eb904f1b0e3c643b98c31223a3694636511d97fe3004827911d20ee3f447e78c3918fe3f7c5c3909f209e361c8cd800f1b7e2a8c7f1864d1889427e84f90bb18b237743e88a391c8a3d0c75150bba09e30c46c38f190ee6466c00790bb1b4a12546b54f439e861ae490c8f47178e2d628ebd04f23ae43f288ecbff1802413c7028c311e321dcc83b8fd11f9e361c88e8c391b4a31b2896d12d209e2a3c06e8aef0c72476437380e1204e1ba45ec509fa13e32b4751511da09e3c643b986691b4a447261cd04f1b262fcc61c8d691fb631e47ef4b2b9656413a5ffcbff209d364e6c9904e98033004827d04f1c5e38fc2988e129c7f12c4827d04f1c7e2df45888db91bba13e401381b51c3e452c5cd8ea31e9a26ec61e8e0f1b4a39326dccdb91c7e3d546574b1196fa38fc5888db91c7e3d546574b118246387c7564caf96fa32bc702504f95de18e47738e989b7338fc5be8d451b72413c5888e05219230ec67290c51c3e467c923877307be3b2470c91b1118e04e400b8fab22be472a7d5cfab24023ba46c688b31c4636bc5f490c71cba47746e58223237248647bf8bd116b148066728aef0c723b9c73b9200a09f2bbc31c8ee71d31491e71f90c51c3e467c8af8ce5219230ec9238aef0c723b9c73b8ea8a48f40946c688b3248e413c1d68c5ea33f2c4467290c9233e42cc5ba90291cd2315c57550b395de18e47738e772166377c6c69024a33f43145888ce5219238148cf8b75205239a462b8aeaa33f2bbc31c8ee71cee38fc6a2919f167242cc7a8902524463cfc5ac82bb0bd23922862cce5219238fc86284f91b4e452a862cb1119ca43247028db915de18e47738e77218a3ab48b2914b23a61dcc1ef8ec91c3246c44638139002e48a47d58ee90bd648046c688b31c462fa472e91dd1b963dfc66c830b149a3d428e9cb111c0a38fc8b2914b219233948628ead1a8a474c57786391dce39dc61d91b51c92463c81288b31e9a491a6d3caef0c723b9c73b8da71c5e03840af8e12a4033aa4812518fa31e48048045165a19243147568c3b22ca39541a28f3723a6395470789a11fc945968e98b11219233948628ead15de18e47738e771c0a46d4724916518760eb466b9025231e455c74d8da3197a28744d08fe2a2cb360c73450c59c7e35145ba8daf2189339658890c915de18e4773885d1cee33945478e0501c245947938ce1235e45648af8e01161234748b790291cd2315c5754e1f804e06d45ac4e018526380470f8ff71c454566297914aa19338bc8648e3f22b2377409184f9004e06d45cd8b591d5a452c61e8e0f1fe63d728acca8f1622381457786392382457c7738f271cee45646188b051eba472c8dc4b05962238145828a8f1a3a45bc8148e6918ae2baa864d0c91cf1472e8e58e0ea2df38148b791032005456671f91af211e45627aeca8f17ae3d726d3cda72049368e1d68da29b4f369c8834b11962230ec71f8e7d214a377409184f9004e2d645cd8ead2296383c8da8aef0c7239246d79234a36b3d348da50a596ce38fc6a28daf21892c467178b11214a39e2588ca8f1c7e39f46188b1116ce38fc6a281231b5e4312588ccaf1bba13e40138b5917363ab48a58e0f17ae3c9c3748bd901c2409a707c8a1190a1dcc72a83451c1e2c447e08c67204132be5b38e3f1a8a36bc8624b5996b239ca62ccc5918ae32bc62391c096fb2df45778e2d1e6238bc8e78e7917aa473c73c80e105a640925eace1302be0b4c81250a58c1e1ba47094ff7a0422b2a8e7ce2f0dd2473a827c9bb209d2df657786391dce44b47938e771d322a3c07086e916fa2f647fb860b204d38fe7178e3f096214c47094e3f9c7e42945ea9199232232545778e2d1e6237746ea8aef0c723b9c73b8c3b1ace38b47988ddd1b1e2fc46ee8b831a4e40925f8cbf117961dcc1ef8ec91caa386478d8e75118e0d4400b8ddf16ea2fac81288b30cfa36dc15d8d81194e40645fb8bf923ba261c7d05019a0322fa47328e23133633f46ca8be69b6f30ec6c78aef1c5a3cc45e587731caa0f7c78d8e751bba377c5ba8beb204a22cc6d78e19002e19f47648351118e18e47738e771ace392469c9157218e3a6c6db8d9d02ce358480f91dd1ffe308480c8be91c46028c6518cfc9bab32b484f8dd51a1a3ab45fa8e55068a3b647514bf5995a427c6ea8bf5213e32b457786391dce39dc6a1918f199e431c7568f4d236a392411085e91ea248b48904c959c5e2f548648e7897eb335c8124dd59ba63d347568b751ba92fae6c78aef0c723b9c73b8ddd1a86))) (q (ReplayFast.packedGroup 5 0x4092600d0f11801387e70f8d869da33c647684d419b0e35045b68b38a3d335048f48d869d5f2db475751859e3246126f1cde31b0d2bbe2778d8699db409c5b68d4119d93316256904e9e333c643044c019d6630046624f199d663c648274eb3a04e12c45474b6da04e2db46c34d41a04e35046c35027a04e3acc8138aef0c723a648278347204d3a6674c904f1b0e2cac577863910ba3b9c73b92051c0a12b46c9915f1c022bd46d791bd1e5e44e26c9d04f1b26361c5959205095a381457786391dce39dc6b3885d186a2fbc8a590011c9247b43b98e271c02475c6a391389d333b9c74c4eb39d66409457786391dce39dc754512596564492759c347209d48168278b2b1b0e2a3c57786391dce39dc149885d240a457c75984ad1c022bd4070913916122dd4814909306222ebc6c3904f091a0c4442e8c3517de1dcc70c8e03002e399460a8c110e5a11c4774830b1a0a3dfc29a8dcb0d723a6c7ca8d9d19592ebe8f68baf1a423922584cd8715ea2a3c58486631a3a217461a8d351672389469483df1b5e39d48858f1716b240a48d190929a6b361c69a8d8f16ce2ce2902d04f1b26361c42e8bef1d6612b4902914b1c0212347568ecf16ea2e4c6fd91c119663a8a813d027233230045958bff198a3fcc8788fc71afe43fa5ffcc0117fe2cac6c3904f15de18e46188f190ee633147f98ee71f8e39dc8878f511e2a392415d8da519bd449657791251ea143c65ff90f11bd218e48ec8fc697af291c8275027a09e2cac6c3902715de18e47738e9917ae3b24463911d0cc630c452389971b1a39dc7028e551abe2dcc5ba8bd9223230dc6c9904f1b0e39cc1ef8f1b1ace2fcc3b98e271b1a2bbc31c8c8522ea37748e48cad1a8a36bc86382210a0239246f5870b230530de57a90292126123461b831122f22cec3758b589abf413c5958d87151e2bbc31c8ee71caa409c74c8bd71d92231c3b9911d1862291c4cb8d8d1ace39dc7028b091abe34748968bd9223234e46c98d4d209e361c6748b4918ca2e646f78b5908d2393c2808daf217d34e657a8b391a8a34e46568e490e163e446d78dcb02ce442c74d8e8916b139568278d931a9a2cac6c390271d322f5c76488c71ace44745f98c310ee6389c52389971b1a39dc5478e05161234748a5848d186e39545a58b7316ea49045ec8ead22320c448ba8ddd1c5245e47bf8cd9168a1bac8638d45224139568278b2b204e3a646c6899717ae3b24463911d1862291c8a58c371c0a123454785b31caa1dcc73b8b091a3a44b45ec9119189e364c8278d4d1b0e0c446b38bf31c4e360c6748f4d169247c46328e691426429c7bd8e9b236e) (q (ReplayFast.packedGroup 2 0x387c71a8d869c3f387c6568af5198a378a57acaf5173a3b42759cde3186a3acc8928d411bba3fcc7e38e1319da374c7688ead0936409a6f1cde31c0a3acc8928d411bba30045778eaf1dd22c7c8134ee99dd240948c28bd715e9378e8928de323d240946008347209d3ace2589026a24b3acc89250259d66) (ReplayFast.packedGroup 0 0x11251a8237746f18c351d66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002100040080060000000000000440000002040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002100040080060000000000000440000002040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b36 : plus l z d 36 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,73,102,106,161,162,175,186,200,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b80,b81,b87,b93,b100,b102,b121]) rfl
