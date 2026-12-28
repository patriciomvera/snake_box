import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 43435608825863)) (leaf 56171187)) (.fork (leaf 53330676293661) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 455724622579) (leaf 85218258296859)) (leaf 792339655980340863884071403552)) (.fork (leaf 1223161534422098876556561989742) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4366867)) (leaf 58383297)) (.fork (leaf 4489725) (leaf 54319569))) (.fork (.fork (leaf 4424185) (leaf 53002939)) (.fork (leaf 940910596906454227163330347068) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 577)) (leaf 4588001)) (.fork (leaf 137997233119323) (leaf 62129856700463))) (.fork (.fork (leaf 114912723574861) (leaf 4506063)) (.fork (leaf 61026049810471) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 58384705)) (leaf 91819355463811)) (.fork (leaf 118208171548823) (leaf 140204578791547))) (.fork (.fork (leaf 31339772813353) (leaf 4358465)) (.fork (leaf 68725718556749) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 673482905652448238364382052364)) (leaf 114912455172233)) (.fork (leaf 4276505) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4563499) (leaf 4407779)) (leaf 41877512257)) (.fork (leaf 4555201) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 99509896421429)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 472235418401))) (.fork (.fork (leaf 138003407790235) (leaf 4506087)) (.fork (leaf 4407759) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 48934106112023)) (leaf 436126442177)) (.fork (leaf 112707257344069) (leaf 4555189))) (.fork (.fork (leaf 128108608430249) (leaf 38655893521)) (.fork (leaf 80823433846787) (leaf 70925010280481)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 1129071441495734758279226654792)) (leaf 455590388467)) (.fork (leaf 931005867408065628105368862776) (leaf 26941189365801))) (.fork (.fork (leaf 54663675) (leaf 1228113899115955196763739390064)) (.fork (leaf 98) (leaf 4243741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 130306155323469)) (leaf 4440573)) (.fork (leaf 1010214688548219814063071363096) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 470893077275) (leaf 103916265447477)) (leaf 97318390243373)) (.fork (leaf 4497955) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 643)) (leaf 53942691)) (.fork (leaf 4588017) (leaf 54628696190))) (.fork (.fork (leaf 4292987) (leaf 62129722466349)) (.fork (leaf 66526426767385) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 55040553)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4522451) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 56367819) (leaf 55827081)) (.fork (leaf 437603017411) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 66528305913909)) (leaf 53331750412365)) (.fork (leaf 4227417) (leaf 69825498701903))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1158778375661147563935220793428)) (.fork (leaf 4391267) (leaf 66524279136309))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 17 8 (by decide))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4342041)) (leaf 136904835801289)) (.fork (leaf 575) (leaf 58384765))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141304224751809)) (.fork (leaf 70926889525345) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 47380054034)) (leaf 4325755)) (.fork (leaf 4358441) (leaf 47782756376))) (.fork (.fork (leaf 44964896879) (leaf 136903761928345)) (.fork (leaf 457066963705) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141304358904033)) (leaf 138004616012003)) (.fork (leaf 113809185431687) (leaf 141304224751857))) (.fork (.fork (leaf 4571523) (leaf 4571563)) (.fork (leaf 792339658304644129070137081888) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 4407695)) (leaf 106114751766697)) (.fork (leaf 655) (leaf 4465183))) (.fork (.fork (leaf 51407077454) (leaf 4227345)) (.fork (leaf 139103322218701) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 625)) (leaf 1143928535060736335292688089166)) (.fork (leaf 851768033450251791294590943256) (leaf 55990941))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 33538661785629)) (leaf 732911280207620468745741565960)) (.fork (leaf 48856629288) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 58039191)) (leaf 136905372803301)) (.fork (leaf 31339638497305) (leaf 476665144109))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 66526963769417)) (.fork (leaf 615) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1109271653573455062323789299776)) (leaf 4407719)) (.fork (leaf 44) (leaf 4342033))) (.fork (.fork (leaf 141304224686273) (leaf 70927023808625)) (.fork (leaf 455456154355) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 633)) (leaf 132506789159081)) (.fork (leaf 121509793800269) (leaf 128108474425541))) (.fork (.fork (leaf 4325683) (leaf 141303956185305)) (.fork (leaf 4587977) (leaf 53286355050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53331750395921)) (leaf 53332555767885)) (.fork (leaf 53795217) (leaf 451160662759))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 841863304062557166928214392852)) (leaf 121510062301261)) (.fork (leaf 4276533) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 120406926254107)) (leaf 250)) (.fork (leaf 4243811) (leaf 99513654517813))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 53746059)) (.fork (leaf 141304358985975) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53025075)) (leaf 469282267927)) (.fork (leaf 35737416622125) (leaf 53328528777233))) (.fork (.fork (leaf 53926305) (leaf 990414902064898750246649135120)) (.fork (leaf 86322065793051) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4260113)) (leaf 123710025162911)) (.fork (leaf 85214097530891) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 18143888236557)) (.fork (leaf 70926889607285) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 141304224686305)) (leaf 1084509830362490931464203714614)) (.fork (leaf 444985893593) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4292893) (leaf 112705378295877)) (leaf 4506085)) (.fork (leaf 4555177) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4440525)) (leaf 56892171)) (.fork (leaf 4522497) (leaf 43354087511))) (.fork (.fork (leaf 4538769) (leaf 681)) (.fork (leaf 1010224360840251973481320841240) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 58384737)) (leaf 87421443301511)) (.fork (leaf 99516339658901) (leaf 4440549))) (.fork (.fork (leaf 62127843418129) (leaf 827006209390692394298373619726)) (.fork (leaf 57449295) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 141303419248833)) (leaf 4440493)) (.fork (leaf 4260169) (leaf 112706183602245))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 42414448713)) (.fork (leaf 137997233119347) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 649)) (leaf 4407743)) (.fork (leaf 99515801968661) (leaf 470624609051))) (.fork (.fork (leaf 42334217805837) (leaf 56351433)) (.fork (leaf 35738356211759) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 737863646672391243276268879882)) (leaf 452368769771)) (.fork (leaf 4588027) (leaf 4211027))) (.fork (.fork (leaf 4440533) (leaf 56711925)) (.fork (leaf 29140078370853) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 812149115899509319876720754696)) (leaf 1188499817268446144018875940960)) (.fork (leaf 136905775308983) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 129207851573347) (leaf 117110136316053)) (.fork (leaf 1044890913106887354177939357734) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 931005867666333557036501762104)) (leaf 139104127393965)) (.fork (leaf 99517816021045) (leaf 43433863553039))) (.fork (.fork (leaf 623) (leaf 114912858316945)) (.fork (leaf 57088803) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 454113813233)) (leaf 87420906365063)) (.fork (leaf 105014032031895) (leaf 4227433))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 106115288703129)) (leaf 4571535)) (.fork (leaf 30238247673863) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 113810124972175)) (leaf 70927023743073)) (.fork (leaf 53823291506) (leaf 62127843418185))) (.fork (.fork (leaf 122) (leaf 4227441)) (.fork (leaf 24740152582149) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4522395)) (leaf 4276521)) (.fork (leaf 1049843277800734667185862017064) (leaf 139104127590573))) (.fork (.fork (leaf 122606218076303) (leaf 476799378221)) (.fork (leaf 131407143526567) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 34637770743847)) (leaf 4227333)) (.fork (leaf 110511187435657) (leaf 124808731320451))) (.fork (.fork (leaf 57465681) (leaf 4374825)) (.fork (leaf 1168690358493065901385463300184) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 985462537371051437238592258062)) (leaf 4530727)) (.fork (leaf 457201197817) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4260137) (leaf 95115071037483)) (leaf 435857973953)) (.fork (leaf 4506001) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4506057)) (leaf 4456953)) (.fork (leaf 464449839883) (leaf 51132995575837))) (.fork (.fork (leaf 112706183635021) (leaf 43085619283)) (.fork (leaf 99517413531813) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4440501)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374789) (leaf 84122371432583))) (.fork (.fork (leaf 43756789853) (leaf 1109271653573446052925511303232)) (.fork (leaf 69826572574767) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 87421711769627)) (leaf 1084509830362490931463398277174)) (.fork (leaf 140204578824383) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 136905775554777) (leaf 757673105447744466510940487698)) (.fork (leaf 140204578857083) (leaf 87421577420827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 105014032031887)) (leaf 4587989)) (.fork (leaf 673482905652448238364382035976) (leaf 57826173))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (leaf 4268551)) (.fork (leaf 58384761) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 140202699514015)) (leaf 99513654485013)) (.fork (leaf 132503030833297) (leaf 55810695))) (.fork (.fork (leaf 49796268086) (leaf 1010224360840251973481186525208)) (.fork (leaf 35737416605737) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 1247920940039705221737177874552)) (leaf 121510330736837)) (.fork (leaf 117111747322053) (leaf 58384657))) (.fork (.fork (leaf 54352341) (leaf 43488321625)) (.fork (leaf 68727329169461) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1228113899115955198962762645616)) (leaf 473980461859)) (.fork (leaf 76425118900227) (leaf 432904823479))) (.fork (.fork (leaf 56548065) (leaf 128108608643239)) (.fork (leaf 54876693) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 136904835915945)) (leaf 120407194820635)) (.fork (leaf 4440475) (leaf 4391245))) (.fork (.fork (leaf 51809779796) (leaf 4260225)) (.fork (leaf 101716973658265) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 125909316690019)) (leaf 4555235)) (.fork (leaf 137997098901619) (leaf 54893079))) (.fork (.fork (leaf 44535523156041) (leaf 4473289)) (.fork (leaf 4505993) (leaf 35738356146207))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 86322064891931)) (leaf 461765157637)) (.fork (leaf 1143928535577249675705230868558) (leaf 4587991))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 742796666782183246296282071052)) (.fork (leaf 54532587) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 732911281978543932467369508872)) (leaf 4227357)) (.fork (leaf 53959077) (leaf 53689057392))) (.fork (.fork (leaf 453979579121) (leaf 1188499817268455153417690808416)) (.fork (leaf 52822711) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53221707)) (leaf 58006419)) (.fork (leaf 62125695672361) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 53598585) (leaf 30239724199943)) (leaf 58384669)) (.fork (leaf 55073325) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 693292363247137775041065943048)) (leaf 101717107974313)) (.fork (leaf 439213826761) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 95111044505613) (leaf 26941189365777)) (.fork (leaf 35736342732817) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 133606435217507)) (leaf 130304007577645)) (.fork (leaf 4276565) (leaf 4456929))) (.fork (.fork (leaf 16079800114231795843) (leaf 15976151900248694787)) (.fork (leaf 35737953558581) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 437468783299)) (leaf 136901614280857)) (.fork (leaf 1228113899115946189564484649072) (leaf 452637237995))) (.fork (.fork (leaf 107211712913411) (leaf 58384695)) (.fork (leaf 464718308107) (leaf 43431850270727))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 53332287348821)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905641205941) (leaf 4522489))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4473257)) (leaf 122606218076311)) (.fork (leaf 91818818592899) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 29139004465157)) (leaf 139105067163771)) (.fork (leaf 129207986053219) (leaf 140203907735759))) (.fork (.fork (leaf 136905372803241) (leaf 68725987057741)) (.fork (leaf 54494462076) (leaf 16408554645524209763))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4260209)) (leaf 141304224555201)) (.fork (leaf 56187573) (leaf 87421577519247))) (.fork (.fork (leaf 139104664330421) (leaf 1247920940039705221737177612408)) (.fork (leaf 1104319288879598739917588643902) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 1105924)) (leaf 4456945)) (.fork (leaf 132506789388457) (leaf 475188568873))) (.fork (.fork (leaf 4243837) (leaf 4571545)) (.fork (leaf 98416693764227) (leaf 447939044063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 16084304263614980227)) (leaf 35737953542169)) (.fork (leaf 44535388905489) (leaf 4587993))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4489665)) (leaf 55433817)) (.fork (leaf 140204713140347) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 57629541)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 4538829))) (.fork (.fork (leaf 40132468775) (leaf 4522493)) (.fork (leaf 5014110) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 138005018534011)) (leaf 629)) (.fork (leaf 53008689) (leaf 55417431))) (.fork (.fork (leaf 476933612333) (leaf 472369652513)) (.fork (leaf 1267728283084202655529647472768) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 119311441666201)) (leaf 118211393167559)) (.fork (leaf 1188499817268455153417153937504) (leaf 4342021))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53401953)) (.fork (leaf 1247920940039705215139034103928) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 30239724216359)) (leaf 46843117578)) (.fork (leaf 990414902064898750246514917392) (leaf 136904298930389))) (.fork (.fork (leaf 110511187370119) (leaf 106115691372703)) (.fork (leaf 473846227747) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 137997098901595)) (leaf 599)) (.fork (leaf 52212482138) (leaf 226))) (.fork (.fork (leaf 118208171532423) (leaf 4276579)) (.fork (leaf 138005018599603) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1010224360840251973481320742936)) (leaf 114912858317001)) (.fork (leaf 4235779) (leaf 5014111))) (.fork (.fork (leaf 450892194535) (leaf 5021748)) (.fork (leaf 138004481663099) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 53332287348761)) (leaf 14844816416771)) (.fork (leaf 101716972740661) (leaf 42951385169))) (.fork (.fork (leaf 92918464454791) (leaf 478410187567)) (.fork (leaf 66526426865737) (leaf 4342039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555237)) (leaf 4260193)) (.fork (leaf 4358513) (leaf 4407751))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 136904835899561)) (leaf 4522465)) (.fork (leaf 56908557) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 46173003905)) (leaf 66526426882133)) (.fork (leaf 127007083520135) (leaf 4456911))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 18143888220177)) (.fork (leaf 55401045) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4563499)) (leaf 448073278175)) (.fork (leaf 1247920940039705221736103870584) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 67627952005219) (leaf 62128917192781)) (.fork (leaf 52883652708) (leaf 2698708711537573147103288501221146424141955106)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 141304224768237)) (leaf 911196409186092209084383756336)) (.fork (leaf 631) (leaf 4473299))) (.fork (.fork (leaf 53565813) (leaf 133606032564323)) (.fork (leaf 99509627953173) (leaf 61027123585067))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 140200686117047)) (leaf 439079592649)) (.fork (leaf 132506789404841) (leaf 4456897))) (.fork (.fork (.fork (leaf 54696447) (leaf 4456849)) (leaf 110510650499207)) (.fork (leaf 4473315) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4465183)) (leaf 4391251)) (.fork (leaf 120406926319643) (leaf 4440499))) (.fork (.fork (leaf 109411004637315) (leaf 55777923)) (.fork (leaf 53331750395977) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 125908377215173)) (leaf 67627683438675)) (.fork (leaf 57105189) (leaf 41743278143))) (.fork (.fork (leaf 106115288719541) (leaf 4538755)) (.fork (leaf 1129071441495703231432567619656) (leaf 43891023967)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 132507057823917)) (leaf 25839664226311)) (.fork (leaf 58399683) (leaf 70926084087873))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141303956119745)) (.fork (leaf 4489643) (leaf 16516702610843853027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 67627817787491)) (leaf 61026049810447)) (.fork (leaf 461496689413) (leaf 442032743119))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 585)) (leaf 4407803)) (.fork (leaf 4424105) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 66524279119897)) (leaf 134705544077493)) (.fork (leaf 57613155) (leaf 132506789404873))) (.fork (.fork (leaf 4571585) (leaf 1208304440598833875863278518376)) (.fork (leaf 141304358772929) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 137996964618331)) (leaf 4358525)) (.fork (leaf 70926889607261) (leaf 136905775554793))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4555191)) (.fork (leaf 121509793341517) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4292941)) (leaf 140204444672231)) (.fork (leaf 141303956250817) (leaf 4407687))) (.fork (.fork (leaf 130307497500845) (leaf 70927023825007)) (.fork (leaf 129208120270947) (leaf 140202833862863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 15971647750865510403)) (leaf 4292939)) (.fork (leaf 4530727) (leaf 70925010083873))) (.fork (.fork (leaf 4325757) (leaf 35737416605713)) (.fork (leaf 136905372803273) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4374849)) (leaf 4596271)) (.fork (leaf 123709085556881) (leaf 133606166782051))) (.fork (.fork (leaf 131406606491791) (leaf 4440451)) (.fork (leaf 645) (leaf 45099130993))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 62125695688749)) (leaf 4473241)) (.fork (leaf 443643552467) (leaf 26941055115281))) (.fork (.fork (leaf 4538779) (leaf 4325717)) (.fork (leaf 4424161) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 54499815)) (leaf 136903762026697)) (.fork (leaf 112711552868493) (leaf 118210990497927))) (.fork (.fork (leaf 47834058006599) (leaf 133)) (.fork (leaf 965653078595662189055595044870) (leaf 141303956299993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 92919001325703)) (leaf 136905775440087)) (.fork (leaf 141304224751841) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 53975463)) (leaf 4301323)) (.fork (leaf 46734143692805) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4555261)) (leaf 55958169)) (.fork (leaf 128106594902153) (leaf 122609976631495))) (.fork (.fork (leaf 139105067229307) (leaf 141304358969537)) (.fork (leaf 434515632827) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 46734412161093)) (leaf 58384685)) (.fork (leaf 4555179) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 62125695672337) (leaf 4325657)) (.fork (leaf 635) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 110512261243017)) (leaf 56138415)) (.fork (leaf 68727597867061) (leaf 116008879808643))) (.fork (.fork (leaf 123709622493337) (leaf 4506023)) (.fork (leaf 1015176725534081272640691126410) (leaf 55630449))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 58219437)) (leaf 136904298930377)) (.fork (leaf 4587981) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 58384681) (leaf 4555257)) (leaf 4391281)) (.fork (leaf 138003407855771) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 464584073995)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4325697) (leaf 4505987))) (.fork (.fork (leaf 70926889525313) (leaf 138005152948451)) (.fork (leaf 62129453998121) (leaf 70926621089889))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 35736342732825)) (leaf 851768033450251791294591041608)) (.fork (leaf 68727060930605) (leaf 4334095))) (.fork (.fork (leaf 25841275035655) (leaf 55024167)) (.fork (leaf 56531679) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 140200551833759)) (leaf 53582199)) (.fork (leaf 16079734143533146123) (leaf 136905775440055))) (.fork (.fork (leaf 4292909) (leaf 138004481728683)) (.fork (leaf 124808194449539) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 62126769446957)) (leaf 639)) (.fork (leaf 4489679) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 56924943)) (leaf 4522389)) (.fork (leaf 841863304062539150880236142612) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 138005287166179)) (leaf 1109271653573455062324326301760)) (.fork (leaf 136904298930329) (leaf 29140078338053))) (.fork (.fork (leaf 134702591025205) (leaf 475322802985)) (.fork (leaf 139100905971885) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 72018481422339)) (leaf 454248047345)) (.fork (leaf 1079557465668652625655670014100) (leaf 4440469))) (.fork (.fork (leaf 100616656707719) (leaf 136905641074869)) (.fork (leaf 4342105) (leaf 132506789388489)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 99517815234611)) (leaf 4473301)) (.fork (leaf 4538777) (leaf 467671458581))) (.fork (.fork (leaf 7194383321030331514884) (leaf 110512261177481)) (.fork (leaf 48934106603603) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 85221748859011)) (leaf 133605897429091)) (.fork (leaf 127008828317795) (leaf 4276531))) (.fork (.fork (leaf 42145980485) (leaf 673482905652448238364382052360)) (.fork (leaf 4391247) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132506252353737)) (leaf 103915996749877)) (.fork (leaf 1158785629363652716749034520660) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 53017886822) (leaf 46732801155093)) (.fork (leaf 4506061) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1208304440598833875863278780520)) (leaf 445254361817)) (.fork (leaf 58022805) (leaf 56335047))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 452771472107)) (.fork (leaf 72019286728707) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 7129)) (leaf 87421577486363)) (.fork (leaf 583) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 931005867666333557036501631032)) (.fork (leaf 4309253) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 42334217674757)) (leaf 443509318355)) (.fork (leaf 469013799703) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 42817151055) (leaf 657)) (leaf 54680061)) (.fork (leaf 4424129) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 443777786579)) (leaf 85214231765019)) (.fork (leaf 641) (leaf 125906229502117))) (.fork (.fork (leaf 4571561) (leaf 467805692693)) (.fork (leaf 4522421) (leaf 4407723))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 56875785)) (leaf 114912724066449)) (.fork (leaf 58384725) (leaf 463107498759))) (.fork (.fork (leaf 57285435) (leaf 141304358985919)) (.fork (leaf 100615985488007) (leaf 985452865374135659451705769998)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1158785629363652716749034913876)) (leaf 70926889394241)) (.fork (leaf 437334549187) (leaf 50467438656))) (.fork (.fork (leaf 67626206978075) (leaf 132505178579089)) (.fork (leaf 4497955) (leaf 127007486189767))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 445120127705)) (leaf 106114751766673)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 140204577906811)) (leaf 35736342700049)) (.fork (leaf 101716973494325) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140203907735783)) (leaf 1049843277800734667185996464168)) (.fork (leaf 29138736029701) (leaf 38521659407))) (.fork (.fork (leaf 57056031) (leaf 66524279119913)) (.fork (leaf 58186665) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 5021876)) (leaf 122608365592731)) (.fork (leaf 141304358969569) (leaf 53188935))) (.fork (.fork (leaf 94018647187587) (leaf 48185458718)) (.fork (leaf 132507057627309) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 56515293)) (leaf 31339772813337)) (.fork (leaf 70927023611969) (leaf 460154348287))) (.fork (.fork (leaf 58384665) (leaf 80823165411331)) (.fork (leaf 4440531) (leaf 14844950634499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 469148033815)) (leaf 69827243532351)) (.fork (leaf 70927023349823) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 109410601984131)) (leaf 4325655)) (.fork (leaf 130) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53762445)) (leaf 4596271)) (.fork (leaf 53332555767837) (leaf 4473271))) (.fork (.fork (leaf 4506083) (leaf 4342113)) (.fork (leaf 68726792233005) (leaf 134702859460661))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1049843277800703140339202981928)) (leaf 51944013910)) (.fork (leaf 50601672770) (leaf 4227453))) (.fork (.fork (leaf 4587983) (leaf 85221614641283)) (.fork (leaf 1228113899115955198964373258352) (leaf 891386950410734484999266664520)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4489631)) (leaf 74225826193411)) (.fork (leaf 18143888236565) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 4374801) (leaf 100615582834823)) (.fork (leaf 132505178546321) (leaf 4489713))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4571575)) (leaf 45631544647683)) (.fork (leaf 464852542219) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 55450203) (leaf 4506089)) (.fork (leaf 665) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 54843921)) (leaf 4571537)) (.fork (leaf 58384693) (leaf 132506252353681))) (.fork (.fork (leaf 4588021) (leaf 4391243)) (.fork (leaf 53778831) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 16516641038191779955)) (leaf 673482905652376172523805573128)) (.fork (leaf 44535523123217) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 48453926946) (leaf 125907840344261)) (.fork (leaf 141303956300021) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 123709085573321)) (leaf 1129071441495734758279361364040)) (.fork (leaf 473577759523) (leaf 455858856691))) (.fork (.fork (leaf 42334217707533) (leaf 54483429)) (.fork (leaf 911196408632676376074215096368) (leaf 103915728511021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53328528744465)) (leaf 4555181)) (.fork (leaf 4473321) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4506097) (leaf 473711993635)) (leaf 72018749874179)) (.fork (leaf 935920755438411884356153589818) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 66528037642313)) (leaf 653)) (.fork (leaf 123709890896077) (leaf 66527500509225))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4456919)) (.fork (leaf 4309361) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 990414902064898750246649167888)) (leaf 4522491)) (.fork (leaf 140204578660475) (leaf 4505999))) (.fork (.fork (leaf 4456857) (leaf 136904835915977)) (.fork (leaf 970605443289509498214958530568) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 112713163448397)) (leaf 671)) (.fork (leaf 4407711) (leaf 134702322327605))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304224768245)) (.fork (leaf 46732801122309) (leaf 1084509830141125496230477217846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 140204578889967)) (leaf 4325661)) (.fork (leaf 57662313) (leaf 4456873))) (.fork (.fork (leaf 4489723) (leaf 57269049)) (.fork (leaf 4432411) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4309347)) (leaf 95115071070253)) (.fork (leaf 448207512287) (leaf 4407707))) (.fork (.fork (leaf 136901614280873) (leaf 4555265)) (.fork (leaf 136905372803303) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 112707257475149)) (leaf 66527500640329)) (.fork (leaf 45636067449) (leaf 57252663))) (.fork (.fork (leaf 99513654485029) (leaf 172)) (.fork (leaf 80814775779332) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1188490447982663666200514658400)) (leaf 470758843163)) (.fork (leaf 136901614297269) (leaf 4571565))) (.fork (.fork (leaf 4276503) (leaf 56498907)) (.fork (leaf 134702322458677) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 461630923525)) (leaf 140202833862815)) (.fork (leaf 58203051) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4227393) (leaf 49259331630)) (leaf 24740957888517)) (.fork (leaf 4243835) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53332555702301)) (leaf 990414901474535384244131266576)) (.fork (leaf 4374813) (leaf 139104933028021))) (.fork (.fork (leaf 4325685) (leaf 4235779)) (.fork (leaf 54303183) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 97318389293101)) (leaf 110512261111943)) (.fork (leaf 112713566101581) (leaf 24740957921293))) (.fork (.fork (leaf 70927023808577) (leaf 68725718491165)) (.fork (leaf 123709622493385) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 51129505521691)) (leaf 135805190037671)) (.fork (leaf 132505178595533) (leaf 141304358969585))) (.fork (.fork (leaf 4489697) (leaf 130305886822477)) (.fork (leaf 58384717) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 139104664461493)) (leaf 4260161)) (.fork (leaf 4292907) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 435992208065) (leaf 54335955)) (.fork (leaf 1059748007188411278803332268172) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 836910939368709853920291733522)) (leaf 123709890928845)) (.fork (leaf 128108608643271) (leaf 4506027))) (.fork (.fork (leaf 55614063) (leaf 47245819920)) (.fork (leaf 57645927) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 106115557138605)) (leaf 127005875314855)) (.fork (leaf 53332690018391) (leaf 113810124955783))) (.fork (.fork (leaf 4374827) (leaf 139103053717709)) (.fork (leaf 4227373) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 70926889590881)) (leaf 46440415236)) (.fork (leaf 83022322917507) (leaf 66524816023605))) (.fork (.fork (leaf 53205321) (leaf 140204578693311)) (.fork (leaf 70926620958785) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c561448aae96271bfc5574b11883a2aba587c109155d2c363e88aae9617139c5574b0983822aba583c34d155d2c16556861b155d2c0e55682fd155d2c063b78aae95ff2abc24a8aac95fb2abc0b78aac95f72abc3548aac95f32ab41e18aae95ef2abc0558aac95eb2abc4508aac95e72abc46d8aac95e32abc34d824892cb25945574aef955e08e45564aed879e2aba575c0b1155d2ba64568aae95cf16ec5574ae5854e2aba571c711155d2b862f981a895bf168c24584cb0cf6084c3d881350eba1f741d8807295772aec0864add8dee095a56dc01315b30c442394a9f953e2a6c47d803309aa09ec142821f02ba17f45524abd948e1f242dc8499148628f455e8a9b11f62a7c5248a43043e057456885fd057a2a941e68285060613541fc822f02222b6255ec27b006608bc0888343157a06ea56cc46903752b4e3d18a4315a52b5e1138699145228b43d44ad58f462b4e40b81ba95a32a6c47d89ab134e087c0ae85fd15452b3e44b84eb11992b36420856104792b2e4348acb125e24c43f4843d00f60fd2565ca990f3a035c36a807b0fd224d421e4aab953623ec10f815d0bfa2aa2561cac312aa25442d48491112e13ac3b28aaa959316a4561c1c3158f1ccc0ff8869158a2b1c498893515852b1e563825d0cce1ccc16381ff116201ec4e1843c958f035c1fa879d153224bc3f489bd137e10f44588581058e199a562c933126e2b0e4768a990fd22b0636a879c957f09ec19e83be957b11a436d4abb876e0bd4076868111e6141c05b8851019e1e42559c7a30a5e205c36d8ab2957325442b34ab7871610f255ac14707f2161c2348ab3868628dc0dd4aab8ace2aac4fa88cd087a07fc03d4ab184020172556c86715592abe2be8aad8cfa0e72555c9510ace27cc4a988b0955329dc53e8aa7875a268c3484aa5934a26a4551c3ad14ea1a42550caa1148a1f22550c285134a1f2453c83ac953f222454ec82b153723ec1714a998be613fa54bc5ff09512a5617284a8952720bc2544a918a8e12a2547c3a909512a3601b84a89517230c2544a898b9e12a2543c1e909512a16254837d03092a0e254885d03092a06254824f030929fe25486c1030929f625483e5030929ee2548789030929e625484ad030929de254818b030929d6254831d030929ce25483bd0d7929c625480a50d7929be254889b0d7929b625485ab0d7929ae27c856e94d3074c2b74a678c8a15ba532c3670add298e029856e94c3238c2b74a5f8d7a17ac2544a5d8d7a1cec2544a5b8d7a11c42544a5989be1af252bc3450d7929562ea86bc94a70afc35e4a518e561af2527c6c90d79293606586bc9497189435e4a498d7a1de41f04a478d7a05e41f04a458d7a21341f04a438d7a08ec1f04a418d7a1acc1f04a3f8d7a0f4c1f04a3d8d7a22d41f04a3b8d7a170c1f04a398d7a0ab41f04a378d7a1c5c1f04a35895206840604a3389520cac0604a31895200640604a2f895224540604a2d8d7a1b1418b4a2b8d7a0fac18b4a298d7a032418b4a278d7a1e3c18b4a2590fe15ba511c2950add2886383856e943f109c2b74a1d822615ba50dc7d90add2866278856e942f0cfc2b74a158ade00d41244a138ade1c8c1244a118ade11341244a0f8ade04b41244a0d8ade1fdc1244a0b8ade14441244a0988ce0302503c1450181281640a80c0940714b40604a01840a03024ffc66d018127f61e580c093f70304454878493f30304151878493ef030421a878493eb03043f2878493e7030427d878493e303041b4878493df030402a878493db0304472878493d70304365831693d303041f6831693cf0304066831693cb03043ca831693c70bcc2b749e1862e059c06049df862e20ec06049dd862e155c06049db81aa0c5a4ecc79b062d275e260831693ab068c18b49d3865a0c5a4e8c01b062d273e48b8316939b187c18b49cb85fe0c5a4e4c771062d271e18b87df0001271618b81cd0001270e18b83610001270618b804d000126fe18b85e7000126f618b82d5000126ee20b81849373174c0c249b784a606124dac3e9030926ce0c28927095126c60c2862b095126be1878184935b061442984a89357061412084a8935306141ec84a8934f061445e84a8934b061415a84a89347061438f84a89343061439a83e0933f061423183e0933b06140a183e09337061440983e093330e5c12449978b2209224cac26b0491264e1f0843b0d7926460ec83e0931f061408a8784931b06140e38784931724241244989829609224c3c81b0491261629982489307083412449818ce609224bfc395049125f6439824892f71634124497984d209224bbc6e1049125d6124806d0add25ce124885f0add25c62ba824892df0924257856e92db09240c6856e92d70924004856e92d30924492856e92cf092405c856e92cb0ee41244963809e1e124b0c8df0f09257e2f4878492bb0b5c3c2495b8f0a021c06049598f0a21d406049578f0a240406049558f0a0ba406049538f0a1d5406049518f0a121c060494f8f0a10dc000494d8f0a1f9c000494b8f0a13f40004949827209224a3c8070491251628f8248928707dc12449418cbe092249fc385049124f600087bd062d24ee00084d7062d24e60008721062d24de00087f5062d24d6000850f062d24ce000837b062d24c60008069062d24be000885b062d) (ReplayFast.packedGroup 6 0x31ea626ca850f922a0c2778c4d077d30fe1ea8c3f0611329e197809e989b2a046264ba396561f742ca4c4d989a268c4d28691050a2e8c60ec33d043e09ea626cc4d183932963ee8c2899472c8c4944aa7881a0e9c2a28751154d3286384887c993f18e41034c9d8cf60392559cab30931326e13e800b135d32663d18498992f28945bd877698f3289c514863e980f2aa41df835909de227460387c918f20a1264acb8b0635324e5c589289923243c0534c8f932226bc2de850b0321323624b81929917116c3634c8995a6126261bcc3704ad321e29c86e703e1311e62387c8990b236423c4c8388f232065ec856498ff1e4436684a09537026c1d68a9b0b3531f63308b4698f70a0c0284c79921e29fc55ac40d0d221d441d34aa98902087c13d8615067a103414283a70a8a1d445544c5f9716317a607c4b9181d30360be8c0c98171fb46054c399872007254fca9f0ab92b2610c8ac895432a8455a4c3b987608da555caab0b0d31de550846898eb16d418881de98c331843dd4c73913a243c1424c7184ae31be270865c97c32d7c5358b690f822f841408c6d8622136a635c73d18d310940014c6787420cbc1b94c3786d630da632c75d0761318e23a86e698c31a443a8868898bf266c4cf800498bb02b462dc121063127ae5c489ea98b30c442da4c4d935229ec5408a85075a1a4462687c898af1a2444e87bb0ed52a9624083a70a8a1d445524aa3881a0e9c2a287511545312e119859c97072e0c3214bff90c62ffa5d3cba7050a29dc60384ef18960eb262ac6a10de9314e1398612983b2a0c60e828497ff2cc4556875b17fd3146378864c985b18246164c4f84662292626cba309de312e2a283bf081a1852624c6390cdd311e1df84ee97c72f8c4284c4596be1f02562cb2f1589310e13981231883018429f4c3f824601844134c3d9156239a61dc91b1873098c555c14715432a841178a9f80662a7c555827a985302743ae8c290f6130de29c8101080230d630486949843308429f4c338c1230c61b58c2f8a72100256acad50eea00f2616c22500e52a7619e8a9d013530ae4218704985314e440f8401026a1824612822504aa01ca613c4970bd930964638aaf0ba1308e35a8718984301843c881230d9a12841ea4c1f87aa048c0304c1d94f62a141d68abf8f922a6c55f84ee93d727ac5168a3314e2063a60dc0dd108d30664288c178d0202dc28388f2982b1b6c24c4aa1838a044455083be98270cbc1834bff80ea23845ff865898232e6c1fb4c0f8ad6303645b81e1181717dc1cf8ac8981323b43f44c07948a1f22602c13500e6207c1d88c038f621d72600c497030d2ffe37882a097fb2eec3114bfb86221f5a5fcc425021d2f5e4f18bd697ef2cbc0c14bf5824203e25f9c791032a1b343be4beb97d624bc3f483f51586101c34088f30a0e02dc42880cf0f212fc64d8838097df2cc451e83070c460a74451870b09b22c944ee89e1142d2fb625389cd04892fae54c879d01ae2b0c203868111e6141c05b8851019e1e425f4cbaf11612f9e340879111e6033c2838851016d2f964de843c97c7033c3c84bb7976e24b25f0cb8b04aa1f74595813097bf0c645e9817a97bb2f343eb4bdb90861a725ecc32102421faa562cb570f012ade49c8ab715892f5e2e3817a97ab27044e28aca97a7210c0cc4bc393c60acc5e88bc304792f464f18a6b07e20acc3814bcf95d225ac4a4898b12b2143403380e7039e1b645704bcd862224b25e5c6f111312f2608784250a052f1e19783a0978b210c1904bc391321bc44914bc1892e12da5dfc5c70e052ef61508bbb8de206e25dcc5b5176f0c440094bb5864a10940064bb3925a0c4448e4acf92a2254c2b388b10c262b3a5d8c89709d52ebe46681fe959305dc3db816915912a863e48a4514f229fc5508ba30d22268c4d48bac95431854206821f0a8a09ec19e8aa0975b0eb41428a9b175709ec19e4ba997461a425d3c21f04f60cf41df835909de22743e4890f14f22e96206854507592e8e47d85fc95372a6c0ae4a9d953a025a5d0c76515912b1e3ea8ac6973f02544414b9d8b3209ba5cdc0e90f652e6626781b0972f0cdc0164b95920e183a5c9c2f10ec52e462478164971f20e42aa4b8d844e1a625c5c3b301412e2644885a4970f0a1c37e4b858836041a5c1c34b00852e0646485d896ff0b0c3974b7d88ba04ea5bdc8090a412de60fc866296ef0e2403c4b7581a61e625b9c4bd03392dc6489861896df0bec3b64b6d908215825b5c2310d4d2ab62498aac96d305b45564b67907e2ab25b2c55b15592d8e1168aac96c31a7c5564b5f955a0e6c2b74b5d955a024c2b74a25944a2ab25adc4cd15592d660d78aac96af0cd45564b5580522ab25a9c90515592d463058aac969f0bbc5564b4d8ebe2ab25a5c48d15592d260b18aac968f096c5564aaf955a1b3c5574b45955a0fbc5574b43955a03445574b41955a1e5c5574b3f955a12ec5574b3d955a066c5574b3b955a0c9c5574b39955a00545574b37955a24445574b35955a185c5574b33955a0be45574b31955a1a1c2b74b2f955a0e942b74b2d8be601da595c57915592ca612c8aac964f17cc1a74b258be610b418b4b2386aa2aba590c8d1155d2c7e1658aae963b2abc01782489317262c5574b1b955e18441244b1991262aba58bc5a7155d)) (q (ReplayFast.packedGroup 6 0x328e5c58ca29b8b2e2c0024dc3971e0f126e0cb9b11a936fe5cd86369b7b2e6c2f04dbb97360d5a6dccb9500bd36de5ca82dc970b2e1413a4db5970a10226d9cb850dd136c65b8888c9b5f2db424f4dad96da213a6d5cb6d0ad136a65b6877a9b4f2e5c2c94da5971e11aa6d1cb8f04112dde5bb81049b43256c39b4d9f96da1cfa5c6cb8d004136765bb87ce9b372ddc2724d99971611426cbcb9d0d7536565c587269b272e2c15d4d91972a17d26c7cb950e8936365b883989b172dc40474d89972a11e26c3cb9511dd36165c083629b072e044704d81970207426bfcb8100a135f65b885949af72e0427b493b92760fca6bccb9d11f135de5bb81fa9aeb2e5c3ab4d73973a15b26b8cb9d017935be5b880fa9adb2e2c0c44d6b973a0b826b4cb9d0bf5359e5c0808a9acb2e0443c4d63960a1da26b0cb9b01b1357e5cd84c29abb2e7c1ae4d5b973e012a6accb9f0fb5355e5ca860c9aab2e540154d5396da08526a8cb9b0dad353e5b688209a9b2db423b4d4b96da14ea6a4cb6d02a5351e5c285589a8b2cc403a4d43970218fa6a0cb6d02f534be58d8d2e9a7f277c5b587469a1b28946864ba196f62e82670ca1f19c133fe4c58cfe99e72dd46794c9796a6325a63ccb8118f132fe5bd8cbe958b2dd45624c2597163092669cb9d19a52fc65b88b3a965b27945964ae195e22b8258ecb1d17e1337e5ce8cde99ab286c66a4d179a2e0dba69ecd3d1a7e1af43f184a89a7f34fc0c28877095134fe1f080e30d7934f669e8d3f07c21eb435e4d3f830a02242544d3d8d7a046c2544d3b944a2d4c6864d3997360b325a2cbdb168a32ea69bc965162a23d25edcb5f148e27145158a2714d62f4415989e307e208ac5ed84b312ce15c42554c4b826a207c3d84cbb936228ac5138bd11976312c1dd4d35884a1502699cb710ad2004c1928311084a11cc281887d14061d12698cb8b10960ff44944d2f96f6017410b85009a5b2e5c3724d0b9656342a5faca2d144e2d4c64b8b2b06422fd42284d2b96ee1bea621ca230b8e278c5664acf96ee1062637ca23123a28941698d0c9833306432e8791037e138428e8c6f0d9a07fc2508acf07aa310c0bb4d2986221a5a668c7b512f23342693c4570f62191c33d4d25964a0cbc3854cef8c4e248c19786f10f0e136450b89e112ce12aa604cb8501dd24d64f084aa97cb160412e83f517ca24d44988c0897cb2f946774c338d6a1c641ba8c32954307540578aa10605303e60787909a470c0c1e64c198f22306455c4d218bde347e0488c3b8996337624585a315332a641c18cdc95a704dc68ecd1d15a633b461d4d1d989a2b4a54cc0410cba0d2454c4beb97d6197427089c704ad2b0e0bb89bf15852fae0bb89bf17d52a666718256954b1854552840c98df2f5412b493d927a31bc54c493d938a095a5d7c177137a2b0e677840715852a660bb89bd17d52b065608a989a37346c5d7893d1262346268dc9391a2e22c268cc8ed1595345e68b8d190182207418b4d199a321e143ac80c09a33000441983169a2f345c68c80010a9a0c5a68cc78505d6030268bc0c1029a0c5a68ac97716ea259441e8b090a11344e5ce8242956f2f540ff89c7138a1774466880d156e22c2688c9c119de2b0c20381769a1f2e5c43d4d0d96f615925dfca2b144e2efa685cb8b145a289c08b8b650e4d335e5ba8b2f16da335c3bd4d098af60c32676c9ad1356269c6764d07973e19da682cb7104212e8658d80eb12f2077255cc17713ee101c5d08ab89a070d941fb4c0d819e3032680cc2b033133fe4ac81ce967719e459d887c931b263c4c68997093a119267ec8cd0a4933ee285844499f31cb41cc4cf78e1e239a67ac67b0f6133ce4b281e2953b2a741424c03813a19ec6014cf1950224ec12b817717d61974270809d0eba1ec433d88e71156255c15e4cd596ea33525dfca65177d2f6e50b870317b6103a569c52f07f20c0c05781d502a209b401385510f961bdc34a82570c122b4c20084990a7216e41b54cef81ae0fd43ce87e9125e2a62676cba715532afc5d44aa5954a2aa2675c4e103e933a64798680983f307c29f49cf970223844e784f698af0eb4348875118ad26564ca833101b1339e5128b7b0eed2eae5158a2714d615fc3814ad1935a2b445d5828499cb06fc28e4ce393822fac0bb4ce1944a2dec4244acf93f227dc5674cdf80c62bec3a54c19819e306266ecc0f0f21336e212832499b325042c1873e99af2edc3c04cd58e622b12558c98b16f625e458983ff1561334e1ee8b3d10a933465bd8b1b0f3e2c442804ccf965e1e04666cbb71599304e60983a0997b32f45dc8acc97a70c845e98acc99972dc407d4c51971628b45138c2511de31440dc4cc996e60de2663cb6d12f6138c0a94cc5900a1b1a661c21f0b3533060b0874f10ad32fe5128565023a1dda65eca271452074265dcb5f07e229ac3e04cb9853a24845254cb7944a0e4c3a08174986705544434add86221dfa61dc2bd187607540a8826d004e15443e58add0d2a2af46194abf94ea29f453f83ad157e0a125c1c93117052fee5fd877e996b09545d188e11903313c39e4c8596f6289446c8c81190932ce1ea844299632fe40064caf880e2e842b34cad95b22472655c0250aee2382641cb7b144a11b41f88c82980f301c4d18ba69953142c1264c7b82c2) (q (ReplayFast.packedGroup 6 0x3c0e4cb8df89e03373c0078c4a9dff25446574efd9dee2b1a77dc933126e3be64768e909def25446294d2199ee348467a8ef59b9e3062779c55f16393bc64a38aed1bd12a9e2408aa69ddf3a0460d4eed974a26a45d44eeb98ee39fa774cdc519460f6c5c44ee797c6305a769ced3135a26ac4d38dd318e629dc53e8c609dcb2ca46be4ee3956e38624e1c9c317593b864f289e71a093b7e4d589a71dbb330c54d89c394ea2ea267eccfd138616fc2ee813e938726fc4e18aca9db728e45348cee9db3189c0098e3315b233243968d049daf101422c8da915b6341276acb511d2d3b4e4d589a709022a8a768c9e30bf22b32767ca19143e30fc5d78ac317ca3462699cb951a6532d65c087dd1969333e50d8b75199d32165108b9519092ffe5308bfe9b8f016c21e87e911620d446e34ac180b610f43f485bf008a2b0267ccb71169a33e25bdcb1b16f60ce42804c7b88be2e0463d4ecd95e6142c31d85e4988b26c4090888b18893b2e52f84250d7e24d2764c967016a05fc45c4ec794be0cbc3c389349d8b26c4378841118893b0e53986f10d4602a2760ca5f0de2030c49a4ebf95e607242f24ebd92ce08fc45c4ebb936203dc6224eb9936216746224d6394da06dc6b14eb794be0f8c49a4b3b96e2199422c8b3a931b1a144a3898c97bf286c5ba8b5913c62cbc5b685db088e1ebc5ef824499832cbc5ba845f198132de5bd8cb697c326c42bf8be096ff2dfc514868c9d6b25945ba86509d6725945ba88f4929b2dbc4a6878c9d632c6c5bd864a9d5f2c6c5bd805c9d5b2c6c5bd83709d5725945ba88f49d5325945ba85089d4f2c6c5bd81dc9d4b2c6c5bd85009d472dec512849a9d432dec51288489d3f2de41b64e9d96f628940ba4e9b973229741804e9996d6277c4124e97965e2dd43c04bf796ea2fda74acb2f16ea215a5f6cb75165e2fb2749cb75165e09124a7cb75165e129a5ebca2316da2f5a5c4cb89129e22fa748c05b087a1fa42ee8dc6965b2bbc378865b1659263e577851b16592e0e4c78b829a8b04844018d449883109428c8d4499671bc432c8d4495a71e440ca8ad30af618a2606c791181a0652684c79115a63422564c91f061232cc5644dc9923e37246204ce9923e32cc6744c0b923e02dc6054c238612308c1ba847a9d1f0c2456480b70a0d314e0bb8c530acd32be6578176986730cc0bb4e8d82ee09cc17a4e8b82ee101c2484c91850a324437a4c1d983a0a12675c28505ee0a4a555c343007a1b6c3ba4d2386860af45558d22993b0d0c01e8aab0c41305660a83429837306c1a14d1f857a115c68f88ab00ad30e615e803d18720f32550c2bd07f2348a61ecc3d0579348669082a50579318e09a81f11542318a61dcc3b042604d266ec1f1193a3372607c2570d8e33ac6074c3584ae30d40804e898062159a743c3ad013615143764c6198c20eb2661ccc301353a16323845698cb01cc6328a98993f1f2464f81ba953f1f2437a8a9f09dd312662487c89d071f2402480809d03205c0dd4c7798ee06ea73fc03d07f2188268ec03d0f461dd2645cd1d1915264633588af13212b8633583fb15c139f6335838e9cf719ac38d4e798a1616f44c84b018a160ca45804e778a16037c5704e758a160882739c50b03dd2a1e0908725150d292e09084b5149531f60908c7c942f04842078a169ce304842d74e6f824224aa736c1210aa539ae21285a101fd39a621281971495399e21280f5142d2c9621286ab1649399621280da9cc7109429b4e61884a172a72fc4250c9d397621283b49cb710941dd4e5986220c8c5254e578622083a72ac3110d8533fe05a829f19fd394e05a826515c1394605a88b29c9f02d42e24e4d816a075a4d7c8810f1626ba725c881016626424b8c8810ff625c258ec88108a62c72724c8810405391e44085c09c8b22041584e4389661bbc50b4e41896605c45924e3f8966141271ec4b3106d38ee1978513150d368619782cf1b4127f619786af13f924ee19786d3127538e619780c49c6f0cbc3014e35865e10e2719c32f089138c619788f09c5f167c38989909c5b167c35c4e2b8a2a0c7c4d74e298a2a0aa44c84e278a2a005c5804e258a2a07b458e4e238a2a1f8467f4e218a2a1e945704e1f8d6208a41464e1d8d620edc2114ac78d62225c5634be5916216fc1a8813e99fb22c42df8cfd17c9386e37887f9150d3866378801114952d1e3788865168d385e37884d9142d3856378823513f9384e37885b31649384637883e69c1f1ca458e4e0d82662c72705c657163938263188b1c9c0f031c4d74e05896226ba701c3d1132138060cf8b009bff0adc5804dfd83d625c26fdc37f12e137e622589709bef046467f4df5885e33fa6f9c70d19fd37c627a8cfe9bdf143467f4ded8dba2b826f5c4c515c137a60338ae09bcf04bc5434de585722a1a6f1c44f150d37863c98a4a9bbf0e1c5a34ddd8f7e285a6edc8d71b4137660b989fc9baf21144fe4dd58ac62c926e9c76b113937460d388469b9f1d7404e4dcd81da0bd26e5c3b70219372635a82ae959323cc5644ac188c22b026e3c80d15830e2c5604b8b96da16d41e38013093d2fd65c58bf4997b2e0465e4c83972a320a5e1cb6d178534de5ba8d3698a32e546284cab970232aa650cb71194134c65908d3099b32db466c4995973626525d1cb711745) (ReplayFast.packedGroup 6 0x157c0118e2319862bac14d8f33097e3142807c9f71e9640347c9c9571f2540366748d10a01738fc7a5900b1e7a3e447b5500b9e96338c4bc8e3f13ee3cfc32a8f3b1286354a804c87110323d327b2cad11ec93cf67a58ce31fee27dc7a58f5f1e66307c74689791e523c9455b8a2d144e0acc4f184bf1e7a27dc7a58f5f1e66307c74688c1156e292460e900913463dd45d48e1d083e072c6284f3d98aa3cf40518c6d184a2e3c0e58f091c3940264fb8f4b183e255c61e8cf51b9e06fc28e8e8d1a22305c55b8a49183a2eb453a8ba91ff234bc61f8b13160e2c4454e8bf31c3a18f439687311a162fc4601cc2708293cfe79f89571805401e7468dcb1fa938fe5248f291e4a31cc7a589571ec2342460f8f911eca3cb462a8e3f1b91401679d89851fa53f3e6848dc91ec138fe7a58957118219546718f7f12f225447448dcb12923f547c78e3f173e1ce44388ead1d5e03ac5898ba919853e3e5178c3d1f1d38fe4f18a2314ca1c744e08f3d1f1208ac34e8bc11c7e30ac6d68fcf1b812a8e24081ab0ea62a8a801c35f18a1400624089871d5e34bc0d58aa29fff223c6af4ffd8d5a37027fdc957183135364658d4c9387307417384c713853fe64bf8b0f1a5d3fde7948a43147a31dc5554ff5983a05240428f589fe730742c585311eb13de66e58f789fe33a346e58f7897fb34ec5fe8d0a9b3315fc6cc4fef990e31925d5cb69175615fc72d8eb89fdb13cc6bd4feb94c63fa65b08ec49fcf20a479d4fe5948628f463b8c149fc72f846254fe19d12372a7efc5ad133223fc7ef4fd99fb230727efcb1f1c113f264cb855f163e3f227d6c94912fa23047168eaf1d5a2be40758def1f5a2ea27bccf3b131205647bc4c4596d231127c4c9e30e3a2efc7c48db69fbb3cec10e8fd49f7f2adc70e8ae31f7d3e5e4bc8f969fb72e447b74fd984ce082c7ac4fd19fa230727ebcd0b15393ece7d98bf29ebf25247af4fd59e7625ec7e9cf791e753f4640c88711eb13f3e0d98e989f9b2ed47504d2d9a5a34e27e5ca43147a31dc60a4fc98c023822573cae71096328a7e3c7d31d3236b27e2c6b714463f0e38482c519793f0660e839308da3d627dfcb191add3ef65218a3d1e6d3eee5ee8e929f73313c6c04fb782d6076a7dacb511a193ece68a8c3e9f6325ec0818d9e9a9b13243848d4c9f5f31fc28e81bf1b9e33d461e8a7b15023d32554c48506622aa277acf31190e3bd27a7c95718fe14740df8dcf19ea30f453d8f4e9f5b157c55f4fab810a05241698f5a9f430f5c50f8b510bb63e827a7ca811e9d3d967b28f929f533a3470e4f319e6233727d3c97916223aba784cae3148e3c240f38aa5188e3cba7afcaeb0d4a37ba66cc4e319b1322e5b280f91cde35c26dac4291925304e6098db499c7338c6458cc5037e373c7af8cf49f233e047c88c7e9f4b2b8c7a84fa3824e3e862648f439e8631e27cfcc5d1a853e765728f9b928e3c9a7cccf13183d3e5e5898d2f1d5e2ea40118abe9f2b27dc7c9cc3d18fe3e4667a851d1b9e06fa7c7cb91097e37bc5758c3a9e7f372c63f8f3e9f0f34445148a271b0235ec4658b971f0d3da6460898512823da47574f8d972212fc6f78aeb18953e2e5238c47154a23045248c1d12a62adc4e38bd51b9638745f28ae3162226144a08def1d5e34bc4db8aa89f132f2c3264ce59e5e3d2c7c08cf519c93e1e61f8b0f1d5526be723895715c62c447118eaf1a5e26dc4d74f8589c6076a7c1cd8b155e35c27c0cced189a30f27bfcd0918653df624283310f563b726a6ca29144e3d0c6c2496d8c8235826a5cd4b12da35327bdcf291e4a291c5528ed3188e31fc644851d037e373c67a8c3d14f62a045534f799282354a7bbc99718213dd62af8f6e9ee70f047b8cb231c113dbe57189491bdd3db64cc8e089ed73ca45218a3d1d02306a7b4caf91bdd3d9e757897f18fe30fa7b2ca8114f63d8e60e8f599eb22eb27b0cab71eba2ec27afcf5f13ee255c61e4f5f956e2ec463f8c1f1ebb25446294f5b9536330c7acc9a317513d5e70e8f5592a23a227a9c9771a6d3d464a4889f1bdd3d3e26382e71e9b2ea45d24f4b948628f479b4f499456289c53287029e8f28a45138d85084235ea7a2c9970c8230427a1cc5d1d253d0624084c705ce2a8a601c51d187a300c0df4f3f983e3a3279eca2b144e299438e87029e77271c5ea89c115832f94499893712722b0279ccc7715553cde63b8c149e6b290c7754ce59b9e339463f4f3398763cc64ab8c3c9e5f3ca45218a3d1ddd3cb67948a431d023472795c9830756357a794c9571a41390e721896714be12cc2b889349b3328b45138b691b313c9e24e8de89e4b37445218a47193d3c8e534807118813c8625f87491b713c7e4fa89f31c253c7651b8c149e3733b42974f1991da016c68b8e409e2f16b42638e089e2b0ce47534f13991631fa561c9f71c752ebe6888baf1586384a5fdcd7117f634e2788ce8b10d62b1a716c75303562aa25c4c1fd1016387467e4c1998ca33d42dc8c3d06d630646178c2c9b47324c6e28da307b60b447168b889b47324c6e283db1b452ede5db8e92980b12fc3f882551b02309437989ea95332a64007849d18092b7e56f8a9898d731ac6824f0f961e3aa2786ccf519ba03f46324f0b8e12072c6258c649e132c446b74f07961e3aa2782c16b1d51)))) (q (q (ReplayFast.packedGroup 6 0x3cec58e8f7f156e2ec474486551ec23d5479d89431a123ec46e44e899d12314c60f8f911e5a255c4a08f8f034a08747b78ffb1c3a2d4c3848c849e1329247948f2518e63d8460f8f7b1a123d8432a8fd51b913d567bf8f551b953f86627800c9fab3dfc4a88fe11fa931d66368d0a9ee32a947b88baca01b3d2c5c884bf1c462bac79950058e62335a558ca2f146236da58ecf4b19c63ca455b8d111486291c51e8b1d134a26a47978ce518ee31346238f81183e18545528cf51d1a3d844608dcf1ebe06fc799851d1562291c7978c47154a19546728c1f1ec23a347a58c4d1e7e338c8028f4b1e5e3e0467a8dcf037e14746268a47188e2a946728c1f1ebe3ccc7b08e8d19c6403463a8b911bce2adc5c781cb1e12387263ac979129223046888c17156e28b45138f6f1bde38745778af903962dec5f98cf9029e2eec25f8c24a00b401479d8b87130a08740788ffb18ea3cc2558caab1ea22bbc57c8ae31c3a33a46888c1712f22ac45bd8edd17e62d6c68581170e5a10546138d8c9e83107c6d04b1d9e96338c7948f251a2229246398b1d1e822c747a58ce31182402c4c386e31d5e2be47a8500b90b2230432a8b1d14923ca47928c731e96338c7bf8ab712ae25447a8889f1a122bfc57c8ae320163d947a78f9518aa3abc7588f611d123d5c4b7897312fe372c78b8c231fce3ebc5ab873113763e8c6aa83a31ff5402e8058ce91a213d062408ed31ef63d0460f8f61113e27dc5518b8707463fec6748949183e3a345248f291e4a31cc7a58ab7145a289c4bc8ead055610fc7288e7b1c462bfc5778aeb15c6383c7998e1d174a2da43ee8f87177a3652551c89f14923ca47928c731ef6307c7468f411da612046888aa313ee227c4a48f4b156e28b4513843f1c8e3944711859715fe2bbc5758ae31aaa355c7998e1d172609fc5c78d1f0582383c56b8ba50b1e2da45dd8d94954733a4756c94912f23abc7568afb15f203ac67f8df11936383e4cc8e0e9fcf3f9c802500b91822c745248f291e4a31cc7a58ce31a22305c55b897912ae3d447af8ab115de2be45718eaf1a5e2dec7a784c71dba307c7468f611c3a27dc5ad8c3d1e6633d468581171b9e10540df8c270a3a36343968bf2963b29247948f2518e63d2c6718a29148e28ac58e8b8720162a947bd8c47183e3cb47468f611b9627dc5518a491e523c94639900b1ef634446748a491e523c94639900b148e2a946238f2d17f63dec60f8f6113ee25247698481163a3d2c4d78a23034a24645a28aa7174a107c7c484bf1e662bac5918cff00d6128c77449af9e96338c8058a47154a311c7968ab714923ca47928c731ef6307c7b089af12f22fec4fb89491d1a372c58e8b871e763f740788ffb1e62042c0d289191a9a40444aa895315c637dc6cf8e771f09404670e87091b1e140c6278f870fde049467d871520212a8e62a87b902b23cc479d8885021636cc0ab868317822f2c7a586851ff63dec60f8e8d1b96056479d8aa3132e25242408b87156e28ac51381a513c62f446d78ba5058a3bcc70e900115c63f3e7238df29a9b307c7468ab71a222c0c5878b11187e353470e500ba0163d2c7e78c1f1f223daa7e7cf4b163a3f3c3428ffb0f72338c4c38655170e29245238e8d1ec23fc44fb8f931e6222147d68f5f1e9627dc799812b156e28a4515810b06be36cc628821b172231647b78f871c393eb67968c471f5a3072805d00b1a1237227e7cfcf1e963cf460f8f911ed53cf67a58ce312f223040958655163a2e1c5248a4712ae3a347b08dcb1ebe27dc7c98f33187a3cf479d8fdd01e23fec7988c751e5a311c7c58c1d15be3e5c7c38a9d15ee0a827e7d00f1f9d402e7a58d111ec23e4c6744d4d943a353257bcbbb1a1531d64fb8f4b1ebe3ccc0958ab706be042c6288b911ed23dbc5cf8e1d1b1e31d47c34b1d94923ca47928c731e96338c6888b1d15ee3d2c8058ab51f263d846848dc8956b402c6748d1095ef3dec674894914923ca47928c73132e2bdc55a8e2f023d2ad64a48aa30902261c8008ead15f203ac6f98ab50abe29d45d24ef38abe252457d8af91de637ca57bcaa3130e2c6c7238e4920023ab46b08af70f8625c2805cb1d1e96338c5248a4720163d2c71f8f911ed5402e7968c471f5a30727c9c9f71f2538fe5248f291e4a31cc71f89f70caa3d2c6718ab7183e255c7468ff112923d7c7998f8f1bce2e3c0e58f091c39379e15989f71492291c5168a2b144e309462887c518da107c72d8bd11bcd38fe3c188c11e96338c4c389971636255c7b08c1f1c7e3ab47578d6115ee1f0c4a48df89c7f06ac3a98fae963b29247948f2518e63d2c6718d11148e2c7471f900b201d2c765528f7b188e315460f8f2d1ec233a45248f291e4a31cc5fd89f712923dec60f8e8d1b963b4c2408f4b135e401451186b714ca2d145538ba5083e157c4cc8f89097e3ccc5758b231be633fc58e806b0946008c7748cc310963fec21583331b1e2f2469c50138d4a2bac7114bfb90e2206455349af92f227dc4a48a491e523c946398f7b183e3a342408ab71a2217c432488e91c8e26bc70e8a650e3a40445898b0f198630fc39c8a1d12923d2c6888b0315f22c4c5878e23198630fc2af86a5053606b45d28f3316d22fea808c9f712923ca47928ed3090229246398f4b1d5e34bc55a8c9b083e) (q (ReplayFast.packedGroup 6 0x25f46228f0913c63f9c7a789f7163a287c5128a49148e2cbc5a8896f1d1234446748f091e9e2c7450f8f4b148e22145038a051dea339c3208c8d088238947448d1119d225f455b8c1f18f23a3470e8ae30d0a265c7f38f29148628f43c18f6f1ea235845c88b9f18ee36dc5554e25954a311c712496f9da636b2622cc3f188a0eac3f781251c9e388c295855f1937340c64d4ed3924606646778bc514d632fc70d4c799d122e6c7f38f4f163a3c2450f8f4b1486270451e8b5313c631e47a58ed3163a3c247a78fe713c62d4c74489f7143e29247948f2518e63d2c6888ce912fa25244b78c3f18261e0c436807f0902404c67d8f331faa2cac66181171a161f1420a8cdb184e32b46d64c139d1234447a7896f187e0eac58e8f091fce33a44be8685132e287c7a58a29145630447958b990c822e7c77a8c131a7531e67fd82c5197a2b342d88627002606647198c591cae2f1463c8ce71b4e14f46648cce995b27fc6c64c13910a304a4b7cb1d1e123d3c7f389e316a627dc50f8a491e523c946398a251e96291c59787311fae2b34595819919de3ccc5e28a6b1ebe32fc5534e899e963a247c88f6a9d133a2478489e312de2adc7a78c1f113e27dc7a58957187a3a347f38b1d143e34447a88f5f1ede2bbc70e8b531fae30fc7c48ab7183e25bc7a88d1119d23a3444f8f6f1c3a2bbc4bb8cad1d613a265238aa5188e3a227c4cf891ff53f5e52189c11fad25be7a5896f1f223daa4b7cfe71e9e2c747848a1f14923ca47928c731e962adc6888a47183e3a344a4896f1ff63e847a5896f1ff63d3c4fb8c1f12ae30f455b8e8d1fce2c747848a1f1ebe3ccc4f18f891c3a3dd47b78bab17223cb41af8de69f4312045528c4718aa3cb47d088d9187e278c5328b451f8a33a45538ba51c3a25dc3a0855f15c62c547508e23001a04945fc8fbea01b399c765c9671d953efe7558b971a713e261628adf197925be7a78fe713ee2c747848a1f14923ca47928c731e96291c4a4896f154a311c62a8f2d11b229945a28aa70e82107c7508f891f7e003464684bf201a3bd45fc84411e660b6469c8d8f10962e5c5c781b51ac925be55b8f4f183e3a347f389f7163a3c247a58f5f1e6625bc7a789f71e963d7c7998fe7163a3c2450f8d11148627045a98b2b1f1e33a44f189771fae30fa7c7cf4f13ee3d2c7af8f33165625244ab8f09195a3cb47c781cb1bcd25be70e8f7513c63dac5d5ca49148e311c54f8bad14ca3fd45d54fd78e62333c76c8acc995b3c244f18b1d16a6287c6888a49148e311c54f8a651fea32b46868c3f0c462eec7eb4fe79e963b4c6888ce91fce227c4a4895712de265c5c38f091e9617e477a86411efe16144368e491cfa352c71185971aaa2bfc3688e0d19353dfe4be8957132e3dfc4ca8c8e9fcf3c247948a43147a0acc79c4f178e623a4a4b7cf09148e3dac2e38a9e995b2c745a98f4f1e12287c5128a47165e1cc46778da913fe28146828cad192d3ac67948a43147a3bba7ebcf4f13ee3d2c5248aa502563d7c7ea8fd71e653d3e7a58f61183e3e447b5500b984e2e8a5e9ca1f1a760b145e94e899e52290c51e8e81183538967948a43147a3bba769cf911da5311658a898307563aaa6cccf29148628f47774f7b930602647554ed39e52290c51e8eee9c9b3ca45218a3d1ddd383e66d8eb89e7f1f4c74c4f53956e34447d082c5187e3d4c70e4fd5962e1a3c7554f099e963d547848fd510523cea7aacdcb1eaa3a344ab8f95183d3f567a58fd513ee3cfc79d8f0914923ca47928c73163a2adc68889431c1e19542f8864911d239342408aa51da63dec7248c1f1d1a227c8098e231e662bfc5778ae31c3a2d4c6cc8415191a31146748c5512f6265c6a58f7f1c49383e7a58fd51f26344460f900719d138967128c9a9b33342c6cc8cc3174a23fc7074c459442343465f8149154d3ff6574849d1ecb2b846fa4fd594923ca47928c731ec23f546848dc89fc33f846bd4d4b890a0cc464d4ef58b720dac77a4f31824e132469c4fd59ec2307c7bd86551fa93dfe2428ebb86ca3582784cf4b1e123aec4fb8f3f1e763dfc7a58ebb13ee3cfc79d8f09163a3ca47928a4902b2352c7984f7f9e5a291c6238b1d149205647988ff5153d3aee5248f291e4a31cc75d8f7f1e963d5479d8f091e523c9452481591ec231547b28c1e9d773dec60f8f609eff3dfc7844d4b9f82236462a4bcf88da386a784cf0914923ca47928c73163a291c5e78d4b1e112f3e5528c471e5a2f3c1c9846d154d2f865cb8e929e632e1c4fb8b1d1e962adc5248a47128606940ac821d01e23fec7988be113ee29247948f2518e62c745148a2b02163aec08589f720053aee5528c55144229947df8d0d1d422cf450287411b662a9c5e38eba97c33cb46238f91153e2a9460f8a2114ca3a347af8f6f1e66387469d8be1001a188c5fc8ffd1c353aee1f88eba9f7f29945248a47001a188c6468bf9088237046db86ad07e2386a801cf4b12ae3e3c7af90031e652f3e7a589f71e7e3cec7bd8c1f12823a342408a2d144e2f3c4748059201a404c73a8f331f7e309407c8bbb0c9a36246c88811083e31145534bcf9ef6307c688900719d13efe5c7863d03963efc6614d4b9e963e4c32a8d11183e401c6744fd38caa3cec4a989551fa6352c5e787cd03b53dfe5c38f4b1eaa) (ReplayFast.packedGroup 6 0x2b2c5788ae51f3a30645b48cfd1c1e10144c58dff162a2c647478bdf1d0d2fee6078b111e223dd45fa8abe95af286c5a88cbe9c8f18546234f8796a22fb257fcc7113c62b944a3812b1a2a37a460686d91ede21ac6d78c0f0332287c5a4853d178a339a707ccf51b9e3a225b4cae50caa250c4bd8b689cf733b46268c3d19ea373c5f5893d14f22d7c53b89b114d631c44aa8be3182e3a2c5d88ac71df63464565894715ca39ec7078cfd13c62a7c7df85c714463e7460c85231d1210145eb8013178233bc62c8b311bc20a0c3498aff1a85383e572894712f63efc32a8b699bd224642c18d529cf733b46268c3d19ea373c49e8beb18e22f8c60b8e8b17623bec5658d1912aa29ac4d88b5f14f239ec4be894702b23efc32a85831aa539ee67e89e31f7e3e7460c8523088e3a242028e7b15e2265c4a3897d131637e43c1812b13c62b945358b151d523bc46f48341187624642bf8b691ac22e7c7074e7b9d1e2cbc50d8cef1a81383e7078dae996332c46e04aa396122a8a728c3f11fd132c66588ea2954720f46794aff96fa37a264fca85150229ec62bc9a51352315c64f4c339a1230ca79cc97b1e7139264bd8cf50b720dac72486691f45379e4bd8b8708fa379a64fcdd1193e312457f4db19ade21846d84fa399ee3e0468e4bfd86722ff45bd49bb93d6364a7d7cbc5197d2fa62dc836b185e255c61e89f913f6346477d8c8f186a147277dcefb12722fa2647cbb112ae254463f8c3d183e27dc629499592ee3aaa706c9771fa92bfe51b8c1a9aab01c46124cab88be32ac63d8ee29cfb29ac6ee4e49970e1d246f34e4b837a13a46d0494d962a2b9449781e7025636c46b78d1510c2253472587fc9e9f29147a74f7f92ae30f45f38ab89c4f266c4d08e269f1f2c2c1828db0995b2d446564bb993c6111c29186f31b5a2ee46c04fbf954a12041ac8c47174e374c53c8a7f13523182603c481180d2d164cd89a116012eae4bb8b151e0932b66568ed49f433a5c656c28b129d330e2238b510bb6333a809cc3b180b0d7c6024c1394d638965328d5892df35bc6d8886112993b4e5a88cd69e9f290464f8dd09c9f393c6d44fe793c60acc5664c9b93c62bcc727ccdb16a636960068ce695e7111c5664d4594d215dc6a24ee79dce2b1a744c95118e23a22761caf31d85377e5368a731bbd3cc65328f309be72ec4773cee71d1534de4058ac49d132f9c657500394be296c70b4fdd91da371a803cb2b039635f27d8ca6505be34e279cc6f91e7131d62718d9e98df2c1c5bd4d47825637a47558b7d172e360a6b2caed1ac936466c7828f1b212e4e61e8b93021613a466e8d1f0df209dc0f98d469a3b34742978e81146e2aaa500caa5048e185462f8c9319462c8454d8a7715392fd64cd89a11bfd35961858ae11bd615cc62f8e2ea00b2d5c8024bfd8c663a9a77dcefb17d12b6e3328b3b15b636a27ebcc7112aa33f45d88be3182e3a2a67ecefb19f93e266388be298072cac6014f3984ee3522794cf29148628f479c4fdb8b063cea58ecf6119ca307a778c00f1de1379e6438bbf8df235227bccb1715393d0e26488cb1e85300e5168a27039635f46018c2498f30a5c6f74f09956e3c246728c1f18f23de47978a47177e2a7c6238aa5017e3a3430a8c4d148631dc4d489a51e963ca451e8f5f1e66379c7bc89e3148e3cbc6238aa51ebe2c7450f8f4b1f023f6c7c48f0919ca34447bc8b1d143e31e47ed89e316a63cbc6268f4b148e311c5528f5f1e662cac7eb8c3f177e2a7c674897d132e1e0c0958615135226943428fd51e563b745cf8bfc9bcf38745718f6f1ea22e440d286d91556379c5c7863d06be3b747fd888f1ac93f6e7848f2f189a3d2c5238c47154a31e47af8f3316562c745a98f79143e2efc54f83150c2a290c63b89a9134a26744cd8f29147a0acc223852915563fec7a88af91fb6342c08b8b65082a2fd46138a009fb73b747be85891ad128065008d8c9fa70c2c64a4c7999ca307c7b04f799e5e291c5df8a9f188e2a9432a8ce5183e3a347bc4bbf9e12339460f8e8d148e3cbc6238aa51342266c55b8d1113162efc61f896518f234447848ce519d22efc61f8977148e3cbc6238aa51ebe3f4c2e389e3163a288409586151e963e044d489a51fb62c745a98f2f189a3d2c5238c47154a3d7c7998fd318ea31ba7edcedd1faa3e225dfcab719ca307c7e989e314ca2c745108a471e5e311c7468aa5144a2cbc6778e43188608ac3988bbf1fb638727e9cd1119ca33a45238f2f188e2a9432a8c1f189a290c63b8f4b1eaa3ca451e8f3b1fa6250c7d890071fba20a40788ffb15563bd4085900298f338745718b151bfd31165c88ec49fa73d2c7aa8a471e5e311c5528b8705be3f4c77a4fb19286291c7978c47154a19546728c1f156e2ec47d88c529e133d2c7848f911ed53c267848c4518f23a2455b8d11183e3a3470e894915c630fc58a8d370132392c418835b1be635bc6d8889f0d4a21846d24d379a223c2461f8ab7183e31e47468e1d15c625247448ce912fa255c5cd89971a6e1fbc0928e4f1c4614ac2af81a519353c2678489e31e9631147fd8fe71e9e27dc58e8a1f144a29245238b2f16a2176c7698acc9b333ca45218a3d1ddd31167a58c451f223662622ce890d0a31e45cd8997156e344460f89571d1a38744a48ae319d2))) (q (ReplayFast.packedGroup 6 0x27546a04e87a00633ba558ca4115a9392651f8ad49e73278c5664fa182b62d2c7d04f3d96a22cbc50f8ed5199e2f344088eb71bb938a65728af1087e389c7144fad943e148c5a88cc315e6056c31381991c6a2f1474f8ce69fe33fc44ab85b906d630bc61a8e891b9e33d461e8a7b154e3eb44aa8dcf19ea16e41b58c2f186a14746478cfd1de625ec4ab8dcf19ea30f45428d211ba2327c74185b906d630bc61a8a831efe2ba44a48f3d043a12747108e7711d2234c2198f391aa62e0c1c6866912c211946628fa3132e392464888d914422ac279ec97b12ae373c67a8c3d13f627e42dc836b185e30d428e8c8f1df62b2c51a8a33146228bc7bf8ae9129230b409e8f3d071a19a46628fa316a63a1c384900111d22efc6a48c8716d603f447b8db318ce361a79ec97b1ec93eb628e8c7f12a233a46574ff19d12373c5f48cf495632ac45ec8d3aa0032bfc8008c4b2017402c20a500195fe38846258b7d0fba3092779c95519ea16e41b58c2f186a14746478cfd18fe307c77e897b0b063d927c2c13d0e122fc27b2cae912923d946a988e91c421b6471150119c4204927b2cae91292069448c8f6492df31bc4b74d4d9a2a25ba774c7f10e12361a743cb53150a33dc6e88c9f1d062a0c5178b87105205647438fa2994b373c6258c2f194a30b2743c709190a324263dc3c91afe31ec63ec0251bc12e9e6348cc117da00947344cf399ce003448e8c6919822fb40128e589f932f8c6054aff928e003c5768e20977f25ec0788bbe990332046c04f6399822b52536cc711be52b8624e8ae09e9f3d3c6484dd398e237ca75bc9671d6d39ee32a89491cf52fee32a8ae91292160c4bd8de91cf737bc3b98d52941b33b46268c3d19ea373c6388be31816283473d8ced189a30f467a8dcf17f631c45f18c171d162ec44aa8beb1df63efc6e98cfd127a2b2c202866513c629f453f8a6d141a39ec6768c4d187a33d46e78bfb18e22f8c60b8e8b176225545f58efb1f7e374c67e893d1596199468c8ae913161e0c460812b128e2bc453f8e4714fa29d45b88977188e3d8c50f8a23181e2a7c587899717ea37e455f8aff0abe3f247538f71153a23143e18c3b16b633cc6b08b9707562e1c65a8c189ec733d46e7893d17d631c45f18c171d162ec477d8acb080a19944f18d1915d2262c7df824715e229f453f8da915b606645c78bc51bfe2fd455f855f1ec6311c59b8b3916b633bc54e8a651f922a7a7b1ced7165630ec0078ca294db3a3c5978b571436401476b8da90e9e2cfc4d7c6271db632e26e9cced189a30f467a8dcf127a2b2c22c8dd3181528366768c4d187a33d46e78e8894032d4c65f4bfb99da313461e8cf51b9e31c45f18c0b19da313461e8cf51b9e24f45f58c7117c6305c7458bb11df634644a38af1159625547df8e7b17f611644c58ae91ba633f44f18665080a28044b98a0b141a288c50d8a1f1d1e303c5878bf5135e2cac7788c3a935f26bc4c58fbf0f0623041ac8a6d14f229147b18ba11d4e2ea419c8c1d174e303462a8999169a37e468287c30e7a358466d8b871b5d28065fd8e7b19da313461e8cf51b9e31c45f18c171d162ec44aa8fbf17d63bec49e8acb08b2374c67e84050cca278c68c8ae90f06091c6d48adb1246004c5c78ad9179a28046768c4d187a33d46e7893d17d631c45f18c171d162ec477d8acb17f6255473d8fbf08b2374c67e84050cca278c6d48199178a004c56c8adb171e248c68c8ae91316251c57889771bfe31f45c78ae9128e33b46268c3d144a2d4c6828b431d0d31f66078bf5135e31f44918fbf11822cdc59c8b4d20063034677833914d629947b18ea698fb34145a18b3f1d0d28067478b2f16ae3c5c6828b97167e2cac8018c3b1c8e311c67786a5001e25d45358a651946280454f8ba517be25f45d48c190d0a340a536c9af1f7e311c54f8b23183a2e9c5368a7714e63f247ad8b5b1a0a31f416d4b239f7e23045d48e2d174126be1ac8e47148a31ca743cb2b200630ec62386a51aca003c50085b1183137fe6388b09161e3034607853d192d374e6768c4d187a33d46e7893d1a322ba44a38acb0caa25ec7788de91e4e2b7c5be89191832352409e86f917e233747868fb98e7a11f47dc4bfb99da313461e8cf51b9e3a227b1ceed06b22bfc54f8c55148a3d8a776c9a51dd92bfe0d58e2d1749301e5a9866519362bcc31380131c6a2b6474f85d71a093efe7df89a5180d39ee73d8ced189a30f467a8dcf18e22f8c6054e0f95ca251c2c18de90db237ba73dcced189a30f467a8dcf17d624f473d8a7f18e225545f18c171d162ec45638efb1a322b2c5788ae5188e2a947ce8b69183233f44f18523088e383c2028aff13163a3c50d8d4103322f1456b8bfa9c1f33b46268c3d1c1d39ee6768c4d187a33d46e78beb127a39ec6e98aa7118231c44aa8be3182e3a2c5d88ac71df634645658f9d16d2306467e89e30a46111c6ff840515fe3a3c50d8bdf1a823d6c491801316322f347438aa70f0623044cb897d1f922e945d483650a9235445d08b971f0e303a743ce87165e28945a8900317da132454f4e87981e3c447ba8ba512f234bc5d44dff99ea373c7444dd39cf633b46268c3d19ea373c5f5893d06b2374c30a8c47148a31cc4cd89a1134a26a46388fbf175225545f18c171d162ec45638efb1a32) (q (ReplayFast.packedGroup 6 0x2d4c56d8bd31f0a3b5c2d88b4318263c325dac53d17692b8657085170a960aac4b74fb980fa227c6fb4f0d93c628947438da8a0271274007901318312f9e51889f513e6374c77d8acb18e23f245f386551fae25ec6388f7f12ae251c5748be31bd23c9c7788bbf182e39ec536838d181e2d4c7864cab8e7a053c6278caa9e1b337461d8c1915be3c3409e8ba304aa3ee2647cae51bd12f9e6388a3113e627d45f38c8f1fad2f9e5658efb17622f9c7454e5392c219a46ed4d8788b2042c3a4813d0e123e1407e873d184e313c2208d810592361a647ca31191e11644bd8c711efe33d44ab8d21128e27dc5068ae91eca2f8c334838d12c2303c729897b1eca0e346078b530cd231c45f1845912ae348409e8bcf027a25ec7b2838d181e2d4c3348ae91316116463889571a422bc45ba8eb70e7a053c16d8c4f1cc639b45e28dff144229bc6068d1516121fbc0928e271c5d37fe6388af11bfe325c29e8c0d1a2a1fbc0928e271c5d2f3e7478a19179e325c5048d1d0fe21c247c2873d184e31a46278441195a3ba44ed8f8a9ca7319410e849d1ca639dc31a833b0b6e01645df8cdd170611944ba89971bb63a3c5978a191a3a2e4c3a48ab91ba228e451f8e81183537466e88e83154a23642368c55154e315c7a74ab9944a34ec0068c8d157240326edc21d128e127472985b71cee01645df8b8312f635245b5833b00d62d4c4ab8d211efe27dc4fd8c0d0a7a34747018b9318be376c61d8ad91656072c6c64bcf827a1164006891d18d22b646508f6294df2eec708813d17022d4c22c894713ee14f474e8a6f179e28e451f8e490fe21c2460285e31876369c57f8d7f11d22efc7864bcf979e3472537ca6f14e62dda75bcca11a39323e4bd8c711eca29b45f18c16957311041a98db694db3a2c2c18ac6946328c45f48cf51b9e24f45f58d1914da3bea675c97918dd33ce50c8cf2976b287c5a48bb5159928c65188ceb0b720dac6178c3515713a162238e84957314744ab8c3d157231fc6744ca5920620d470c4a3199d63dfc63885b906d630bc4a38a31194a16e41b58c2f186a14746758c8f1d6e3dfc63889f9146204f44ab8c3d145e28cc55c8c1718fe3bcc61f8b571de2402a652cc2d093a2ba46f4500b9702373c625900b194928d64bd8f649de704f45c08dcf025634547788bf3189632945a685d716561f7420a8c271b153ade6758eb7146233ac7798f7f18e2373c2dc836b185e30d428e8c8f13f228bc51a8a7b157231fc60f8efd1f3a30b45428d4d088e278c2918ae518fe305c4a3812b143e3eb45798c3f1246004c0cc8977162a34545e58c59178a39c47788de917e6351c6258b7d16920d7c27987031c4a3432542c5b906d630bc6758f7f18e228c47ce8c2d088e278c61a851d191e27e42918ae518fe2ae460b8a85150628cc5178dcf11822dec6178f9d185a2b944a381e712ee2c547788d6f171e30a45de8d4696f730fc4ea8a1b198a2c444bc8b7b17e63e847a88f5f2002312c1af8fa29d6f255c61e49d5965e111c4f18523144a287c8078d4113aa274c76a831318022f341e48eb71bba29a42ef8cb902c2350a4b6c99712fa25b26a6c86b19893bce7bf8c711de6373a675ccf51b9e3a22518ca310b720dac6178c350a3a33ac6a68cf719ea373c7444d4d9a9a254465785b906d630bc61a851d18fe33a2675ce891b9e33d464789f894632fa467a8dcf127a2fac5368ff19df634627b3cb75161e3d9a6a6cd4d12ae2ba44a38ff11d12373c67a8c3d145e28c44f18ceb0566274460c849d1bd533ae7f889470b720dac6178c3515d235344a88caf182e2f8c7448dcf19ea255c61e8a83150a34846e88e8319d629ec7d1889f18ce251c6038c19093a37ae7178dea98cf33141008c671c4610fc75649fb928e12748084d4d8b720dac6178c350a3a25446578ff11a9a3a2463f8c1f1dfa33a44ab8c3d15062a146908dd11d0633ac53d8aa718e631242dc836b185e30d47bf8ae91316251c578893313f626d44f185b906d630bc4ab8d21187a30d428e8c7f13f62a0c5428dd11d0633ac53d8aa718e631246e78f7f15d225444a38af1126601f444f8df71bea388c6f88e7315c210fc2018c3f185a31845978a1b088e33145278a251a82274c1388ed5190e30045e684d118f63adc6ee8d5714ca352c64849b59f4626d415989e3150a289450f8f3915ee33bc5988c1a936b3314588886b1c5231826a6ccf51b9e3a22739ccfb1cea39cc4978b151a992ed65da8ce698c325e4588898b1a5e3e9c6378c610abe26d46fb8ecd16013cae4cb86851e5533de67b89ad193e30f24e8c6650e12361c281844119b6309c6d789d11f09301e4f18a1f16a628945428a8314f619946038c9b088e2bcc5e98b431666189c0cc8bc11db633bc6538e351ce237845328e9f00ca35642eb86eb1b3940468088d1493f7148c616849d15ca251c7178dea93f3255c61e89f913f62ad677d8aca9d0b350463ec01317822f345fb816118f92b86572894715c131ee5c788fd18f61bcc7424a4f965e30f451a8a2f19ee248c0098bcb179a306c76d8a69166e1c0c5278beca01f2d445128b2f0c4e004c76d8bcd19721d3c74b4af794d2306a7cbcb1112fe3aa27c5c2c91b01319e17384c718c136ce4cb85431ac13a1e743892299e72d446795001943630045e68c7b0026) (ReplayFast.packedGroup 6 0x312451f8d211e4a2f9c7408c98989334847928be71892326249ccc33121534864ab8d20926f24dc49988ed12723a425a0c93d17d63fc27cfccb3094932b6141845f195a05847cf4e67966229a47334e8597c630d46624d859b0a1ffc6bf4c19993a39fc570ca3718ed27ee4a48ae91e4d347620f8d909bef2cfc6824f7393323dca637c97918de30326b3c1b51002359a73bc9e3056636b27fec9e315e5330e4f18cc29e2b2c1c78a496f919e385a6d1cc5f1b4533c658487671d5139ee4c2894715d20e3473d4bd997b236da73dce7b1bd12a06634873d17452f9e5f38a8119e2255c61e4a0d93c6111c6d74dc782b634da5fecb0717f926be50d89ae9463248c62149af935e2bcc4e98c7c95772994806800c99e32f9c6788cf51b9e2fac55d8cf51b9e31c45188fc8957731c4476895512a62aec6e34f8994ca288c4f18b431d0e2cdc59f8ed6946333d46e7893d17d62f9c6e98efb159628c44988f8919fa101463889571a4228344b784590cca3ff467a8dcf127a2fac6e98efb159619942028a1f0e82393c50a8a131e193ff66078ee31c422ba47fe8ae90cca11642028d21128e2e044f184471b5e004c56c8b3b1f0a2b7c00786a51cee37dc1008d1c9ffb31947fe89fb181a23ac4f18d1d083e0acc6d086271b5d25be67a8dcf127a2fac5f38dd31df62b2c51889311f1233f42028c7112ae256c53e8a7f1dce2b944b78c0f12f22f8c60b8e8b15c230647148e851c413b8e332840514fa29fc5978a1b16ae278c66b8da91dae1d3c4918b3f1db63b8a742ca1b0a46278c2238e85135e35043a78b411246066477180251a8938a64bc8e2892df33d46e78dd312623e2467e893d17d63bec5658c71146228345f18c171d1625bc5f38cf51462373c6e989311f1233f43a0893d17d63bec5658c7114fa29fc506852f19e6388458a8523143e2894572840512ae34844a38a8113c6111c7dc8af3176a189c49180130332303471c8bbb18b22f148088cbf20262ce476d8aaa92df31944b789ed1c413e2667a8dcf12f63e245f38cf51b9e374c6388e531c422fa4518893d17d63bec5658a6d1dce116453e8a7f0e8228646798a0118ca00341838cdd18d236844e98ac49f133e246074e5399ea373c4bd8e5317d228c467a8dcf127a2fac5f38dd31df62b2c6388a0d14da3b9c22c897b1bb62d4c22c897b12ae34847b286691d6e0b6c5e28cb71a393ade5a98eb69bb731945748f650cd225846ed4e539f12303a5f4ccf51b9e31c45368ee712f624f45f58dd31df62b2c4058e2117d228c467a8dcf18e228345368ee7127a2fac6e98efb1596272c09e8c6512f62ba47298f6497d3303c7c4c38d1ec938865f18e8e99bb12744a3889519ba2efc4748ae91c4129b64bd8cf51b9e2dc47b28a6d1f12305a4d7c44714362cbc7428d410e9e26ba518ccf51b9e3a225f3cbe71462373c5f48cf4946328c44f989f517ce346477d8c711be52f9e5188be71b9e33d44fb8957187932ae7c287f10e1232aa6d8caaf1a09320609e89470caa3bc45df8de71896321c3ee8255174603f46404e7596ce32ca5f3cc7117ce3f227dccae9128e3ee403e8e751cee35bc6d88b7d171e2ee468f4be7946231c45f18be713ea27cc6e98efb15963dfc4bc8977181e3a3c80789ec9eff2f9c4f18a3118e22f8c60b8e8b15d227d44f98dd31df62b2c2028f7f19ea256c5068e5917ce278c5188c7117c6305c7458ae913ea27cc6e98efb159610147bf8cf512ae34844a3895b141a35945f38a3118e22f8c60b8e8b13ea27cc6e98efb1596255c506896f1832287c4f18be3182e3a2c2028f7f12ae148c2238af30c4e248c00981991c722b6462c8e71176a30346098bbb15d2101469089471a2a404467d90131f72287c4fb852f1562392470d8a6b1e1a2cc45554c1398262b1a6b2cc0f1c522b1c6b289e3080a2e0429184471b5e004c56c8b3b15be1a94007852313c6111c2028daf00262b6459d8b8f08b23e14574894715e22c3c4c58d211a3a08046fb8e2319fe32a45a2843f19463fe47034d658cca31944fd8c0d169a3ff468e82b31b5e004c56c90071ac939667478b2f143607f472c89f513e6374c77d8acb03fa286c4f18c7117c6305c574840512ae34844a384471a82189c49180131c722eec56c8bcd18b23e84606900f181e2c1c19c898f180a30ec3528fcf1e2211645ab8ca09cb331944f68c0f1cb236a40098bcd1cae2b848028b5715b63b5c78b874f05362cfc7438edb1da539664ab8d211ffa3472769ca651a1d2b864978ac71e222c4457049ed83fa286c59789e3080a27b45128b511da63c346d4874f14b6011c53485df14ca248c009819919b639645dd8ad9179a395c5e28a711bbe2fb46868d0f0b922cec6128b2c9f9f3f3c752498f931e3c441008b571ec5263e752843f1c46227c68e500f880a286c0fe89e3088e35040cc8e71178a004c62c8bcd15b2248c5dd86271c722cbc7398cdb17be27b45128b51195a3c348018d0d13ae29948078d591bbe3e14602898e9acb30ec3528d649ffb251c100889f1ff939ce5af8a6b1d0d2d0e59c8b431dad38a65878ae91316251c578886b1c5239cc7528df710de1b646fe8ded118a39147cb496f943e278c574840512ae34844a3849d13f639dc606853d1692339c0068cdb1b5236b433282b3158e3ee468e4c1388b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc32a8f6b14863a346e58f3b198e31dc6768b1d1a2228f460a8f9519d13ec65328d391f62049c7f74c3d9ed6344461e8f551e76250c10e8eb11a423efc32a8a03198e33a2690ca43147a3482758cc3d1d613f6e7848ab71d1a372c7ed8e1c9a3b3c247468dcb071a3cea501cf0912ba3c9c6b34d91853636445018bf0990711045a98a49148e1fc43848c831a39359e4a9895503b5306e6948ad918353c6e7848e8d1b963c6a60dc72d18353c6e3348f3a997b290c51e8c771829347668e8de4983736345998c1b1a553dae7b58a43147a31dc60a4f6b9ed63c245218a47147a308c2e38cbd15f23cbc7df8a9f017e1e0c15985f9088e3bd47fd8f1b1e563c9c6268d6718ee1d845554cbd9ed632f46118f6b0b8e3fdc6968d98997b111c7fd4d2d948e3efc54f812b20253dae7b58d2d197a30cc5118f6b1a5a3adc5248a471456289c8078eb1183e342c7e88c431786189c56188711a663f12807cd2d1d62307c7b04cbd9ea63ac460f4f53956e3a347a98e1c9d633e447584fd1948628f47e84c33986632f46cc8fbf1a5a308c4b28f6b161e2c6c784900f156e25745fa8f611ea63a3470e8d0b13c63adc5248a291486291c5138a3d188e369c5cb8f1b0132350c54e8c7707922d6c5558c27194227fc5c54da79ed634b4611897f161e3aaa65ec12b1f7e3cba7e8cc77155530ae4ab8d1f19ea373c0df851d18fd403e696900f183d34b65218a3d18ee305272bca43147a3cda7e2ca231d6e290c51e89e314ca310c7e280130332395c6158d2c9a67288c5b6829b16b6310c66d8f610a0634cc5038d909ed73dac7e88eb71f6d3f467e88ce29eb3307436f86711eb13ede5128a231492291c4f18a6518863a1c0cc8b39178a343465f8149150d3dae5238f6b1f6e3f946114f6b953e3daa7dbcfb7143e3d2c6714fb79f6e3adc5148a43144e28f44f18af3197a004c62c8e571a8610c46d34fb79e363cbc4c18fbf02563ad46728f4b1f6e3fea75bceb7143e387c75b8a231f260b1478d8c491efe04ac7df8f2e9c3f3d2c6714c499f96308a78dca43147a3c6c5218a3d1fee3cdc6114f1b9e6e3fea619ca47153e3ac275bceb71846290c51e8c771829342e1008f0899172d6c6458d0a9d6f290c51e8eb718ee3052777ca43147a3cda7e8ca43147a31dc60a4c3d948628f479b4c4d92aa254c0ed4c1b96e63ad275bcf931d6e306c62682c51ff634445248aa515a230f467a8dcf037e147463f8fd112ee33a2690ceef1a412b5656a8d209e6731347994f5798663d5a61ccc4d0b7230e478d8e7e9a4731346914aab9556348262acc55189124e649c8e1e9baf31346eb49fd989a27f2543cc4d150d378e6268de29bcb31346f24e3b989a38ea70dcc4d1c3537666268dd89c2b313470a4aa1989a2a826e4cd091b9131ce6398c489a3f313461e4abd989a2af260dca47188e290c7408c1a9fa3254c4aa812b1fa2347c776816b13f6076a68fcf071d6a338c5cb8d3b001a2fe45328d389ddb33a46884fd182563fdc7db8eb49e4f251c7934ff7948e3ac41d58a9e9eff2c3c4bf8eaa9f6f25544a98d1119d227ec7db4eb79e1229245238eb71d623efc6238f7f1d623e4c1628ff71f7e1e0c5cf8f2b1e963fea7fbcfbd18453dfe54f8f7f12ca3fdc5218a3d1e6d3fde6718b1b161e25741008bf51fa23fda7bfcd1119ca30fa75bceb71f260b146888a49148e391c6238ff5153e3dfc6728c3e9d6f290c75b4fab989231cc7d58c551fe62a72553caa7153604ac7bdcb171ef53fd67fa8149010a3bb27bfcfbf0f062e7c7a58f2b1ff53e4e7c98f7f143e347c7a58e5d183e3e446cc4e5d9e96308c7bf8ab71492291c7468e1d162a32dc72e8bb90bc634f272ecc471b31347e7c989c11a3e34340068e5d164e3964690800d189e344455b8a491486291c51e812b1e5e339463b8c47183e30fc74689831c3a2c5465b8bb91d562aac5cb842b1e8d39667df8d989eff2adc5218a3d1efe38747468c1f1e6e403e7c88d989eff290c51e8c77182a3d4c6714fa9996e3ea27bccf791771347e5aa8b031a2229245238ce5187e2ee46238d9897731854552812b1ef62a744fbc9a513523b7265bc07d1e113e4e7a58f929ea721ac7844f2580fa3c227c9cf09156e29245238c2312ca3dac7df8f81188e2a7c0958cf51446373c0df851d18fe307c7468e1d162a3e4c4c5895d10d62fd46718ff5144a278c5328f25183e3a345118d1113822fe472e8d39164e2e5c7a98ce89e4b00346868ea1167228147924f9398fe307c7b04c239a12344461f8c231f263d82559c86b1e1131366268f2f15653ade7408c1a9ecb261449f8655191e24646a94ddb8aee32ca791caad1e4532165a98c8495672acc5f34aa392ee2a8a7cfcf9f1ae134665608d18956731345594c798cd231e2562cae51bd133760098bcd1e2d29b65ab8e929b6b2bb40078db497d33e746164db596421e9c6da4e538bb63a4a4e4cdad13922b32528cd1314a235c2809c9831d5525b63dc896ca0232d542f18d0c984b2d8c31e8f2318db18b46b84e559caa31b44f58c2499fb346c67e4fb997623a1460b8e8a9d2324f45f58acb1df631c46f94f259d0e36b2719ca43138228642ed89e319862ed65668bb50c4e38cc6644d3d9e5230645f34e479c8e29146248d3d18e5306e6908c9917ce28f460d4c4986b2) (ReplayFast.packedGroup 6 0x2cbc5028a251e52299478489e31b32286c5978e86940b28146d64f999ec23e6460f8ad511b23ed470a86229f6f3ca47db8f089e53291c7948a9f1e5d32267848f29148e0acc2e38a9f19ca32247968c1f1a163ea46718f3d1ec13c267948a471e12339460f8d1d1e76338c7ed8f1b163a34f2784ca9f1e5d3cee6728c1f1d1a372c79d8f09156e257c68e8fdb1e3634446748df31e52366455e836b185e291c6448f351f7e2a7c38e8b1d0caa28747a18cc5037e30b410e8cc713f6359a56aca4315a92c766cc8b570e3a299450e8b1d165e290c46c8fb51572003420f810b1412399474d8cb095ab2b5479a8f909e53339460f8f291e963d5479d815912863f6c7978fbf0caa36646888e4d11963fec4fd8c4d198e33a2726cd991c9a3d2c6728c1f1e5234746718a191e3634f47ed8b1d1e5e391c4d489a517362804784896112ba366450c8b571e5e3efc1238f4b07e211b46018fb51e66323462f884b19063fea500cba5175228041c9800d123a2f146468c691cc62b643f58c8314793ca66728c1f1e963ca47268f2f1f7e091c7a58f091c663fec7e1895d12c20acc55589a9134a3cbc7238d99165e286c5ed8ba51752107c6728c1f1e9612fc56b8c5119c6072c7a94aab9e66212c62f4f299e523ea46858ce31e7a3d8256bc41f1b322b5c1c98bc50fd6363c01d8db69f87339460f8f609c67339460f8f610176366450d8ce5183e3d2c71989e319c63f0c7a94e4d955639325dacc1f17693b1e4b38ec6976b3d4c6714f3d944a36643988b5714362cbc4f18f3d102228147864f3d944a366479e8a1b148627045da4a05a01a28146d24a3d9b32290c51e8a6d1b22343a7cccf09156e01f47ab4fa99f522ada792cab71e123c9470e8e8d04023e627f2c8cb14d92aae5558c1f1fca3e42555caab17aa20440a08b87187a265c5248a47188e30747df87831b322cbc6888ebb1f7a30aa75dcce91fca338c5128a1916a240340068cbf1f6a2ea45cf8eba955734445218a3d12fa33a46158c7718292f567468dcb187a2adc6cc8b2f1a2229244e38a4717aa27045558973131225f45608ce913c630ac63f8f130a3a2d440df8a271e6a32dc70e8731159a189c0cc8e731f5e38ea555cfbd1556344472d8ce91d1a30f44cb8a49148e311c60e8fbf0f062e6c6cc8a291456338c50c8fc11f6a38b40068ffb1a6a1a145548b991b3230f46718a191492291c6238fc11f6a247456e800d1cc231a43118b51148627045cb888f129e2a746648e511f7e091c55b8abf01e626dc6b98cd316ca2e3c14d8f3315ce38725cccc111a062e643208ba91dea1f4c5c24e519c3629ac7284aa9932e28a4515896d1ac23bd45cc8365170a1f4c5d44aab9d1a30f44cb8a49148e311c60e8fbf0f06366455b8fe519c628645a88aab1e3632dc554854313c638746af8731172e33745664aab948628f463b8aaa9cb73ef46154a279b9e366450c8a25148e311c5978abd06d630bc5248a2b144e27047e08fb5001a188c5e28c8d19b6396c72f87eb1c5a30b469889e31b5a2f448068e1b008e36dc5038f3e9a633efc1238a47188e2af41b58f0914922c747ed8d8903960a6c4ae8961189634c454e4e2d9b3228647da8c8d1ec238cc6418fda987b344461e8e2d16da347460f8fcb1f2138b65248a47188e30747168987132e3efc3c1824719da2af41b58c2f12da35445248a47188e307471689871636265c7df878311820d945d48abf1c1229245238c47183a38b47df878312da36645cb8ed1148631dc51e8c151f213b4660f8d0b1a3a3d4c50d8b570e623c5c5e680131fce3b4479a8ef49c13357c3d081a51c122bec57e8ea70f8637e26a8cd611b6635445c381a512321a145cb8b231f7e23045238c471b322af41b58c2f149229d455f8f711c122bec5828b1f1d4e2a7419c8b59199a307c7c88c7f15a63cd428e80f31fb206fc6b98dcf185a39bc6438c4b08561fac7904b2397522c8c4d18afb16062be45888b13175a33346d18a9d16c2307c7c88c7f1e6a14747ec8cbb037e3cec6e78c2d1fc624e261ecce91f7a30aa790c7d31e4133366cc8d1d1ea6286c4f18f170e6233327a1cd9916ae3d0a6cccd99187a3dac58e8d11182e291c6768fbf1c8e311c0958eef197a3d546118ffb1f023e5479d8cf5183e26046e78f1b1a3a3f6c0df8ce316a614747558b1716122fcc29e8c1b134a26a469e8edd0e12178c5a64c1b8a7a2d4c5248a9d1fe616c45a6cb4d123a3a725a6cb4d183536265248a470882363c6c4841f07e23792777cc3d1dde34847df8c3d156e3dac6f98d11148628f468f8dcf037e147463f8c1f187e3c6c68e8fdb189a33147788e571f023ccc56f8eb1148e311c7238a4919163f047fa85e308da0e4c4d28aa7153d322e5a98b97148e311c7238a4919163f8454f809913ee3de2758cc7715553bbe7778ffa9a3f33b467a8e571a3d34866888d211f7e04ac5238eb1187a3dac6e48fef19e22e1c5018e571ea9280e79d8159153e280c5cb8a47188e391c55b8df31a22305c5248a29144e3fdc6768cf51e96347a7fbcdcf037e147463f8bf3183e34747ed8cc5169a28847fa8d0d001a313c6bd87011a85280e7778ffa9a43339461f4fe19452289c51088bb1fc234326e4cf6b138e2f544e0897713022b046e58dc91d193ac64af8f089fdf3fbc6728c1e9fdf)) (q (ReplayFast.packedGroup 6 0x3c8c52c8f369eaf3f74123899f1336003c2148dc4976b264c7ee8f29127a2fac6388df316823bec5788acb176a3d5c6078b1b17ea2c445878b071dce3884606880b02b6175c7eb8c711be62d044a38f57181e2bc47ee8b1b17ea2c447738ae106d616c408b8a991bd13f5e5f8873d029e31a46528e949eaf31c47ab8ed51f9231c46f98b4115e22ed449e8beb1df62b2c4c98be3182e3f740958f2912a232bc22c89451fae199450f84051a1a003466d8da9142a284c7864fd79fae25ec6f48b7d1e26003448e83071a522b64559880b139a388468a8c0d0a7a366c69580f30dd62cd45998ac31e6e3634533812918812ace570836b1fba19546828bf116560a6c2d88be70cd231e46a98c4b0e9a3192789cfdd02563ed474e8e210a7a34546064f5792a23d5a4f6c98b17e93b567a989a9134a162c2988f4c98d7175c405815b18d63b52661cb2f143e289476a8ccf0c5e2f344088ddd9d8237727abcc7117c6305c7458ac7127a2fac6f98efb15962d045788fdd195e262c5fa8b1516163884606815b1eae330c4f64f5798e237cc5f18c171682363c7ee4bb59fba2c0c5aa8bf51636303a79ac489075e3cda6e1cf291932366451b8c1499a33f744608cd09f67305c7ee812b18fe3eca5c6cfdd025625dc58b8ea8936f3f744608979162221ac6f789b71d5d2a4e5a780f31ae534964fa89f31a4936264fa89f3164927864f089dd1c2d375e4de89bf1bad37064978e8b17622a7a68cc8ed13ea27cc68c49ff8a9e181c79b4aa398fe3f740958c17187e2a8c5f94ceb9fba23046754bff985e373c6168c4b11762ffa7a4c0831ad12f6e5108fe518020a447984ad582b63a52636cb631e4a31b2743cc7117c53c965348f231882312c2bb8c649ec3287c6864dbf9ae22a3c6cb4dbd9b7a28446df49bb9c222eec4dd4a2d85da287469c4c1996a2287453182ed16ce2fb43178ec5059232ca63ecb5d18f93a265ae8e889d232d747484be798322f9a4d7cb5d135d291e60c8be69f732d747dc4e8596ba3a12652cb5d1949374e5ae8dd299e72d7467949d596ba27524f6cb5d13d92e9e5ae8ba6968f2d747444fd796ba3f5a78fcb5d1e3d3c665ae8f18993b32745f34d2596ba349273fce7f17cd30d65ae8c3499732d7465c4e1996ba3862734cb5d1cd1292e5ae8a4a9bab2d746ea4c15982a2f9a592cb5d1649384e5ae8e1298e32d746384c0f96ba303a761cec3168d28a64318cb29ceb29ac2bb8e7499c71adc79c4f4b88b23e12518cc17156f37f477f49c593c6399a5f7cb3117dd376e5348b631bb52fbe3118bef13d327944f48b46938f05846234fcd8446311a552c979154a3c12504c4e31a2d281e4fa8ac195822b2a720cb5d13ea27cc7204c3795d208047a84f89880a3e245eb4f1d9b6a312a570c9a715c129065208be6934f2f9c79489a71e3926b65ae89ad18fe2b8461b4d8f9d162ec45638e0f19f93a863a08ea097a71c2416280bb143e2f4c69d8ce513ba188c48e8e1515b2279c5f84ef79d1a38745638ff11ded30de61b851c99cb287c6728d8f140e28247e68daa99cb140c3268cdb14ed3d4e30a8bdc9db32d747424a7796ba3c7c29184051b5e283c79c4ad18a9e181c79b4eeb9dd62f9a79bcf3717cd26ae7ae8cfc934f18544d389ab15a229dc53e8f4c988727cc610cc211eb93ede62a8a451b31270661f89fd1d1627d44f98bb1156937f64fa89f3156929164d489a314f229145d64ebd9d7a37f2521cc7f09da33a45d74e81927e33f2552c12b154a2f7254fceff1fe327d44f98ff09fbb2a945eecbe714833ca478eccb51e3a311a639cc73148a29046234bf78d26117c3a78a1d1e622f745fb494180fa3d425a1c00d16aa28846864c938d4a2bac6494fed84aa3fb2691cbe7148228fc51b8c151a462b4465a4ed78cca3b5a656c74f143232b276dcb311db5340e4be8b9b1a05282e3328a0b168531e64a08c7897fb25e45fe4f1796ae286c78b4d179a2e3f72760c9671d813afe4d08ebe9d8727a47614c9999322a7c7404c479932311c7404d99953e14ba65acc470a5d3c3650f8f0c96e32dc465a4cd79436335a727ca1f1c9d2bce4f18af297ff2e045ff4c7995d631e2784ca1f1a19404e1d590129ecb149c7b24bbf92862efa798ca1d1e613da61c68f689e1f26147874f1592f23c527facff50c293ed650c8fb4991f24fc6474feb8ce23faa783c97f1e0d3b5650c8ed49df3346c77c4c898cd237ba7aecf5d17612b865508ae11a4528ee5f38a3b14823cda794cbe7147228fc79b49fd92a231fc61f8cae9dcb277c7728bf113ce27f264ccc9917cf2d745f34a499626057c5d04b5d96ba292459f8b371e52322478489e31b32290c4e08fb70e62310c76c8cce9f6f3edc7a98ce5183d2d765248b5d1e523c246cc89c7138a2adc70a873114613ede7db8f4b19c529267db8f2914ca322478489e31b32286c5978a491452291c5168f611e4a3ca45328f0913c6366450d8b2f0e623a1c6214f259e4a2b545ed8e431d0e379411586750c3a0a445668dad10e2107c7a485db13fe370469c8d89097e2a4c0d68b8d1b852b5656a8f3517693d867948a651e12278c6cc8a1b165e2adc3988e8718852ade55b8fb71ec23d5c60f8ab31e253ede7948f091b32286c4e389c512b23edc3988f991b322d445128f2914ca322478489e31436) (q (ReplayFast.packedGroup 6 0x266c0068623123a0c1c52c8b3515ba2e3c6b98a930dd638ec79b8a671d8a31047e9cb9100de35b2735ca13157623b45788f8f1b3a3b545da8ae106d630bc61a851d1fba3a2c5d88ac713162fd458a8b0b1d1e2fcc7358fd318be3e746164fd3957623b44a28acf13263f74794800d0c4624741838a59166a2b747e98d7315262f9c3758e3b00fa3cdc5338c451bdd39ae29e8ce11c1e33f26cecae106d630bc7ee8ad11d162b1c4c58ecf17ea3a1458a8e8e959f2aec4768af11fba2c0c4c58bf49463264c79482670416378a59acabb176a373c570836b1ea626a44d28b3516ca2d845b18c4b174a3cdc5d486eb00ca28c45c78cd3000e38f45678d9d152a27647354a3191da3f74123899f1336003c64a4d6d9ada312a7c7c959157623b45788a1315c20dac61789ad183e3f7477e8eff1bae3b3c60b8c691d0a250461f8b1513162fd24a0cb551e2628645f64abb956e284c4b58abb12822bc4570836b185e30d428e89ad1fba3e3c767898b17ea2c544e08a311e262d3c570836b1fba3b5450c8ed9129e3bc47ce847f18da3cda518ce851f7228c255dc94115e22b841b58c2f186a14747ee8c1717e62c2c4c58bf4956f3a2c5d88ab692d726b460f8e8d1c3a37f477e4a59969e24746468add14b13b3e7ee8b1b16222fd27c7c941176a373c570836b185e3f74123899f13362e3c7e98be71f1e25047ce8fdc9f1f30b42798c4b052e35b27e9cb8f176a373c570836b185e3f74123899f133618f42158c4b1fa630b24a0c9411a7a284c4d68c1f1dee254c5da8dcf1d1a372c570836b185e30d428e8fdd1182079c4c589551a2e370460b8f8f135a307c4a98e8d1b96255468b8dc114263bdc7678ed516aa28944d68c1f12a63a346e589551a2e37044c58a131dee2b841b58c2f186a14747ee896b12e62fd458a89c1165e33a44bd897d1a32370c78489e315753b3e6748ed516aa26b460f89531d1a372c4aa8d171b82305c570836b185e30d428e8fdd0b9a04ac32a89a1133a2eac66c89c11d9e34647898f09001a31a44a78b731d962fcc5858a4c9f1f2b447428b1110d62fd4665896b171e3abc5cf8f8f1e262d646e08ae106d63f7432a89c519b2346450d8ed9129e11fc79b8f5f184a312a4e2c9ad19d13e3e7c78bf29d9731a44a78a2508fe3b2c4e28f369a3326b460f8e8d1b9634644d54941942626b460f8ef712823f72526c3051aed3b666348c011db1284e5da8dcf15c20dac7ee8247133e266c5098b8f0536045c5f38c4b052e35b2509c95914253b663168a5894272d6c5da8ae106d630bc61a851d135a307c7ee8a131db22ec47ae8e8b1316305c61f8ad112ca3b545fa8b0917e61cb429e8e9d001a24746c48ad911da29345f84ed9976a373c570836b1db23fc47408dc518952b464d68ae106d630bc60b8c3f15a23a12740ced9176a2d6c7408ae106d630bc5958a29185a3fc47cd8fdc94a32954529893a94532d9416d8e6f029e264c7948c5f1ae2365c6df8e1b15162a3451489bb08163cda62fc6070a9e3cda740cdfd08b23fc46e78ae106d630bc7ee8bf11b1a04f45958c2d18960c2c59d8e811bd12936570836b185e3f7409e8fd69db3284c5ad8ae106d630bc61a851d1dfe27f460b8ad11db23b5452689bd137e38543118f6118be33f2526ca1315c20dac6178c350a3a27f44b28eff182e3f745268c1714a233f476a8b5b1fd23a7476a89ad123a323456e8a591a3633a2526cbf31612262c5fa4c5f9daa2b841b58c2f186a14744d68e9d19d23fa47d94ad192ca3f7458d8b0f17e93fa64a18ed5176a373c4d489a51ea626b4570836b1fba19544118ce917522e945b08a6b1a3635c42528fe90afe0fc46258be71eae20a46638ef89a37250c68d8937176a26b460f8e8d1b962b841b58c2f1fba195479a8dc302b2331c5688d171e4e30b2528ced516b62b841b58c2f186a14744c98f29143e343448e8c8d1a522b7452889651fba2c244c58bf494a32fcc52c8a5116c2317c4118de494a3247456e8ed5144a294479b8a4d17dd317e59a8b630ca63cdc52a8ace94b3264c7948d7119a62d840798de49a4b20b45be8c949d8731a4316862f1e262cbc5ad89931e522d945958ec294273c4c5978b5b176a373c4c98ae106d63ca45098d25153e3be452c8a131a4a2a7c60b8f1316b62ed4570836b185e3f741238f5f0d4a317c4258c2d11963e64634873d0c5a35f45578ab31ae22f9c76a82011d093e66570836b185e3c5c7f28cfd14320e347424a5998962d9459589cd0c5e31a43168ec39ae2365c6df8e1b16be2a3476182791375273660b8f1315c20dac6178fdd0caa3c5c67e89431ea2138c4bd8c79185a3f9450c8a1d1d0a370c1c681591a9d31e64a1821d198d3d464d68ce89a4b284c4768f1316b62ed46e78993135a307c7468dcb15c20dac7ee8f2917623d747458d251c82305c18981811e2e34647a88b6516c22d8c6258de51e6e31e426989cd1a793d46570836b185e264c7ee8f291ae236fc76a8de51d0a082c1c68f5094272ed46e78ae106d6284c6e28a5918953d467a88be69b8b3f74123899f1336003c3528dc4939b099c6694ab393263ca43178c690c5a35c46df820b1c353c4e41a89031e6d284e570836b185e3f744658fd79f3630b252ccb2b16ca2d6c79489931afa1cf40a782db18d232947378e951b2e) (ReplayFast.packedGroup 6 0x3f7432a8aeb18020a446788b870d6e33f44a184e31a9d2bae570836b185e3f7432a8fe51e2e30b463c8cfc92c730fc5688eb312c62bac7438b970d1e072c61688bb19e213b43eb8bf91776140c62c8ae106d630bc6168dcf1fba3e3412a8c291b7239543458d7a9b57370c0708d791d5e35a45cb8099111e08041c68b8f13fa30b469e8d1916ae1cc478b80bb062631a45e6873d00263b946d54fbb935a3f740958b971d863acc61f4cf194ca34e2521cec315c20dac6178c350a3a299438e8a431a7133e64b98a9f1b7e26b460f8ef719f23d4c5da89f716263f7446080e1130e21ac7574cf99b8633e44d68c1f1dee2a7c5a08937128233c47618f53135a307c77b8c17176a27dc5898ae106d630bc61a851d1fba23040f38ce914ca171c4bc8ae310d6332c7578ceb07222e7c5f98c2d1a722d2c2ed8fba99e333f467489851fba195466c4cf995c62b424b9cf53176a27dc5898b1b1fba2bc45748bf49ea301c46594ec384460bb479b4dbf9ea62ed44fb8fdd1b7e2c6c5898ec31b7e3d445d88e8b15a22bbc5d88e8b182e3d4c5da89f7162625cc4d68c1f1d1a2b841b58c2f186a14747ee88c112a225745718e8715d2314c7578e1d11da0ffc7898d3d029e072c67c8cf119d13b0e7618af112953b0e49b8f511ea62ed44fb8b1315c20dac6178c350a3a26b44768941153e27045528ce899e333ac5f94f519ea62ed44fb8b13163625cc7ee88c1143a286c6e180e11d5e25741c68bf515e234626dfcae106d630bc61a8fdd181e3a146628fb9182e2a7c6df8c0d1ea2305c54f8af11ea62ed44fb8fdd162e24ba7a8ce8f14362d2c6058cfd16d23b9c54f8dcf15c20dac6178fdd12a232bc4fd8dfd190230b2497c98b12972ba45fa4dbf982e2a7c5788f53176a27dc7ee8b0d13162ba45fa4f3590161d3c74a4bb5976a3cd457488ec98eb2d6c08b8d709e6b2ed44c989ad183e3ca479a8c751b862ba45718e871dee045c5b28b5b1b7e2ed44a58ae9128224bc570836b185e30d428e8dc11e6a31a47a88fb319e136fe3168d711b7e19c46f14cf1935a33a263acbb515d224bc5da894b15c20dac6178c350a3a26b460f89411b82305c5f98c751fba04ac4c18cf098eb270463a8ae31d0e3bdc08b8ec298eb3cd47a8cbb5129625046e089ad183e3f7432a895d15c6258c77b8f171ea234644bd8c749e2726b460f8f1f1eb925064d68c1f1d1a372c4a04f35976a2be44d68ae106d630bc61a851d1fba04ac5cb8f351e26370c6cb89c0925f2ed457c89ad15c20dac6178c350a3a3f74095892f1426270455d8b971e6a365c6e14abb95763a1c5da4d9793063aaa4a0c9551a2d284e7898bb515763a1a5f2cbe515952aee55d8a13169e2ed457789931e522d944a08d711b7e365c12887c51bc609e44f58a8d1b2524be5da8ae911d92aee4978aba93772eec70889bb13d611546ca4abb894a2aec5098b4f176a2bbc4d68d8919d22eba497c007176a24bc5748f189b13001c61385d71b1924be3168c6915762ed4570836b185e30d428e89ad183e24bc6e088ed182e36245f18e911eba3b3c4d68c1f0c5a24bc4768d891eba3a446e08007191a31a455d8b4f176a2be4570836b185e30d428e8fdd02563b547b08d19139a25ec4e0816b1d513b3e6628ecf139a2702767caf915492aee5da89ad183e2aec5718ef692832d945098b4f1b2e3c8c3758f3695772ba45da4a13976a284c743c94b135a307c7468dcb15c20dac4aa8ae915d6345c6258dc11b9e3a1c60b4a13976a284c57488ec9427045c5da8ae312d52ed6570836b185e30d47ee8bb51b9e284c55d88ed12823b3c6348ed914622f9c7ab8c4b1b3a13cc6168f9d1a563b9a6cecae106d62ed46e78ed91d9e31a45188be7157623b45098af1128236747c78f571896264c794862f1522386c5468b610c5a2eec7088e6b1e262b3c6cb82790dd627ac6aa8f369a5730dc6624f8f9db23b3c6348a3117ce0c4c653862f15763e3c50988ed15e225046ce83471cd6056c7898acf176a373c4c98ae106d63f741238f29133e266c6cd8d2b0fe60ddc54782790dd62ccc70d8d271e6e2a3454589bb196634946254ed99d9e0c4c653862f15763e3c50988ed15e225046ce83471cd6056c7898acf176a373c4c98ae106d63f741238f29133e266c76c8abb1cd6284c4768af1128236740ad8f13159e2ed4570836b185e3f747e98c691fae3a527e9c9a51ea626a47c78a13157623b457889411b3a23ac5d48ba516c23f4c5088e6b1e262b3c5da8dcf15c20dac7ee8247133e266c3168eb91ae22e442bf8b8f1ad93f4e7c78a13157623b457889411b3a23ac7358f13165e2b3c4c98f2917da18bc6348ec11bc62d7c5b08a6b1d8a0d4c70b4ed99db22e3c6cd81e50dd603cc79b8e1b14ce3b147e98cb29d9f2aec7358a1311da2bc44a08d9d02b63c4c5678bb515c20dac6178fdd1d2a3f5e22f8fd69b3b2b841b58c2f186a14747ee8d9d15c20dac6178c351fba3b3c6628c0d161627b26cecee7158e3314745898b182e2fd45838bf2928339ac5678abb1daa28644a08c69001a3432735c9ad1cd630fc60b8a13157623b45788f8f1b3a3b545678ae106d630bc61a851d1fba262c5fa8b0917e614f452c8abb11da2b841b58c2f1fba2ed462f8f271859296674e8acf176a373c4c98ae106d63f741238f29133e)))) (q (q (ReplayFast.packedGroup 6 0x331a655cf53135a254c7cd89411b82305c5f18c711b9e2ed44fb8ae106d63f74123812b133e266c65589931ea626b467989531f3625046e08c1717c631c46e7897319b22d4c5da89f715c20dac6178c350a3a3ca45c78fd51ea626b44a98f9b1282370466c8bb513ee3f740958fb9119630fc58b8f0519d13ee64c989ad12a63e6c4a08dc119b225cc5da8fdd02562f747dc89a10e7a31a45fc8dc7187e2ee44c08eb31b862e5c5108bf493433ee45c78f53135a254c7cd89411b82305c5f18c711b9e25cc66c8b53176a27dc570836b185e30d428e8fdd0b9a26844ce8ba317e2312c5b784831a4e00fc5f98d77121a33a27eacc2d0b1211bc00f83fd1a7a349c6258b2b1faa270450c8c6b161a2fcc01f8d8d05b6309c5e28fb5197e3792635cf53135a254c7cd89411b82305c4b98cd916a62ed44fb8ae106d630bc61a851d1fba0c542e689a1133a266c6bc8b9f1a76247456c8d8d16de00fc5f98d77121a33a2655cc95189632ac4a98f9b1282370460b8be318e225cc66c8b5315c20dac6178a191bde2a046164cab987e2c5c7828ce895032b8c4658a811fc937be4d689531f3625046e08fdd0caa31e46744fd59ea62ed44fb8fdd02563f52782c97b1e09371e4b98a1915c629b27dccb8f1ea626b467989531f3625046e08c1717c631c46e7897319b22d4c5da89f715c20dac6178c350a3a2c5c58689c117e628645718a6d18d21cf45d18bf1189600fc2418d269f3733cc4978af91fba2ad47cd8fb8956b24f45f58dd315693ee6570836b185e373c6168cd919e63d4c4d68ae106d630bc61a851d176a27dc4978b1713822b8c4b98a191fca30041e4862f175e232c57c893f1fba37a45be865519d23bc46f38c4b0fba360a5fac97317ba264c7fa812719e124be578892f1fb933666798f53176a27dc7ee896b163233645788ae513162fd266cccf312d626b44a989411b823f7432a8ce912f63362526cdc1182e3d4c5da89f7163225cc570836b185e30d428e89ad1fba17344d0899d16922d445f98c3f0ece2932679cf53176a27dc4c588ed15e23f745748bf5162e33cc7108c711b9e3ee44b98b53135a2b841b58c2f13f630b46408ac899e733cc7458bb113263d4c5da89f7131623b45788fdd15d22fd4586893f1bd23ee44ac8dc708b225cc5a98ae106d630bc79486d913f637bc3348d3d195630b454c8c71165631ac6064cf39ea62ed44fb898b11da2bc47ee8ae917ea2c3458b89591f72371c4b98ae106d630bc61a851d135a305c61f8be317e631c429e8cf29b8f23b457889731ea62ed44fb8ae106d630bc61a851d1fba375c77f8c69182e262c5748bf5162e2c344fe8bf31432371a7dcc8ed135a307c7ee8fb917f62a7c7a98bb513ee2c644768af11fba2b944c58bf4953f23b457889731ea62ed44fb8ae106d630bc61a851d135a3f747738ac718e23a2c4c58ae9182e2fd458b8b0d187e2fcc29e8cf297f72fec77e4cf391da3f744b98ae106d630bc794899313f633cc6164fb991da2db44d68fdd19d2363a6f2c46d1bc925ce570836b185e25cc7dc8e85182e2a7c5748dbe9fab26047ea4dbf95c20dac6178f5312e63ee47428c17153e303c6e78c35198a36fc5da89f71fe22c0c58b8b19161a3a3c7738c0d12a232bc6fe84591016056c69b8c690e7a37146258b2b1a092b8e0b080251e6d3fc6570836b185e25cc7428c171f722a7c5788fdd13162fd24b1cf53176a27dc7ee8315133a266c1c8888f1ad525ce7a98bb513ee26b460f8e8d15c20dac6178fdd062a23044ce899b162625cc6f98c7112c625cc5d88e8b135a3fc44bc8ce89fe325cc5d88e8b1ea62ed44fb8b13135a3f740958ff1172e3b0c7558c3e9fe336fc4b98ff11a7a37cc6388f53176a27dc5898b1b135a307c7468ae106d630bc7ee88c103ce2b8c4b98bb11d163d4c5da89f7162636fc4d68fdd062a04ac4ce899b199636fc4b98ff11a7a37cc6388bb11d163d4c5da89f7162626b4570836b185e3f7418a899d133636ac6df89731fe234f46f98c711ea62ed44fb8b1315c20dac7ee88c117021c2445d8ad112ba3abc5cf8cf109da1f5c7898c5911da04f46bf8aed05062ffc79b4dab985a1a3c2378c3f1ad22d5c5cf8dab0e3a33c2665cd7919962e7c7f88d3d16ae36ac38e8cf099973aac61f4ae39c3a2b8c5fa8af111da3c4c276886b19960e447578c2d173e22ec67849639b8603844c38d791d5e2e5c447886b185a38744ae8ad09b570a442768c0117da3c4a568c97317623a2c7a98bb513ee2c4c58d8dbf1fba2fd45688af11fca23b4789862e9fe337cc6388dcf17623a2c7a98bb513ee2c4c4d68c1f1d1a2b841b58c2f1fba0c54460899d13360ffc6bc8d69172e2e3c2c480830f4e30b470e8c4b1fe225fc61f8fe51196049c12a8cf89fe308047574cf998020f246c14973935a25cc54f8cf912f233a267cccf912e62d047f88f53176a27dc5898dbf15c20dac6178c350a3a3f7418a88c1133a266c6d589a9134a3d4c4b182011a7a40247a98bb513ee2c4c4b98a9f1f7633e41c68d190d6e36fc678829118023c5c4ae8ad092c73d4c5da89f716263f744608eaf1ea62ed44fb83ff1a7a2e7c67c897316822a7c5898dbf15c20dac61789ad1fba04ac4b18f53176a27dc1ff8d3d173e23b45a089371282290c7618f53176a27dc1ff8d3d173e) (q (ReplayFast.packedGroup 6 0x1e0c7ee4bb5848e3f727a9c3df1fb9348e4608fdc964304ac7ee4c9383ce3f724f3c6551fb927964f289e71b1535f67458ab71762272467e4f6196a63d824efc9df13ca35f24efccdb164a27764ee89df1b513c066e78c4b1e022c846494ba594f229fc5d48ba497b339fc64e8a39196929267ee88c1183a2a745248ba8963f107c6db4a7d94ea29f45d64f459fba1e0c7a24c7394ca171c69c4f599c763d627d5ce3b1f55253671d894c938738ec4e14f5b9eb631ca7ecce3b1fb13fce71d8ff29f8338ec7e04bad9c762eb254dca9b18e52e965d28c729c0738ec7014e799c7639e24c8ce3b132138be71d8e2e983b38ec60e4e059c763812715ce3b1c553b7676e8c72953b38ec54e4fa580fa3e927b6c55f163e3db2750cea1083e2f6276fcc731dbe348c63b8aa09957111c6674dc39fba3bc46258ae106d531ce71d861518e538ee4ac8e3b1b8632ac7a98bb513ee2b841b58c2f186a14744d68ac117ba3b0c6798cfd125e2c5c58c8c3f13fa3a2c56386651f1124be560892f11d933ce71d8dc317ba3b0c56088ed1ea62ed44fb89ad19e62ec25eecac111da2f744c989731c76370c7fa8a2119563d4c5da89f7135a25045608bdd132625cc71d8dc31fea288479b8ac117ba264c4b98e3b1b863fd4510840513c6171c6d68d0119e13cde6eb8bf90b8e33c24a0ccfd17623a2c4978b03162e30fc4b5cbed17663ed2560c953158225ac4a08f37132626b44a9896b128237045608bdd12e638ec6e18ff514421adc720829119e226744b98e3b1b8628845ee89931fea0a446788dc11ea62ed44fb89ad162e3eec4bb8ce8933b3b0c61f4f3797ce3cdc72082909e6f264c6e08c1717c631c45ee89731c76370c7fa8a2115c20dac61789ad1e6e30b44ce8c3f1d86171c6784f3797ba264c4b98e3b1b863fd451083d719e21a4c3ad8f369c83264c4d68c1f12a625ac4a08bdd12e638ec6e18ff5144232347208d0d1a76293477e496b9ea62ed44fb896b156a2b045ee899312e638ec6e18ff5144226b4570836b185e34ec006862318d22ebc4cd8bdd132625cc71d8dc31fea288469d8623175e00345fc8ab515823d4c5da89f715c20dac6178c350a3a26b47ee812b0d6e2f4c6788c2d1d8627047068ce893372f9c4cd8bdd132625cc71d8dc31fea288469d891d15b22d4c6e78f53176a27dc570836b1fba091c1628ba31e39266e616899d187e3b0c78b496b92d62c64497499d9ea62ed44fb8b171fba0c544ce899b0d1e16246b54e3b9ea62ed44fb8ae106d630bc61a851d135a3f740958e3b13063df45dc8e3b1ea62ed44fb8ae106d630bc61a851d135a3f740958f7b187e270474588ed0cca2b1c58c892e9efb3df469e89a912e62ee450f88ed134a34ec0068cdb1fcd260e4e08b171306026475949a5934a3d4c5da89f7163224ba4d2ce3b1ea62ed44fb89ad158e33ce6798e8a959b0acc56649a992e63d4c4d489a507263d325dcce3b1956264c7a98bb513ee26b45ee8cfd17623a2c61f8b17177138ee4b98a1916a23df469e8f531352269471d8f4912e628640068cdb133e1cc47f3499f923a2b64006897314322d4465589931ea62ed44fb8ae106d630bc7ee82471e52267c4cd8cfd158237cc476880b174e31c48038dcf185a2a6462583fd15da325271dc97314322d447be8d3d1956264c7a98bb513ee26b460f8e8d15c20dac6178f291c763df469e8f53176a27dc570836b185e0acc4b189e312e628645a88a2503fa3ce46618edb0e9e3cda4b1c96b1632258c6bc897314322d4457185db176e2bca6bccc2d1d2138ee67e8df31c3a31c458c8963185a2b8c5608ba717da003471d83129e933ed465f8f4d88da3d3271dc97314322d444c98f291f6a32fc2368e3a95832b0465589ad183e27d44d54ac195c20dac6178c350a3a32ac67e8c43135a307c7468dcb15813df6655897313263d4c5da89f7135a307c7468ae106d630bc7ee87831e523df47a485431af227547a98bb51efa35e45ca8e8f17c631c46e78dc7135a2b841b58c2f186a14744e0866511da25cc5a9854313ee3f743c182471592265c4b68db512fa321c6258d5f0bf22e5c4478b71185927564b58e1d1dce2b1c67e8c711d1630fc674899713aa25f47ff8c2c972b25cc6e38a1f16a6150c5da8f531efa2e545cd8fdd0f061cc45f08dc70e6225cc50f8bb51ea63df44fb8ae106d630bc7ee8315133a2f8c6388a8119be2e5c4478f17185a2f340098af297c3302c4f1899712fa2f845978973144a2ed43178c69179a003414c8fb5197e35645458ddc97c32f846af4dc7995626b467e8bb11d1633a46558cfd1be631c46e78bb11d1625cc5a98543176a3d4c7be89f7135a2b841b58c2f1fba1e0c123897d132e25b46af8c87172e223c04c8c2d187e11f44658dc716e218bc6258f131b6a23b2540c9731432373c5a98f53176a27dc570836b185e16243d38c2d1502312a6bccf53176a27dc7ee8315133a266c58b80991af133ce4978b17187d3d267a98bb513ee3f7418a899d13362c647a44cab99562be45778f53135a33cc4a98f9b1282370460b8be318e225cc66c8b53176a27dc570836b185e30d428e8fdd062a04ac4ce899b19d237bc7828c2d13822b8c4658a191fca31a439e800d1afa3ed45c78b9f1ad132ae4d689531f3625046e08fdd0caa32ac67489191286) (ReplayFast.packedGroup 6 0x5646634ba583561d4c5d24be99d1a38744358fa69e072fa47814bb59e062ed47804dc39b86373a63cc9e718f13aae5908eaa9fbb3e947ee49959642265278acd231e29363e6c78fdc986f30dc7ee4f5994763d627b9cf731fb927de4fb8db29ef72c847bd49fb93f63f7263eca3b18f93eae51d8faa935f28ec4d750139642404a73dce7b1fb93fd651d8ff49ecb3d947ee4f679a463d9a652ca3b194925b64fb896c9e5727dc7954bfd9a462ff2706cb211c193c9e7938fdc974f28ec5d34bbf93ce2efa6f3cdcf13ce379a4a6c94d1fb92da65b48fdc9c1f383c7ee4c819b9e32047ee4bab96422eaa6a3cd471fb93e767ce8fdc9fb328ec7ec4ff394763fca7e0ca3b1f813f7e7ef8fdc9ed33da47ee4f5f9ebe3f72561ca3b15853e9e6918fa69eeb3dd47ee496792ce297c090824b12693c3e5908f0e9e0f2c847834bad94762eb268acb211a2937a66f48fdc9de33bc47ee4c4b9896373a5d0cd23174134be6918d2e9bc728ec6f14e1b9476386a70cca3b1c3139a651d8e68949728ec5254c87990e373a616cc2d1e05307651d8c1c9bf337e47ee4a9d94762a72663c9e7198d340e4fb8d029ea73d4c4c64eb596423ad2757cd231d5d367e4f38d9e99272c847554ea79a463a9a6b7cc931add35864fb8d609abf27dc6af4d5393ce354a6a7c9e71a9d35264f38d489c7728ec71d8b5d0e85292651d8fdd173a292453e80231ed925be760896e94c728ec52d8a63158530464fb8d5f137230426edc6071bb5374e6628e20956b39ec7ee4dcf9b9e3c0e7818ab51ba631c45b58cfd13c63b9c3328e4f181e330c4ad8e88998725e47108b2f1436330c313892300263b1c56c8bcd19aa1d3c0ad89d7181a37dc5839003159a270a4adcb211e0631c44ad8fdd14763b9c7488ab508b2374c5b58cfd080a3c0c7278c0f0cca278c5208c3717ce0acc6d7862700262b6459d829b149223ac7a0495b9a2a30324e1ca3b1a46311c77589c304023aba661cab51ba62dac67e8ee70cca278c6d484051d11393e55a8dd316d633f47738e89141728ec50f866513c610145058e4f1b523c343a086271ce6296c5614ee796423f747488dd316d633f46388947156a2bc44998f031dce2b947ce8e89131610146618e9118e23b9c744895b1e0638a46918f0312f23a4455a8dd316d633f46388ee71d12101457289e3128e2cbc50d81fd1b52248c7398f6f147626dc5d64f6f9ede400c5f18b37182e335c788815b18dd3dbe51d8fdd1a46278c50d840503fa36a466d8503165e39cc3138ee716222b0c65a8be3182e3c4461b8f6f1d5e39fc5c88b9f05662c7a714ce291c41330e6078a25143e330c7108d15162a2b144ca8c0d001e2e5c5a4853d15c22644673836b1d7e38040068fa5160a336c7928e771939330e51d8a1f13c62cbc0fe8b5119861d3c4e98da90c4e248c76d900319712dae7488c7116d638844b58a0f1d2125ae607896b191224f45f34b6b92d62d5c748896b16d628545078c0e96d73f745b58b2f1d22262c7448f0312f6251c57889691bf225d46d28a0f1d2136966078a25143214f48068da4941f39ec7ee4b6b98e23c0c6068b6b1fba3a444a38c7113162bc4781897b181a25ac50789691bf209844ba8ab510162cbc7448459144a2864806873d1a0a2bbc6f44b6b981e0e3467549699fba279c51d8e91156a25ac4058b2f1d121164781897b128e25a44b38ae9191237a473d8919181e35245128a1916d6104c5ec8a19144a2cbc532900d1c2e00343178d3b1d2623641118eea97b32f64686800d0c460c1c6348e6720063a4c5288cb897b327dc51d8b9f1ac231546cc8fc11cfd25ae7ee8f031d2231c45b48ee6941f3c0c50a8c0f071a33aa50ac9e71fba27dc7488ab510163a2422c83530282285450789471e0625ec578898b15d232245608ef11bd224641308d491bf2104c4b58a3b156a202c0a08a1517b20d4c0a08c851e162b841b54bd997b232747fa8e43145925ae4b58a3b13ee36c45cf8fc11ac22cf26d8c9f714763074686800d0c4624746348ad91d2636c45cb8ec51eee2eb46cc89a31cfe3a845d4496b98aa30446b08b97173e25aa566ca3b0cca0acc5978a1b16ae2b34667862712461d3c70b8a6919713c0e6388fc896373f7458d89871e052cf66cc8e7e9b632cf46d84df7966e37da5d2ca3b174a26b465a4fb7964234526cccd9914fe3eda5f5ce2f0c0a35d2727c6651c9d3ede51d8c551f6e2ea460e4e9191da3a4249ec93d17d62a1c77d8acb16a62d047ee89e7164225245f5893d001a24741838b2515b223b465f8ae918e23c9c6f98cfd130237a47788b7d123235245b58b471f9211647a58bbf1a2a3194606853d1c9636840858c63097e072c72a4b41997e3f744a48b4115d22e341308de8950f31c46f94b8d93ce3f745908a3b13ee25146388df319fa2604578898b1bf22ba46f489191a922d1c7e48d15082600e46068b8d0a7a3a745cf8d611f5532fe51d8b530cca278c50f8acd03322f147848cbf08da3ca45434a9b94762a7454d8a3b153a26c45ee8f5a95372a6c53c8cb49c8728741768a69165e0a442768c011d262cdc59e8e43119e32ca644cfdd127e227c5748c8897bb29fc65a4be997d23f72560c9fb1fb935165b186071a8926b660e89ef94fa2ea24f8c9f113de384a647cfdd1be63b9c6478cfc93ef))) (q (ReplayFast.packedGroup 6 0x2adc61a851d1a522b8461788ed194a26fc4de8c350a3a2c0c652897715462e7c7d58aad1f812c0e70a8b03029e3bc44ca8c4b15f22c5463f8f27183e30b477e813d17453aae7938af91d5534a663f8ce8954730bc55b88ed16ea30d428e89fb160630b4551853d1d3a14f450583471e5224746948623001a376c7348eff8dd601946cd4b0396062652505ca9d1481329655b8c2f186a14746fe8ca5173e3eac63f8ce912fa2ab47e04ca594323ed4006862318d23e1c7948ca5153a29027e0ca411f822f9a6c7c00d1f69314e4b7862e9bfb30bc55b8c350a3a31fc61f4a6196a22982617cc2f15c32b841b54c1990d63e9a6d7c9e31b5d3bde56e80129b973a346e5895313ea2b1c4bd882918323bda806ca2513c63c24806800c93d33c7c3118d0c9aa7254c7468dcb1aa527c64f889e113d238526a9c9f502b2250c2c18d529a9f138c6a74ef79fba3bda4a8c1ab1ee52f8e5f18c16955b265c2a18d5e9ea32ab47a84ac79d1a387456389511bfa314a644c16b1d6924ce3a98ba096a7366460a4a559d26295474b4dd9937a26fc6ec4d8b962221ac6974b299b962ca463f851d15c20dac6178c349653307c74649d993ca37546ec89d91652362a67cc8110bbe33e25d8c8cb1fca317662e8d8499f333e47494e8ba00639a260bcc17156f2adc74588ed17622d4c4998c8919f924ce4998d8f156e282c77f4b539dfe2adc47689331b1e2d4c657845915823bc4570836b185e3a3c6258c2d165604f46c6873d029e313c7088bbb180a39fc64e8d990eb63c8a6c7cab711da363c7458ac7195e2adc4768aa11b323ce47458fdd158d3ce679c85231e0630bc570836a95433a2c5638fdd12ae2a841b58c2f1d162b1c6578ab711da39fc77c8caf126624fc7d58eff156e2a74498842b0a4602ec6724ef998aa3ce42918f02927f2adc77f8933143e32bc49f8d991df23a2c5638b1901062b9277ccef913c6171c4e44ef99266287c51286271246066477c8bc519c234343a08b391d82298c4f18e169e732adc77f84051266287c7458ac71e72189c0cc8bc51df2338468687411e193ce64768f3919c60f5c61c8c311e053be6491893311b23be451f8eea927f3a2c563893f1fba39fa49fc95715420dac49f8c2f1dfe24cc55b88ed1262148c05d8ce506be2e3c5da4f0d9672298c78649319d162b1c55b88ed1f3a30b249fccaf1266262646c8fc118a932be7458bb1195e33f44c48ab711da24fc570836b185e24cc57889311316265c6638e0f185a2b1c5a98c811cf23af2657c9e31266287c570836b185e289455b88ed1d162544657840514162b1c7ce8fdd185a148c50686271246004c76d8e39177631646ad8c051939356e7788c4a9adf11b41c98e1a95cb2adc4768ae500fa35ba499c933185e2b841b549339266356c7458bb1156e23b46e68ac71f3a30b422f8e0f19fa286c4f18ffd1246004c4d78bcd166e2fb40128c149b9b24cc6ad8dcd1d162ec46ad8fe719fa2adc4ab893315420dac4768c0b1cf63a126e6ce7f1b9a3bfa499cd5b1d162ec455b88ed1266333c55b88ed1f0a2adc4768c351d162ec45b48d5b156e117c49987f116da286c6be8cab0e9e31da655c9e3143632ac59b8c7c96d333f45b48f65198a3f227c2cf9d1859333e563880b1fce33f449f8ccf1dfe11645748f851bd21cf40a78ae1001e313c7088bbb06d630146254ccf985a2adc56088ec9fcf2adc4058b57165e0acc50d89e31fce333c31389230026275c7638ad91bee400c56649af9436117c5979003135d24ce5f38d5b1dfe37365978dcd156e23b44998e8b176232247ee8cfd158e2e2450d840513c63b8c5ab8da91dae189c4918e73167e400c5614c7d965e248c8018c7c9d1f2b047788c2d0fba312a605cc0b156e23b45ab8ac1190230b26adcd5b1d1e2e2c5c78d5b156e23b45748e8b16fa2adc4768ae917162adc4768f271de230b43ee8c4b15c20daa5becac7162a35bc03e8be69d1f3a3c7428be7156e30dc4764b8b956e2e2c61689fb11d92e2e77f8b8b1ab6111c55b8523080a23b457489451d1637a45be8a0d00262b6462c8b3b139e36045638a531fba3baa5c5ce8b176233f46ad8ab711da32245f34d5b956e23b477f8ae91d162ec46ad8f27185a2e2c55b88ed1dfe2ba461a8a17198a38847938c2d1ab625147458bb1027a1c247a5873d029e336c6278e11177629dc6028cfd130a3bc46f48d4718962df458b836b1b0627fc76f4b8b958e383c67e8ef1080a148c4f18a0d1716189c4918e39177630146258ae106d5285e77f8d5b156e23b47458bb1142e33f478889fb18593c464f18ab7080a148c5068b8b0c4e248c0098e3917762b646028f4b1e223d7c6258ae106d5285e55b8e7b11d9356e55b88ed0fe22b046164985930a26046ad4b31966229a450b4daf8bf209c46d74b13946e32627a2c97d1e89356e7428e8e94eb366462a8e7f153a3f7c5d64d5d9aba29d46ad4b17962e2c4c6e94b4396a228845328b431fd636ec3178a57129d27d64d589f513e62f925f7cb6317dd331e55b8ac111d935f67458bb119fa278c6be4aa5961e2a927f5c3af14ca34e46dd8529114e3fac70d4b4397f22d0a60cc93f101e354a530ca2105da29847c3862f18d2300477c800d05223a8c6dd8a951832386a77cc149010a386a7aecc1f19d23d744d58ef91286) (q (ReplayFast.packedGroup 6 0x24cc4f74f1796c23c5c3178c69179a3b043168c75189625445d68b5f1cf9255e4ab8b610e623c5c6348bcd18b61cf400989dc9a5f2a7453c8d2f172e3f344e38ae89a5f2a745638a1b1a5e31547578c01052231ca757cac71e2e2d844ab8d409a5f286c6978b6116ae1cc478b8c69179a316c39e801313b934be4c38b1110d634bc6b88eae93bb27747708dd492af21ac4ab49ef835627ba4abc95712f22c447d38d2f1eea3f746838e2b0a69254e652895298432ca4681851d19fa30846218a0692a72a8c5948d0317c6331428e8c7f183e254c1c68d9e9287250c4bc8ab5071a353c68b4ca5994a282c67581fd14362d645208a451b522fb452a89031c7533ae681851d18fe30fa6d4c1fd1436278c4df89bd0c5e2f3470a8013080a36a2652cca514153a365518e851d1a2ad467e4dd79a06147463f8c1f1bae26ac1c68c6919d62b545f94ca5954632946ec8c5d1859376656088ec98bb340c28e8c5d16b237643d78b591e623e7c2d88a41148a3cd47c14f318f5e117c5ac88ed1a063cc44768ddb182a3a145208a451c322fdc6cc8b551a06147463f8c1f174a2fa2798c62f054213b42528e951e62056c4ed8d8509e610ac625800f191e2ff46624dd99bae37646348d451982292c5228a4098bb31fc6744f839c32053c2528f829e6b117c79a828318b92ff6681851d17e62ff478a8b63174a39fa70ec96d190d3e0e40584591f052ba662a8c2d132e1a144c38c111abe35c60d58edc96c7366460a8b631ae210ac61b8e7e9d1b25e4681851d18fe307c7468ae91c3a362c4a289b71db92d5655a8cfc994b340c28e8c7f187d3e0e5ad85b10f5e3e0a7cfca6916c62d6c2d886071f3d2a8e4d38a0b15462ca46528d4116aa3a2c5128d15143e2c545cb8f9d1ec2277c0068bef185a2fe460a83ab1ae93e765948d41162a2e5c5aa8a1f16c23e745d58c2d1a2e370c5b284f31ae2001c6468d0c9a2b2ca46528d4116aa3a2c681851d1a2a2ca46528d411d162e044bb8eb51a0614744c08c7f183e254a75acb61165235044bb8b8116aa2dd4681851d18fe307c4a989431d6a2efc6f38c871a7628847ae85b1172e334c778862d094a312c6278b6516563fb426e89ba9ebb3d7462a8d99148a2c4c60a4d3b9652307c4a98d41177e2e5c5aa8a251a76003448e8bef17f22b7460a8ae1191134566168d1517e631fc74e8c1f141226aa58aca1f162a3aac5b089df185932266698f5d1b313ad65aa8e9d1f653e7e2bb8f9e92ef2ca44bb89651a06147463f8c1f12a6250c6498eb519122bd457c8d171bd238bc13089191bf600e46a44e9d9e3e14f43118e9c9a83340c28e8c7f19d13e767ce8bab1a2d35d66398d9893032604681851d18fe307c6a98d751c5e1812644c97719113aae4bb8eab1912345a4efcb551ec20b142d8800d123a2b644ef4b15962a2652745ce8b141525be4f18b2f0bb6111c52a862f062630045e6896f1c620f240098d431d323502745cca5158e3a2c7f98a409d172d5450c8b2f1a0614744f48c211d162e5c4fa8cfd176629ac5b04e8b9652340c28e8b55143227a46108b2f1d161ebc48181ad185a30548018d991e8a33f2745cb291a0614745aa8a1913d230845978e8b185e30d428e8b55143227a46108a2517622d845ef8cfd18fe28d2745cc2d200633f47a28e8b146e28fc5a18b5294d7278c4f48f291fba2f9c784900d056600343118bc5008e29ac66d8e5f0fd636dc7e38e1a93eb2ca4681851d143231fc51a8a0916c22ec46164bb39e2e2ecc7b04e8b93c62d545128e8b16aa28945f78f089d173a2c784495392a627d27aecf5d156d3ece7d98ab695c32b847d84e85985e3a1460b4f679ece2ada6f3cae11bcd25564aa8ec898972b846254d03985e30d261fcc3f156d321e5708c86985b30bc6164d1792aa254c68b4bf397e6305a674cce9156d3d166178c350a3a31fc55b8ae10d0a265c674897d1e8a340c6af8c87148226442fc8c1d1c0a2ea41988be71e1240343e98bc5008e1fac6db5003985e30d428e8c7f14132adc4a9895519d231e45608d16946b160c6cfcab712a62554674897b12862ca46cf8a3514112f7e59785db13c6111c5ef8e930c5e0c4c600896f1bb6400c71883c91a86386474cc7c71d312b1e6178ab7186a147463f8c3e94ff31545228c989dd73bac73f8a3f196929e653c8a7f1eb53a2e0068e8b0c452d866178c350a3a2d845634bef94d22fba5d8c7af165e2d545128fe50b62232c3178c6918b62ec439e800d13b240444f08a5b14d637f45348a5b11962d5c70c816119f137f63178fe502c21ebc7758c47175a3f7c54e4b6198fe307a652cca515462d846528dfd1546282c5cb8ab7185e2b845aa88ed186a14747948c7f19d227ec6168e6f185e23b45aa8b75186a14746ed8e6909e6370a737c4a51cde13cc6e14e6f9ae22d947788c4a96c32d845aa8dd91cde334c4764b61953a2902669cae1185e2e5c7788c4b16ca35c427989fb185934a66178ab7186a14746944a45983a29fc5228ba89cd33864734862d1ae2334c5b084d31c3539a655b8ddb1c320a0c5aa8c4f1cd2361400389cb1c7a3ecc29e8efe98eb2d9463a4e699ae2334c5b08b631c36134c7344aa394163fcc5204dfd994a2e5c6fe8a1916a22fb46348d8f14163fcc5204b0388be03f423e8d4292df177c4b74ca5985e) (ReplayFast.packedGroup 6 0x12b235045248a371a522f8c5058b751a0614747068e85185a2884532812714823fd47948d3905223ecc6468b491a193ca679486930eb638ea51bca3717c6282c7bd8a7e946f2f8c5058a37182a3dec6cc4be397c62924681851d18fe33a2524ca0b149229025f1cbe31a06147463f8ce897c7340c5f18e851416340c28e8c7f187e2b045518f29173e2d4450c8b2f144a282c5ce8ba71bc62e7c50c8a61004a15dc7c3862f180235bc73a83c914ea2c0c70e4de3982a378c6cc896d190e11f471d8cad1982177c6294aa3985a3ca45514ac1958228647948d8e958330b456088ec97c72f8c5638cc513d228e460a8b2917b628945a88a190bb631dc0b08a550c5e3c7c4b74bdb985a2f6c6cc8ff514812ca651c8c151652340c28e8c7f183e27a45128b5114322cbc5058b9d184231e44bd8c2d1312366464e8ff50992372c4658fe5196a18bc6348c0114b63c7c39e8a88947327a45128b5114322cbc51c8923029e32645978a1916a227a451c862f173e282c6af897b185a394c6104c999312326473f8a671fba2d8439889dd12ce278c5984a679652308453380251a06147463f8c1f13d228646108a6912f6262464c8e7f1b963f9431786691ebe3d42533cc791859394e0128e52947328e45128a0b1e3e35bc5338e1b13662f9c7ef89909ea33d44625497b92f62e7c505899702b235841b28fc11fbe26424f4cb5114322cbc59489e9185a31e46108f6114d62d827b0cb5114323d84398800d123a2f1466d8ad913b931e663c8ac11a2d2f6e5058d5f0c0215244c849e996a228644f48bdb0bb631cc2ed8a1916a200947498c69001a3c22639cc151b3213247498c01052231ca5edc9e91a06147463f8c2117b6340c28e8c7f1432009451a8b611fca31a40068fb497b730546cc84c9146a2f6c5b049e99a06147463f8c1f14322d444f48a25201a30544be8ec118ee30524bec97d16a228646a98b6111963ed40068c6914aa31da760c16112dd40364be8b5114322cbc534900d0aee29a40128a39146e28645a889e9144a2cbc6a98b6111963f94317831318d230047608e7513c238c471b8bc70e7a00341e48e171c36384c69f8ea304be05044f28a97152a350c46e8c0916fd299e5338b6713e12a264f089f11c262a244f287dd1ac5326651b8c7695472e7c6af8aa3173e357c51b8a611931357e4cb897d0d0a223c6af4de3829202146f14aa3982a36647fa8cb49b1f2d445d38d8e9417282c681851d15462a945cf8ca51ece08045f38fd914812a8e5518e84954b35045058b291a0632945518be3198a2a946818ca5154626f45f18cc5156a27ec6688b61058a2e045ad8b0f088e26545cb8beb1266404c5b88990932b2c3c4ca49fb93f630b2552caa51a2d2ad655a8c2099a321ac668894c937b340c28e8c7f19d223b44fd8a0b194a26f44a38c2d1ee62c3c5f589949ee7148c5878d030a3a24cc4c88a4103563dcc60e8fb712da312c5d48bf3190e2d9427980f3169e36bc77b8d12928f251c6945013961e404c5d28c2d1f3e30524a3c8ed13f6251c4de8ca51c0a2c3c5f589949c0b2c3c49981ab132326444d38e04928f26f44a389bd11da2c6c4de8ca512fe2c3c7538b791a06147463f8c1f11da3c545f98be91e562fc44fd8c2c928f34a4652897f161e3a9c476894712ca262c5d08edd133237e44628f0696e32dc47b98c4a963732944bf8b0f128e2b0458d8beb19252c6e4b28b1b12aa380a5f8c5d7169e16c409e8f9f17e21cf40a782db17f239b477f8e1914ba291462a8127066636f2795c97f161e3a9c476894712ca3cac58d896d185a1f0c4628c8713ee3c3c5238d8713552fa6681851d18fe307c5f449bd95463a12652caa3194a26f456389431a062f8c6628b9f153a340c5f18cc51a822d6450d8b9f12f230645b08731179a29b452a808d1cf624ea54eca9d14f22d2c6a049439652340c55189bd17c633146528b9f184235044a181a51ed12d2e681851d14363c5460c8bf316c22d2c3988bcd14aa311a5e6cc69179a316c39e801313b926f66528b9f1546340c28e89bd137e35747758c7f1d0a2a6c50d81fd19d23c545f98b4b02b63a5c3178c69179a385414c8013080a39dc5eb4a9b95463bac7428a791a06147463f8a9d153623b44df89bd173e33a44bc8f151d1a2fcc5ab880b02b6175c69b862f062638546538af118aa2a3c7ad8819186e39fa547ca8f1522366a69bc80b16ae34dc74a8a1d172e271c62a8c2d132e1a146af4eeb973e340c28e8b591d0a31fc7758a1b03fa33a478a8bf302b636a474b4eeb9d0a23b45cf8d030a3a31fc60f8ce91e2a2fcc5f4880b0bae3bac681851d1e2a2fcc0ad897916b239ec74a831315e2375a775ceeb1fb23d646cc8c371cfd3bae62a8739186e3baa49dcc55148a3262578c96d190e23b44a38af11636265c4bc867f127603f461686851ea635841b287c3132238bc7538e0515f6157c7054e7b932e2e5c3d78d5f0d0a30b25f4cbe91cf633f26aecd030a3a31fc61f4bd797ae3572652caa31a0632945f18ac7198a254c6978d0315462f8c6628a41148a255c5cb87af106a06b46168c99183a261c4cb86851abe30444f749579a82340c5208b5914362a8c5f18cc512ae286c59789e31e2e3074588886b1f4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040050000000000000450000020040400000420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040050000000000000450000020040400000420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  exact peel_all [8,29,34,58,66,77,100,102,106,160,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
