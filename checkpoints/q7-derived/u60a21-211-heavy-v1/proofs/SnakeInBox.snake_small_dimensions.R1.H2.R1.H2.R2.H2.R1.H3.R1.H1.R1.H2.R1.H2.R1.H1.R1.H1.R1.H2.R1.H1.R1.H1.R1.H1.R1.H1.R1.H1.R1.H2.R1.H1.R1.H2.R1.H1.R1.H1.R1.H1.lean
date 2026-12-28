import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 38521659407)) (leaf 100615985488007)) (.fork (.fork (leaf 44964896879) (leaf 4440501)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 119311441764563)) (leaf 69827243532351)) (.fork (leaf 443643552467) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4489729)) (leaf 136905372803303)) (.fork (.fork (leaf 461496689413) (leaf 4309321)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4342039)) (leaf 653)) (.fork (leaf 140204578824383) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 26941189365801)) (leaf 55401045)) (.fork (.fork (leaf 120407060602907) (leaf 99509896421429)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 53598585) (leaf 4522453)) (leaf 135802505322675)) (.fork (leaf 4243811) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 127004935774343)) (leaf 98)) (.fork (.fork (leaf 48051224604) (leaf 4407779)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4538779) (leaf 70927023808609)) (leaf 911196409186092209084383756336)) (.fork (leaf 4555177) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 124808731320451)) (leaf 132507057627309)) (.fork (.fork (leaf 42682916941) (leaf 53331750412305)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1163730740281207899548793618518)) (leaf 136904298930377)) (.fork (leaf 31339638497305) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4211039)) (leaf 99509627953173)) (.fork (.fork (leaf 4571529) (leaf 106115288703129)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 136903762043093)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4522457) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 846815668756404478836625522758)) (leaf 68726792233005)) (.fork (.fork (leaf 42334217707533) (leaf 70927023824991)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 67626072694811)) (leaf 673482905652376172523805573128)) (.fork (leaf 68727597867061) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 99517816152117)) (leaf 4309253)) (.fork (leaf 53332689936415) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4506083) (leaf 4522395)) (leaf 4440493)) (.fork (leaf 1163737994057491022556762914902) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 54893079)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 69827243728991) (leaf 141304358904033)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 109411541508227)) (leaf 114912455172233)) (.fork (leaf 135804653084887) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127008962797667)) (leaf 53778831)) (.fork (.fork (leaf 58203051) (leaf 931005867666333557036501762104)) (leaf 58384727))) (.fork (.fork (.fork (leaf 54352341) (leaf 92919001325703)) (leaf 4571547)) (.fork (leaf 112711552868493) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 96216999387271)) (leaf 434515632827)) (.fork (.fork (leaf 58384665) (leaf 125909316690019)) (leaf 54335955))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 66524279136309)) (leaf 822024830477183337389646970892)) (.fork (leaf 4588027) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 101717107974297)) (leaf 53332690001951)) (.fork (leaf 140204578660475) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 122) (leaf 85221748859011)) (leaf 871577492225609516479488393296)) (.fork (leaf 138003407855771) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4407687)) (leaf 114912858284177)) (.fork (.fork (leaf 57465681) (leaf 643)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 1143928535577249675704961974350)) (leaf 58384685)) (.fork (leaf 99509359501333) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 70926620958809)) (leaf 4391267)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 103916265447477)) (leaf 4227441))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 445120127705)) (leaf 4555235)) (.fork (leaf 48856629288) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 1084492905179650891422031331382)) (leaf 135805189939383)) (.fork (.fork (leaf 469013799703) (leaf 4292941)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 435992208065) (leaf 46574649350)) (leaf 58383297)) (.fork (leaf 105015642808479) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 466060649233)) (leaf 443509318355)) (.fork (leaf 141304358969569) (leaf 4276579))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 72018481422339)) (leaf 53582199)) (.fork (leaf 665) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 17044242358287)) (leaf 35737953558581)) (.fork (.fork (leaf 4424109) (leaf 130306155323589)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4588003)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58022805) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4489709)) (leaf 70925010313305)) (.fork (.fork (leaf 444985893593) (leaf 4260113)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4456857) (leaf 42334217674757)) (leaf 99513654485013)) (.fork (leaf 132506789388457) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 119311039013063)) (leaf 615)) (.fork (.fork (leaf 7194383321030331514884) (leaf 120406926254107)) (leaf 56351433))) (.fork (.fork (.fork (leaf 470893077275) (leaf 127008828350631)) (leaf 110512261111943)) (.fork (leaf 123709085556881) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 891386950410734484999266664520)) (leaf 44535388905541)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4555257)) (leaf 4243715))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 457335431929)) (leaf 85218258313243)) (.fork (leaf 47830836371463) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 452637237995)) (leaf 80814775779332)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 135804250415303)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 56154801)) (leaf 46843117578)) (.fork (leaf 88521223381137) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53385567)) (leaf 132507192058031)) (.fork (.fork (leaf 106113677861009) (leaf 53975463)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332287299657)) (leaf 95115071070253)) (.fork (leaf 88521223397517) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 118210990497927)) (leaf 96217938911367)) (.fork (.fork (leaf 92918464454791) (leaf 4358455)) (leaf 55827081))) (.fork (.fork (.fork (leaf 55450203) (leaf 4211019)) (leaf 931005867666333555936184696888)) (.fork (leaf 141303956250817) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 78624276406403)) (leaf 57730333810761)) (.fork (leaf 911196409186092210184164016208) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 137996964618331)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48933703852101) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 226)) (leaf 123709622493385)) (.fork (.fork (leaf 135805190037703) (leaf 106115557138605)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 57072417)) (leaf 123705863954577)) (.fork (leaf 4473319) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 137997233135739)) (leaf 123705863938193)) (.fork (.fork (leaf 132506789404841) (leaf 53332287348761)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 822053844696854088489839919116)) (leaf 42336097181701)) (.fork (leaf 473577759523) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4571553)) (leaf 66526426767385)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 58384705)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 4260137) (leaf 4243829)) (leaf 141304224555201)) (.fork (leaf 135801968418967) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 30239321546759)) (leaf 52822711)) (.fork (leaf 50601672770) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571571)) (leaf 53331750412365)) (.fork (leaf 37934560485379) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 467671458581)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 4440525)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 57990033)) (leaf 51944013910)) (.fork (leaf 4342091) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 673482904471784551806394269704)) (leaf 132505178546321)) (.fork (.fork (leaf 140203907735727) (leaf 109410601984131)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 58219437)) (leaf 4358453)) (.fork (leaf 4497955) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 61029271330887)) (leaf 4227353)) (.fork (.fork (leaf 123709622509781) (leaf 141303419248833)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 57285435) (leaf 72019286745091)) (leaf 48933703852103)) (.fork (leaf 100617059360903) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1049828770395719859609753681960)) (leaf 4538785)) (.fork (leaf 68727060930605) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 125908377215173)) (leaf 4456945)) (.fork (leaf 473846227747) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1168690358751333830316596068440)) (leaf 4391263)) (.fork (.fork (leaf 4588021) (leaf 121510330736797)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 467537224469) (leaf 124807791796355)) (leaf 127008023060679)) (.fork (leaf 44535523123217) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 106115691372719) (leaf 87421711769627)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 43435608825863)) (leaf 53942691)) (.fork (leaf 70926621089897) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 70926084087873)) (leaf 4522421)) (.fork (.fork (leaf 4374801) (leaf 18144022454287)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4506097) (leaf 127007486189767)) (leaf 629)) (.fork (leaf 129207986053219) (leaf 57730333745223)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 48934106603545)) (leaf 4440531)) (.fork (.fork (leaf 137997233119323) (leaf 140204577906811)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 48453926946) (leaf 15971647750865510403)) (leaf 53332287332425)) (.fork (leaf 140204713140347) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 128108474425541)) (leaf 56531679)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 58039191)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4506029) (leaf 57730333745221)) (leaf 120407194820635)) (.fork (leaf 439213826761) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4440541)) (leaf 52229017165851)) (.fork (.fork (leaf 4587981) (leaf 657)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4292973)) (leaf 841863303177095435342177665044)) (.fork (leaf 4210975) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 96210421899279)) (leaf 139100905971885)) (.fork (.fork (leaf 623) (leaf 118207768879239)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 51809779796) (leaf 119311307448473)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4210951) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 762606125262424593148619816980)) (leaf 70926620958785)) (.fork (leaf 53008689) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 46734412161093)) (leaf 455590388467)) (.fork (leaf 85214231748619) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1247918824308831417896466317432)) (leaf 106114751783085)) (.fork (.fork (leaf 53017886822) (leaf 4473303)) (leaf 4522465))) (.fork (.fork (.fork (leaf 460020114175) (leaf 35736342749209)) (leaf 1138976170883411369896697167948)) (.fork (leaf 127007083520135) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4309289)) (leaf 4506061)) (.fork (.fork (leaf 96214716899367) (leaf 7129)) (leaf 4325717))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53328528744465)) (leaf 30238650343447)) (.fork (leaf 4211023) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 1143923699357457876775989264462)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4292909) (leaf 132506252353737)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4563499) (leaf 970595771292620742025836265480)) (leaf 39035280089091)) (.fork (leaf 52212482138) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 95118293082253)) (leaf 139103322218701)) (.fork (leaf 4522451) (leaf 4506087))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 139104664461493)) (leaf 4505997)) (.fork (leaf 1223161534459014884902752075886) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53328528793617)) (leaf 52232775721031)) (.fork (.fork (leaf 67626206978075) (leaf 4456841)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 455724622579) (leaf 140204444672215)) (leaf 4522491)) (.fork (leaf 4432411) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 138004750229731)) (leaf 114909770817677)) (.fork (.fork (leaf 34636696870935) (leaf 4227381)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53331750395921)) (leaf 452368769771)) (.fork (leaf 55073325) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 66524816023605)) (leaf 58186665)) (.fork (.fork (leaf 141304224751841) (leaf 57432909)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 123709085556937)) (leaf 96214716899343)) (.fork (leaf 931005867408065628105368862776) (leaf 4456913)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 451026428647)) (leaf 53331750412361)) (.fork (leaf 4407767) (leaf 4358465))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 97318389293101)) (leaf 4227445)) (.fork (leaf 4440461) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 47782756376)) (leaf 437603017411)) (.fork (.fork (leaf 96210421899303) (leaf 88521357615247)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 40266702889)) (leaf 639)) (.fork (leaf 4489725) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4211043)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 44535388905489) (leaf 54499815)) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 625)) (leaf 52231030431771)) (.fork (leaf 136901614297269) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 679)) (leaf 139103053652125)) (.fork (.fork (leaf 54663675) (leaf 4309347)) (leaf 5218911))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 55630449)) (leaf 53330676293649)) (.fork (leaf 58384693) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 132506789388489)) (leaf 98416693764227)) (.fork (leaf 44) (leaf 4522493))) (.fork (.fork (.fork (leaf 4424185) (leaf 70925010313249)) (leaf 56138415)) (.fork (leaf 4506001) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 69825498701903)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 118211393151111)) (leaf 55433817))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 35738356146207)) (leaf 4276521)) (.fork (leaf 132503030833297) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 53332555735117)) (leaf 464718308107)) (.fork (.fork (leaf 575) (leaf 1030033818471898054197563752480)) (leaf 4473223))) (.fork (.fork (.fork (leaf 43756789853) (leaf 673482905652448238364382052364)) (leaf 4325755)) (.fork (leaf 30238247673863) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 455858856691)) (leaf 4407759)) (.fork (.fork (leaf 4358513) (leaf 437468783299)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 87421577420827)) (leaf 4407799)) (.fork (leaf 138004481728715) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140203773255855)) (leaf 45501833335)) (.fork (leaf 4374789) (leaf 56711925))) (.fork (.fork (.fork (leaf 57056031) (leaf 1049843277800703140339202981928)) (leaf 31339772813337)) (.fork (leaf 458812007165) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4473299)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 46173003905)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 131403384938543)) (leaf 53332555767885)) (.fork (leaf 25840603750407) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4555259)) (leaf 4407731)) (.fork (.fork (leaf 4522423) (leaf 136904835899561)) (leaf 4227397))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 141304224686305)) (leaf 4391251)) (.fork (leaf 583) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4210947)) (leaf 35737416605737)) (.fork (.fork (leaf 47834058006599) (leaf 141304224768237)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 58384681) (leaf 123705863954585)) (leaf 138004616012003)) (.fork (leaf 437334549187) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 1030033819615609698665949691936)) (leaf 911196408632676376074215096368)) (.fork (leaf 99516339658901) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571585) (leaf 4563499)) (leaf 473980461859)) (.fork (leaf 48934106505241) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 48933972287513)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 57629541)) (leaf 57269049))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4489645)) (leaf 87421443301511)) (.fork (leaf 464449839883) (leaf 135804653068439)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 53331750363153)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 464852542219) (leaf 56924943)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4440523) (leaf 96211495673871)) (leaf 91819355463811)) (.fork (leaf 58384761) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123708011454623)) (leaf 62129453998121)) (.fork (.fork (leaf 4227437) (leaf 119311441666201)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440571)) (leaf 55958169)) (.fork (leaf 96218744217647) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 26)) (leaf 4440573)) (.fork (leaf 4325729) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 134705544192197)) (leaf 470758843163)) (.fork (leaf 4424149) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 99513654517813)) (leaf 455456154355)) (.fork (.fork (leaf 35738356211743) (leaf 5021876)) (leaf 4358451))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 688339999733990172990103502854)) (leaf 693292364427837485998026178568)) (.fork (leaf 34638307647527) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 132507057823917)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4325659) (leaf 114912724066501)) (leaf 111610833232003)) (.fork (leaf 70927023611969) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 136905775325399)) (leaf 24740152582149)) (.fork (.fork (leaf 56548065) (leaf 4465183)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 69827243663455)) (leaf 866625127531766708720460546126)) (.fork (leaf 4325697) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 478275953455)) (leaf 95111849811981)) (.fork (.fork (leaf 127008828317795) (leaf 4456849)) (leaf 681))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4342041)) (leaf 4227333)) (.fork (leaf 841863304062539150880236142612) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 50467438656)) (leaf 86322065793051)) (.fork (.fork (leaf 31339772813353) (leaf 140204310323383)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4522401) (leaf 70926621089889)) (leaf 955748349207967563039883952259)) (.fork (leaf 128106594902153) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42280214599)) (leaf 4497955)) (.fork (.fork (leaf 53795217) (leaf 871577492225609516479219892256)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4292891)) (leaf 250)) (.fork (leaf 83022322917507) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4465183)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4571573) (leaf 135805726941411)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 1267728283084220674327277469824)) (leaf 140200686117039)) (.fork (leaf 1228113899115946189564484649072) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 39058595863)) (leaf 105015105675311)) (.fork (leaf 4456839) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538769) (leaf 56875785)) (leaf 4473301)) (.fork (leaf 70926889525345) (leaf 4342087))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 132506252353681)) (leaf 57449295)) (.fork (.fork (leaf 4587973) (leaf 62125695688749)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 52642485)) (leaf 439079592649)) (.fork (leaf 693292364427837485998026178580) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 54712833)) (leaf 29140078370853)) (.fork (.fork (leaf 141304358985951) (leaf 127005338427527)) (leaf 172))) (.fork (.fork (.fork (leaf 4587983) (leaf 53221707)) (leaf 56892171)) (.fork (leaf 53959077) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 54155709)) (leaf 4309361)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 54843921)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4227393) (leaf 140202833862863)) (leaf 469282267927)) (.fork (leaf 1158785629363652716749034520660) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 43891023967)) (leaf 40669405231)) (.fork (leaf 95115071037453) (leaf 4211015))) (.fork (.fork (.fork (leaf 4571561) (leaf 30239724216359)) (leaf 671)) (.fork (leaf 4342047) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 432904823479)) (leaf 72019286728707)) (.fork (.fork (leaf 132503030849709) (leaf 66524279119897)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 62127843434573)) (leaf 130304007577645)) (.fork (leaf 136904298930329) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4374811)) (leaf 129208120270947)) (.fork (.fork (leaf 4530727) (leaf 585)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 53926305) (leaf 4538831)) (leaf 4571537)) (.fork (leaf 46734143692805) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 42951385169)) (leaf 99517413531813)) (.fork (.fork (leaf 21441483431939) (leaf 1228113899115955198962762645616)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4227369)) (leaf 105015105904687)) (.fork (leaf 132505178595533) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 47830836387863)) (leaf 1143928535060736335292688089166)) (.fork (leaf 35737416622125) (leaf 47245819920))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4342101)) (leaf 1138976170883411369896696709196)) (.fork (leaf 35738356211759) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1134023806189564056888371396682)) (leaf 123710025162959)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4260209)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 4309295) (leaf 85222151577731)) (leaf 53332690018385)) (.fork (leaf 4235779) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 56695539)) (leaf 645)) (.fork (.fork (leaf 70926621024345) (leaf 1105924)) (leaf 55024167))) (.fork (.fork (.fork (leaf 56367819) (leaf 105015642841255)) (leaf 4596271)) (.fork (leaf 458543538941) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 460154348287)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 464584073995)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 118209782145159)) (leaf 436126442177)) (.fork (leaf 137997098901619) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 16084238292916330507)) (leaf 134705812644067)) (.fork (.fork (leaf 58384725) (leaf 4473257)) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4571575)) (leaf 132506789159081)) (.fork (leaf 4555201) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 134702322327605)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 693292363247137775041065943048)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4538837) (leaf 45099130993)) (leaf 4260161)) (.fork (leaf 57613155) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 67627683438643)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 57662313) (leaf 30239724199943)) (leaf 5021748))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 461630923525)) (leaf 1153833264669796396540917596242)) (.fork (leaf 56908557) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53689057392)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 110512261243017)) (leaf 4555191))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1218209169838954549289179250796)) (leaf 62128917192777)) (.fork (leaf 76425118900227) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 708149458509379421723259224078)) (leaf 56171187)) (.fork (leaf 57105189) (leaf 4473289))) (.fork (.fork (.fork (leaf 4407791) (leaf 1247920940039705221737177874552)) (leaf 53332690051153)) (.fork (leaf 136905372803273) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 140204578791547)) (leaf 80823433846787)) (.fork (.fork (leaf 118208171532423) (leaf 4366867)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 54139323) (leaf 4243717)) (leaf 106114751766673)) (.fork (leaf 1005271995260933923337441165334) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 72019286777859)) (leaf 57645927)) (.fork (.fork (leaf 457201197817) (leaf 70926889590881)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 476933612333) (leaf 469148033815)) (leaf 55056939)) (.fork (leaf 99517816021045) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 475188568873)) (leaf 141304358772929)) (.fork (.fork (leaf 51407077454) (leaf 65427317907527)) (leaf 4391255))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4489713)) (leaf 4342043)) (.fork (leaf 631) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1238016210762704572061983604852)) (leaf 35736342749201)) (.fork (leaf 134706081079523) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 577)) (leaf 140204444672231)) (.fork (leaf 105015105871919) (leaf 96210421866511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 131404458745903)) (leaf 4210967)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 123705863938201)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 42817151055) (leaf 76424849481731)) (leaf 47833655336967)) (.fork (leaf 120406926319643) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 2698708711537573147103288501221146424141955106)) (leaf 137997233119347)) (.fork (.fork (leaf 4440475) (leaf 4292895)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4571523) (leaf 53332287348821)) (leaf 123709890928845)) (.fork (leaf 4424105) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4555249)) (leaf 127008023044231)) (.fork (.fork (leaf 4210971) (leaf 99517815234611)) (leaf 4522419))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 103915728511021)) (leaf 136905372803301)) (.fork (leaf 58399683) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 58384753)) (leaf 58006419)) (.fork (leaf 56187573) (leaf 58384695))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4243781)) (leaf 106113677910169)) (.fork (leaf 1059748007188411278803332268172) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 19 8 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4505987)) (leaf 635)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 53025075)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4276485) (leaf 50064736314)) (leaf 4407783)) (.fork (leaf 136905775308983) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4424137)) (leaf 4456887)) (.fork (.fork (leaf 113811198697607) (leaf 56515293)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4588009) (leaf 454113813233)) (leaf 134705544077493)) (.fork (leaf 16079734143533146123) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 85218258280459)) (leaf 69825364418591)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4506057)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53286355050)) (leaf 4210999)) (.fork (leaf 4358441) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 70927023743041)) (leaf 124808194449539)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 841863304062557166928214392852)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 136904835915945)) (leaf 70926889394241)) (.fork (leaf 95111849844781) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 116008879808643)) (leaf 4309265)) (.fork (.fork (leaf 53565813) (leaf 4268551)) (leaf 4325655))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 136904835670185)) (leaf 45631544647683)) (.fork (leaf 4588017) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 92919001391241)) (leaf 4587977)) (.fork (.fork (leaf 136905641205941) (leaf 980510172086854270676569718796)) (leaf 4424117))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 16084304263614980227)) (leaf 139105067163771)) (.fork (leaf 59928820162629) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 693292364427837482149534138376)) (leaf 5014110)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 633)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4588005) (leaf 107212249784323)) (leaf 114912858317001)) (.fork (leaf 4506031) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4473305)) (leaf 128106595147973)) (.fork (leaf 53330676293663) (leaf 4440451))) (.fork (.fork (.fork (leaf 40132468775) (leaf 55040553)) (leaf 25839664226311)) (.fork (leaf 4358505) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 58384719)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 1208304440598833875863278780520)) (leaf 54680061))) (.fork (.fork (.fork (leaf 673) (leaf 911196409186092210183895384112)) (leaf 4530727)) (.fork (leaf 53823291506) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 132506252353741)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4276505) (leaf 11545744547843)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 67627817787491)) (leaf 1109271653573455062324326301760)) (.fork (leaf 1030033819615609698666218127392) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 136905775440055)) (leaf 122606352326811)) (.fork (.fork (leaf 4276503) (leaf 137997098901595)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 54696447) (leaf 438945358537)) (leaf 4456879)) (.fork (leaf 95117218521101) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 441898509007)) (leaf 965653078595662189055595044870)) (.fork (leaf 117111747322053) (leaf 55777923))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 123708011454617)) (leaf 1143928535577245169356555534414)) (.fork (leaf 121506572230797) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 911196409186092210184164016176)) (leaf 138004481663099)) (.fork (.fork (leaf 123709622493337) (leaf 53762445)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4489633)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4456905) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4522393)) (leaf 54876693)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 138003542139035)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 127005338443943)) (leaf 599)) (.fork (leaf 935920755438411884356153589818) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1138976170883411369896697168012)) (leaf 141304358985975)) (.fork (.fork (leaf 62125695672361) (leaf 4309255)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 141303956299993)) (leaf 70927023743073)) (.fork (leaf 62127843385361) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4473337)) (leaf 136905775440087)) (.fork (leaf 128107132035271) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 48934106112023)) (leaf 52232238784583)) (.fork (leaf 141302345244833) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 114909770817673)) (leaf 68727329169461)) (.fork (.fork (leaf 4440533) (leaf 53332287234073)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 139103322218709)) (leaf 35737953542169)) (.fork (leaf 96214716899371) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4292929)) (leaf 4505993)) (.fork (.fork (leaf 100617059377319) (leaf 732911281978543932467369508872)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1178586625400023222798062420060)) (leaf 131407143362735)) (.fork (leaf 655) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 34638307647519)) (leaf 4571527)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 47380054034)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 1084509830141125496230477217846)) (leaf 67627683438675)) (.fork (leaf 130303739076653) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 55974555)) (leaf 55253571)) (.fork (leaf 4276565) (leaf 4235779))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 649)) (leaf 136901614280857)) (.fork (leaf 593) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 123709890863261)) (leaf 54532587)) (.fork (.fork (leaf 88521357598865) (leaf 66528037642313)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 443375084243)) (leaf 114912724066449)) (.fork (leaf 4522497) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 648721082183211673325238550535)) (leaf 46732801122309)) (.fork (.fork (leaf 99509896388629) (leaf 473711993635)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4407775) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4596271)) (.fork (leaf 4424129) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 43433863553039)) (leaf 53331750395977)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 66528305913909)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 14844950634499)) (leaf 127005875314855)) (.fork (leaf 4538777) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 88521223397525)) (leaf 87420906365063)) (.fork (leaf 66526426865689) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 58384737)) (leaf 970605442699177659059233914888)) (.fork (leaf 101716973658265) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70926889607277)) (leaf 69826572574767)) (.fork (.fork (leaf 17043571204103) (leaf 443777786579)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66526963769429)) (leaf 4456961)) (.fork (leaf 641) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 135805324288227)) (leaf 68725718556749)) (.fork (.fork (leaf 647) (leaf 458677773053)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 62126769446957)) (leaf 4456953)) (.fork (leaf 101716972740661) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4571565)) (leaf 4538839)) (.fork (.fork (leaf 453979579121) (leaf 1158785629363652716749034913876)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4489723) (leaf 97318390276241)) (leaf 461765157637)) (.fork (leaf 121509793800269) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 57809787)) (leaf 57088803)) (.fork (leaf 1079557465668652625655670014100) (leaf 4424141))) (.fork (.fork (.fork (leaf 49796268086) (leaf 34636696870927)) (leaf 74225826193411)) (.fork (leaf 4432411) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 141304358969585)) (leaf 4424165)) (.fork (.fork (leaf 130307497500845) (leaf 4588033)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 1257824460501553204927940493436)) (leaf 454248047345)) (.fork (leaf 29138736029701) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4456951)) (leaf 58384717)) (.fork (.fork (leaf 99515801968661) (leaf 4489665)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 135804116164807)) (leaf 18144022437905)) (.fork (leaf 130) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 132504104607917)) (leaf 54494462076)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 1129071441495734758279226654792)) (leaf 4538755))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4358445)) (leaf 101717107974313)) (.fork (leaf 53332287348809) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 139105067032699)) (leaf 4587989)) (.fork (leaf 45636067449) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 117110136348821)) (leaf 106114751766697)) (.fork (leaf 52883652708) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x161446b8a37019217c45368c74995b304c4a386ed0b2630446068cad18ce2a546358c110522066c650873506aa31c425683170756177426f82ab029232aa656c30900720aac0a48c8587fe321410a4cab8aa60852652c91918223292654c2710429329e48c8ca593360852650cc67152a2da45b2829103361cd46374ca399162c0c5808ca31602326c1608baf176632843444ca3949e2ec45db82c10d121d540644ca1992e1d541358a37193f17c45364c9d9326114264dcc8b072603243f787550be21a245368bb9193309ac64bca07192e2b3456789710a52024426c4c9798ca244c07f8833012225c45698528992b32446458c950b0a28dc2f888d7019231d4536826b012214a45d982c0992b322c64888d70b0a032457f8c9385822ebc3444c918dba322e1138c8f915209ac5038c8d191e2b3c5698c8a991f323c17287b511520d741358a4f01222e142944c8f81fe13644898c65159a25c45bf8b810a52293c357835d0f6932365688ad519172a2c6328971191320cc4894c8786120fe424d4c8398d6087405f88cf12521f245438a4b0b26320c212864909d61d243f3813505b2304410a83170bba0aac606814907fe32162a98838990731ac25683ab18fa052415585dd062d32065da8c8098f7246431e899b107231ea640caa90ce20b0263fc4510a5131f60bc84df0d6a154c63dc3ff1812085263bca0318ed31e63558c778f96119a63acc7515fa0b045d88a4e98eb1a245d782c098e711fc5b087e098e32d8c5b38c6f88fe310c3f04c6d862e2d8c4a38c4508fd31ae5128c699372319e54a837a98cb1ca43084c638e76168a630c3810b45317e0cf85a298bb19742d14c5b8526168a62cc7d90b45315e23b85a298ab00f42d14c5394ba168a628c6fd0b45313e12985a2989b168c21b81d09897168c16881d09893168c40d81d0988f168c47f81d0988b168c2d381d09887168c1e281d0988318243494c3f847e1a4a61ec7930d2530ee2108692987301843494c3795061a4a61ac8190e3e168a619c81906da168a618c819116a168a617c8190aba168a616c949103130ae10c88189853010c40c4c2794c62062612c7051031308e44f8818984327f440c4c1f8d3e206260ec2db1031306e41288189833132c40c4c1781e6206260ac76f1031304e40c81c70981304640c82c30981303e40c84b30981303640c8a510981302e40c83450981302640c88910981301e2d181e901d930162d183d101d9300e2d1801901d930062d18ab701d92ffe40c8821077d2ff640c84c7077d2fee40c80ef077d2fe640c8905077d2fde50c869297eb0cb43494bf390fe1a4a5f8c51b0d252fbe0a5869297db257c3494beb8bfe1a4a5f4c2330d252f9e3c4869297cb10543494be380ae1a4a5f0c3fb0d252f7e349803b05992f76349834f05992f6e349853305992f66349897b05992f5e349862105992f5634987a105992f4e22b80ec97a3024c0764bcf941a03b25e6c6b301d92f2e1eb80ec9793006c0764bc78ece03b25e2c3a901d92f0e47780ec978312ac0764bbf81da292447e4bbd81da0cec47e4bbb81da149447e4bb981da25b447e4bb781da182c47e4bb581da090447e4bb381da108c47e4bb181da018c47e4baf81da2a1447e4bad81da209c1df4bab81da13341df4ba981da03d41df4ba781da242c1df4ba58ea61a4a5d1c3910d252e8646a8692973f0efc2c180ec973b0efc0d880ec97370efc4e880ec97330efc33780ec972f03f41df4b9592220efa5c9c5bd077d2e4655c83be971f1d841df4b8d87460efa5c5c8e9077d2e261df896700012e1e1df823900012e161df841b00012e0e1df805d00012e061df871b00012dfe1df836b00012df628081d096f7250c0e84b79842207425bbca6103a12dd638081d096e7207c0e84b7183a22b142d14b6f83a21ddc2d14b6d876e07425b5c1d113d2168a5b4c1d1058a168a5b3c1d10976168a5b2c1d114ae168a5b1c1d10696168a5b0c1d11132168a5afc1d1115613025aec1d10a9e13025adc1d102ea13025acc1d1132e13025abc46105992d5636082cc96a70be41664b51848e13025a7c1d1029a23f25a6c1d112c223f25a5c1d10c0223f25a4c1d1046a23f25a3c18105992d164cf82cc968719141664b4184ee0b3259fc7bf05992cf622e82cc9677284c1664b398d760b3259bc2f305992cd642082cc96670b3403e869296630b344fa8692965f1a5c1664b2d859a0b4c3494b2b859a130c3494b29859a16a43494b27859a075c3494b25859a0f1c3494b23859a1dcc3494b21859a038c3494b1f89260b3258ec58d11f92c6e4ef88fc96331a0447e4b17856a23f258ac80911f92c4e25288fc9623035c47e4b0f948a23f2586c6e911f92c2e47e87c301d92c2647e809b01d92c1e35f88fc960b23f442380ec960723f408880ec960323f42e480ec95ff23f41f280ec95fb23f401280ec95f723f4293800095f323f44b7800095ef23f4307800095eb0b341ab869295e726241664af184c20b32577c44305992bb600086a511f92bae2aa800095d305ec0004ae78c7e0002572c27300012b8e1ec800095c3007c0004adf952e000256ec00112760efa56dc0010bbe0efa56cc20700012b5e000889b077d2b560008979077d2b4e000861f077d2b460008433077d2b3e0008079077d2b3600089f1077d) (ReplayFast.packedGroup 6 0x37ee6fd83169bdb341c69f88cd1bd9382e3a48e0a9c5f0acc5234e2d9afe17f432b849b09f61d62715c7870f7538a624d85fc9b7736ec4f34e279a5a24fa646cd0519193896490842d1c470f7c17a4e218602055c03886509c3f055c03889b098f3353c63c4c779aca049a5beca4b150d2de65bc8b7d18f3112c3d88c79029e31da70ecd650415386e55e8e1985d6385e0bc8c6d98da31ac1554e07817e233c70389289c2b192409a84eb1c271d243f34e1189220e4c1808e019c021942707c749084a383632484ea994f329c47880409c170a6c0414c6987f231a405c4e0993ba21ea703c649135613ac0b287491c060a6c16b80829c0b162c3904e0394be344c37f4e0180e2241c0ab88290b3612da6ffc4b702ae01c26fec3df02f937ee6238c4d08fe321e4a38c67190e17f26fccbad17fe30140ec4df7820a278a6fac9e71be71f3c0708617151937c641c859298db08c40a48c6d093537be1048be09bdb021453f8ddb0f5137ae61883d49bd335cc26e4de78d163796529824d0e5611ac6484de3951625c26f0cd7d09e21f3c546861701c2279c07b87ad043a179431684cf10520ed42cd8811096e224c0ab842f00e206443288a1f060200d43aa8491146e05042f88c75132631fc5278a6d04d636b416c4ddf9252233a6eec58b03a5376e43183369b432f9c5d18c07180236826ecc517028936be5d18dae9b431be42f98da10391375e68281ce9bab0a146e9c90703be20a447a4dc99b922b344b884d9192a13c43e78a8d0c2e03844f380f7120d37465b784389653245c59482e89b9f341c60683af0eda0cd452188850bc233d45cc8b9d17c137362d08b8f0591372e5778d4306ee2c3e0c68b0f05053726632891301fe325427887cf151a185c07089e701ee241a6e3cd91149d37163e78907151a03dc30b89e701c1370e6758d490652184c670880c995f2b3c566890701ee279c0708617151a1f3c2788c95195e136431c89710d5e37065bf85289b7f29b46dec5f10fde0b026ddc0f7120d36e642882690caa2e8c68383890df236ac0e74d979b2e2b2a6d5c3c11b5607226dbcda912b536d66b9899d0d0a29ca646cd2511f131fe56b8c7f191936ce67582e7108a10aa63ac3930e1e10342f88a370fde1d5463a4db18caa23e26d7c6f9039136b65c18b87192d36ae4ee81e29b530ee45654da790c628e26d2c3df08d9368e4ee83ca9b4328e44318ac29b3f162c2d94d9d90c6083a6cdc20f10c6167a6ccc6eb1b2f0ee40094d9595960ee455f4c9b97122e1c5278ad715fa32342948c9b08a231d44c987550e1e364e51b85f09b17322c2c284f103893646536826a9923071449781b3192132ae6558d9118da126c1188cab1b1635fc4a38c0f182631341aa8b651b06329c2c986ed084a192427587490fce04d416c4d91928e313418b8b6b06a9363e6068c111b1b0ffc10a899b0209362e4a38c49189a1f845b4835498db251c6228c4918da35fc3f08b6116ce3622636c75909f60a4432b830907f231b26c4c47f062e319c6c3c30907f136166bf87e0995732ac4a34c85981a30446424cab981e304c16c81350fce1d242758649084a12b41d58cab09bd360e148830907f2126c20985fd147a251c5578c451b0313ec32b847e9aff2a5439a4c6798ce066a634cc69015d35f646b8c90991703246454c8f92ae323a6bdc729135d35e60548a1c9aef1b0c17f4d75909a13b26b9c117125535c62e982009adf0fc40184d6d954a1d3a6b5c38f11a535a62c081ac9acf273c3364d65853e1faa6b1c48b0189358651886d89abf0c7c4394d5d8a1a04ea6adc4070095356653387089aaf0d6c4514d558a8a05aa6a9c98d0c61354613287ae9a9f11240454d4d81f224326a5c5b703cd35261e780149a8f2acc3ae4d45873a238a6a1c9db0cf9350615688009a7f161c63b4d3d836e31da69dc9d518ed34e633a8c769a6f0a9c63b4d358ff231da699c7290c5134c639482589a5f1ca421e4d2d98ee11943494d2b98ee02943494bf797ee31da694c5cf18ed349e0fe8c769a4b0fbc63b4d23805a31da690caa118ed347e3a58c769a3b0e3463b4d1b91a231da68cc57f18ed345e0d48c769a2b0b7c63b4d1398ee20ac63c4d1198ee079463c4d0f98ee2ac463c4d0d98ee1d6c63c4d0b98ee0e6c63c4d0998ee238463c4d0798ee1f543494d0598ee11cc3494d038e52021a680c9ff18ed33fe3508c7699fb0b7463b4cfb8e522a9a67cc72912a933de39485ee99eb1ca429183be99e7103c63c4cf194de31e2677c36118f133b663c8033059933ae63c8751059933a65198c7899cf1b6c63c4ce5864231e2671c87518f133862878c7899bf04f463c4cdd92a231e266dc5ed18f133661118c7899af102463c4cd598ee1d7c63c4cd398ee0e7c63c4cd191ca31e2667cc790b1231da666cc79055e31da665cc79100631da664cc77094231e2663cc7901a631da662cc79148231da661cc79066231da660cc7914f631da65fcc790fe20b3258fcb1f18f132f663c82bf18ed32ee2578c7899731bbc63c4cb7867e31e265ac72903dd32ce51886d901cd32c636b857d0b9a1f24140892902ca233c4b284850105327643682d898d731ac6338a950072177418483170522066c39a8c7099370e4c5c48b871706326c3f78a4f0be22b5c646870f193a14a2657cc911916)) (q (ReplayFast.packedGroup 6 0x35fc679865708fe2d8c5a98e609c9f15c46bf88fb0fc22d9c18b83f90ffa393a78acbff17f205946808d390a6d393e4358b3b1c9d33ce23a8bff17f235fc46186570efa11fc6768dd119aa33cc0b28d010a6d3c4e6c784fb1826251c6088ca90f0e2ebc5c48b8716c22d9c23f8317120e195c1fc85710ffa27bc4358653038a378434486a91a9200ba788c835136a00ba787cc730f5a011c36b857d0b9a028c3918bb51e160d5419e8c13190a23c4020859314962a1c3e48929119e02fc14089e31b1e13ec6278623066a0ff45d78bff17f22e245c386e3115a147423f81650cae380c2b88d7f1ace27bc3f08907038a378434486a91a922a8a786cbfd17f21e9c5d28c3b04513c2e5d78b6508fe31cc3d680470dae15f42e680a30e462da448387e11e1635fc4f1865709f6363a785cbb517662ec4445833d150e0d543e48b01038a24a434488cf017e3782784cd5d0bad3c1e35183b4990f2dac5b48b65190d3c165688acf0e4a0c2c13d8b069917322c1604f0397362e743204eb5981a304475a83fe9e0333ac08c8b3704953bfe76581c509e2161451b8c8f101a1b841604d8b976a362c1604c99993e3262753cea708a5379607b8de49b7f2e8c61d8bf50df207241b18e0903c531d61c98491028231d463882e50c7205c464b8b85176636fc5274efd970e2e247728dac9d3f1bb4038842502ae192425b84eb1d3e166a77dcb4f16922d542cc85509df329b431c4ef7944e1e8c5974ef58c3a14b2779c52d0c3a223a778cd4f0c653bbe4458a869ddb1f244944eeb963e093a634cc69062d3b7639482249bbf02fc3e48dde99471bb4212864909d61d243f38c4b15b60b6409a81c50c5a37243d685e5017e233c49487c9150e292c1aa8ca31dba241a774c50319921b42764cd4d1d913b9e57f8c9302361f3c546861701c2279c07b89069dcb01342a5817118fe10345274ee38c7a137c1d580db0486062c17d802b0cd2253443687e705b21d2465284eb0b261924376842498e303fc26c891312e22b346324c879b06321c6c24e6598e23992770c7b7084d3b7e2f2825e98df0e4c5da87ef0581328627d8b49169a2d945b48ca118de1b1c16580b919e2075276ec82906023b6e2cd8dff9bfe194276ccd5914fe2e443034ed7925a3b0271ec47f0fc2230c71e4c93872628dc3f7875519253b565a983e30205361e5b58ca11b0e0c5a769c21d0c5931ce5c18dc90389327e5df8bbd176a0e4c63a8993058231fc3f78c9f149d319e1488c671afe31ca768cd43026e20d445c4df581ee37d2767cde7120d3b3628b83cc9d97322c2c284f103893b264538c8c9d8f01a447686409a2312f468889ea9627354c6758b13163a184a575cb1f15d61862760cd5319d63b02762c8670d3204b2761cd7318760ae404c8a729b8703344118b37125a370a760c91519c2184a75fcd4702593af66a18b390bce063275dc98710453ae614886c69d6f069c46089ec9d6b085473188389d672fe45fd823a9d630a6c4e48749026a13ac16c8649195a1092757c33515823052756c191143d3aae5f28d5317ee2afc4ad8597107629ca707cd5317ee0fdc2cb4c9d877223da70dc3551c36090c0c582fb005619a44a68c9d0fce32b47074c879886312423f8c87062d38de5678e369d53109c753c7b706853a966ec800c9afb13c46be86889d47009c34d8a7e9ca3069c7284e699cd22d846c14ea18c3a0b3a735c1a71cd537ee62689470bfa37ec24d4e1f896e387c1d84e9f90521d2431687e702693a761ef80c29bf7312c6fd8b6116c61f8418b8d7f1d370fe414883089bf738b46fd4e9999e62b1a654cca903d93a562b88e949bb7376c51c4e9789f611d474ac657118631ca6c7cc13128e1d6424d85fd1b1d3a4e6ad823c9d231e1c1384e8f8f920452746c21d130e097c6e485e517060b6263dcc7b0b253a2e185800916d93a2648c85929d0f30c461a86409cbf01cc72f4e699cca126c20985fd147a251c73483169d0b358c1e14e8398da0eac37684ad0b260d547168c7a9d03358c5634e7f955e033a73ec58b03b939ee29f88229cbf2f8c68286850b96397c0284e79994a164a70ace1505b139de6ba87d29ceb1924425825a9c5338a44a34e73920e20a42cd4e71817211fc63386c69cdf0fdc0374e6d8c9213ac3a4829b010602fc54f87a7119e24a44d58e0702ca178c16b84a3019631f2735c31500bd39a65578c4909f61f84733c8c308e939962b8829106120fe418b4c7d8a2a2f7c0a14e479ac6391a6f3c5b51bcd37960e58de49c33386400e4c6b98d619e2648c289192131b66368c7c9c37386c15e4e179c2e1ad2731cc6d0aa532ae6368caa9cc30c5c43583f90ff9397e6db82c898df15c46374e499c9224e2642cc6d1909397651e8aaf062d396e16c8e598bca1eb272bc3b90bc5395645b8e538a2e000a5bbcd6d0e9a2ddc0ff4e51928a017a727c41f020538562128e149c9b233c2424e4b8abe212a724c7e111861f5a723cb5916ba0012722c0d91c8705541e04df99ac237e2720c4d30c9a088271fc3b90dd538b65b38c471896313423f87e11c5a251a71ec7d7147a24e446f4c718ae211d432b88c318e138ee27d8c6f88ea195c4618c6e9c7329d413882149c6f356c3c84ded93f237b271ac3b9142933ee5cc8cfa9b07360c18b4e338ffa21aa718c3010ea9) (ReplayFast.packedGroup 6 0x71478b8e59067a23c46e48c6d0ed137265258a870f9224a446780bf090a020c31b8dc90f5a179475a82d89bc7378c65787ad038a384405f88cf12521f245438a4b18da1da2708c21d170e36442f2862d191238440a08ee49e1b31b41aa8769177e37d43768f0d0f5a10941da8e830c92204405f81c509d6224c4678749085e24a414d81910f92020c50f8a871902222c0a088f1194a31c478683b51022224c2178191143e32040a086391dfa3a7c16c4ca59bc618dc64b826b1d3e329278acc7115ba3c545bb8a591c9e32dc1288ec51ace2b440208ecb1bc618e465787ad038a31d45de8bbf1802300c60289071d06293c7868a6d076a17c44088c6f11260c042178651032201c450f8157190212dc0a0859b1dfa3b9441482d9192e18b429f8b91171a04d473088230fce020c3a483ed09d61e9c32489750c1a39bc712853898eb29647278ecb1bc6010465781c516022b441aa8c7515ba0504708853f10463c341da8811112610bc0c88a1f155219c43fd82c098eb3bf463a82d9026a1f9c3a484eb0c9210942568c6d075531d63168987104631d463881c50c722b445c08a4f14da17c448388290b3612dc0ab80710ca20c041c987ef0ff60b0274fc907193e0c0463686510ed23a7a63acc75060219440388157096e166c41489069db7241c64088291db6214a657ccaf03893b2e0208ecb09320102765c2c11d9606e44114e83920e08742f2862d05b220a40e28c7f0b3617c425b8e2118dd3ac655f8e8d87721fa2765cadd1bce3b2c3e78a8d0c2e03844f38b010a7e3a347588e61130e03dc4834eb1810618dc7588987038a38440a089071052166c25b815700e2194418083930fde17c463f82d9026a1f9c3a484eb0c9210947418c99190632aa64cc355177e3262758c0f7120d3986730829b0e9213ac32484250dda164c4e48eb1026a329616c8dfb1949393e4968b371d81370e13a82f118cd3c4629c89290f2a1f22679ccbf15e6003c65a4dc1820204240964de384a232dc37985bf14562c543cf86f315de2ce445c4ad39aba0472638c6af05ca13646388ad3159e378a638cdc118e13ab64088893085e3ab2730c02b1e2b0bec0c58d7f84862dde06d8c6d07553c3677186a3120d379e6f389069e1f0eac2564df5920e37d46c54f178e463b5e0518c9b8b9a386e2be8ecf8dae396672c84411d9d3b8e0b48add95ba3b8c6438e1a95bb37ec7714e59808e1eb42018e589b2336443d685e517120b626c8c1c51702372272ccc7305b139963ac8e6509f532266d682d8970f2e1c72c8c88970f2e1c16c4c89838a2dfc6e44c6599123192741cb6316d63a0a773cde11dce17c26f0cde11b222b745678c849bc32b5c74a8a4e990b2a2c64b4e959d2a321407689a7077d321664288fd119603b2642c001138a0efa74ace95190a000433183be990b23f41c380ec9d2b03b40c283be9d1b3a340e24d8f966a353458f89d319b21862785cd77058d31fe6d6826b17122e1c3878a6d132631fc5274c6798ce1fec6338c730f5a011c36b857d0b9a028c3918bb51e160d5419e89e31b1e13ec74a8a59190a164c5258a870f9224a446780bf043a18b45d78dad04d62e245c389071052166c25b8157038a01c47088de10ca2050434483011dca326c536851318e6261c76b8822992b2e0c6388c9509e20712654cd6f142d3b5e51d8499101a1bcc5a18ed698cf2f1c6334e959d2a11d2633cc730f5a011c36b857d0b9a028c3918bb51e160d5419e8c13128e319c1848c8511e201044f18d8f09f6304465487871e2e3c3c78b8c730f5a011c36b857d0b9a028c3918bb51e160d5419e8c1318ce321447880410b26292c54387c91252233c05f821d130e18b41c5828113c6363c36384fb189e188c19a83fd0dbe36b41358b89170e3c345bb8c73043a261c3168d8f09f611d45d78dad04d62e245c38d7f1186195c12889ef08fe1b8c2e38a9b120e208c05c88291e2a166c25b8d49019a1b840ab81c500e238446f0865102821a241808ee519361bcc53689b50a2620340848cb903fe2c643684b778fc22d844e0838308fe241c05c88230cae20a478a85710b3614744f784b71a9203343708157038a01c4708865102820c047728c9b0de629b44da851316ee04244064f0f9e1e2d9c2bb8e609e1f1f846bf865708fe2d8c1f18e609e2f31cc3d680470dae15f42e680a30e462ed47858355067a304c64288f10082164c5258a870f9224a446780bf07160a044f18d8f09f6313c311833507fa1b7c78b8f0d1e1e33cc639821d130e18b46c784fb175e36b41358b89170e2d8423f89070cae20a42b8859b14b227bc25b8157038a01c47088de10ca2050434483011dca1aa464d8f1114da1bcc2898dc299e71f846bf8cf30cae2d5c23f4f1798e61eb402386d70afa17340518723176a3c2c1aa833d1826251c6338309190a23c4020859314962a1c3e48929119e02fc1c5828113c6363c27d8c1119521e1c6278623066a0ff436f8bfd17f23c5c63987ad008e1b5c2be85cd01461c8c5da8f0b06aa0cf4609894718ce0c24642859314962a1c3e489290716278c6c784fb182230346548787189e188c19a86df17fa2fe478787a718fa2e946af82291666393c32b847f16c60c5c1fc849b0bfa363278bcf170fc22d84789847f0f4e31f432b8ba51abe08a45998e4e9e2f))) (q (q (ReplayFast.packedGroup 6 0x3c1a648c3b11922038430b4e31838a38c43444d7d9afa0712756cead038941c60e28301072541be0e284f10b0941b6160880d0ce2144a647c2c1101a1fbc647506b858219c40a04e7f862e39fc4354e9b9d360c5a6f3c31707320caa787c3ff008220e44784e1787fe0d5470b8f0e9c370ffc0208e170ed137c66f883fe9bef37dc1ff4ed786aa14e476b8a4b00c938661aa80411c3212b26bfc35509be3c3a5becb7d06a93c5e78b833d06a9392e0b2825b1afe392a64dcc9b05020592747c25b1d1e386a76fc2d910463b7c6f34e1385b2384c09a5069806a1a22833c47f0172195c42d4e499c9211fa733c0b90fc2399c42d4eb99d7202e25bbcb770c1a14e2832c7950a71418e3d38a9f017d3b3e767838b0f4d39360418e4d1cb13a464a38e91042931ae4a3886b18d617f2715ce2b128d41864a380530129417e4cd82149cc7398c10a505d8082137c3b4505b808224644784e7b90d6237c0674add95ba39ea5a8c7b7149a2d4274fc7b714ee3a7a65ac7b709c232d282cc7b7009d415e3db8a80a0ab1edc44a50538c3a1bc45a850518c3a041c65a504f8c3a1c72826c61d052d412e30e8256989f055444e8c4e982b05542d88c14a0930554564504782aa19aa822c1550e29410e28b86d50265410628b81e118292f8628b812517c133d628b880719e940fe28b803ea07b145c1b3503b8a2e123a81cc517092940de1dc831902652b6e1dc86ad15b540d61dc80d519e940ce1dc88e6a0630ee440e502f8772031a583c0df11662c1a816c0df05da32d2815c0df048940a650d80dd16a1334650d85b919a12cbe50d897f165d409e50d83e6a04b286c1365023943629a2810ca1b0de9407e50d83469a2b16bc1318d14a03b16bc42f8be0978316bc2c88bc0a03716bc2278adaa03316bc0dd8cf4a02f16bc42c50158b5e0a82809c5af139540461ef8623189d403e1ef8507026540361ef883115b5402e1ef856ca0130f7c0f5500787be06ba802c3df0e81400e1ef8482a0031b3c4468b509dfb1b3c1d28efc9fff1b3c13d8b069ffb1b3c1b28e9e95b31b3c42e8ad89ff71b3c4504ff98d9e0e527fbc6cf12d13fd636786d29fe71b3c21d4ff18d9e151a7f7c62506822d427f6c625002e33427f5c6250d922b627f4c625123632d27f3c6250e213f9631289fa9fc7203415183249fc3203424885129fbf203451b8c8e98e3293c379840d02e13be652786f31df231c27eec86312fa313a7edc863002230527ecc863140234527ebc8630bc22f827eac86305762f027e9c8630dce33d27e8c86311493f3e43184c49f9b218c0de4fcb90c61c0a6e8c77d1ba12db62d68b6c9f9312c45a84fc7956a33427e2c34d19a13f0e12a8b2e9f8314c45974fbf95763bf27dec3d31df93eee4d18b069f73060c5834fb78ab62c1a7dac0551d3d3ece2e18cb49f6301dc65a4faf82be313a7d6c351189d3eae29a8c4e9f5302ec0994fa7921230527d2c6a71a293e8e2228d149f4324f45f04f9f83822f027cec68717813e6e4f08bc09f33023c56d4f9785c62b6a7cac67f19e93e4e46f8a3c9f2329d43dd4f8f83da278a7c6c8cf017d3e2e248814099232a346484c658a9631927c4c99318cb11446324e5f9a9a397a755cd731d5538866a68e209ca335647284ea39ab23a8a762cd471d892c3e6a18b0e9d872fa47614f879a9e338410185950c653b566b98ed49d33358c74c4d659aca21827c2cd6300093e0e6b388049f0335cc5394f7f9ae61e127becd730e253dee6b984109adb35b40374d5d9aba13ca7bccd5d10a93dde6ae89309eeb351c5154f739ace0ac27b8cb3312d53dbe6a781389edb350c45c4f6b9aca00827b4cd4f129d3d9e6a785e89ecb351c4334f639aee15a27b0cb5904553d7e6b185369ebb35dc40a4f5b9ac605827accd6306a53d5e6a380a09eab35944904f539aca0f827a8cd6502193d3e6b281f49e9b356420e4f4b9ab229fa7a4cd5904753d1e6ac805e9e8b35643034adb95b6135a7a1cd7715213d066a782669e7f353c0b64f3d9ade232279dcd770d1d3ce66bb80e89e6f35245564f359a922372799cd49072d3cc66b68aa29e5f351c0964f2d9a8e0c4a795cd6d03fd3ca66b685d09e4f358c0ea4f259aee0dd2791cd770e5d3c866ac809c9e3f35642314f1d9ab209fa78dccd511b53c666ae84969e2735cc0814d8d9ae61702641cd79082d32ae6bc8058993335e44b14e259ada00ba737cd5f0d1939866a1828298df35643e34c759ae620da765cd4313593a7e56d88ae9dfb2c244754ca59a861582640cd430c953a0e6a1818c9dcb35743394e119aba1fda657cd0701093ad66ac878c98db35cc0284dc99a8607226f1cc011ad2263a676cc031ad61fb2780cd531e012bae6a68aea9943358c6504eeb9a9a3baa759cd591d652de66a78b78991b35346464e039ac6380a688cd771a21340e5d38d02996b32fc65a4dd199da3742774cd471dd12ca66b98b289b972d1c6e54ec997da3b22716cb631c593a5674a84289e1b358c5a48b4d076632ec2d24f159ae60d8a710cb1f19ca2a3a64fc165135624a2649cc7f0be2324c18081c49db7353c4384c899a9e14226facdf50f5a241c10e85e50c5a322476d882904d605042cd8c9f096e38840e24db19a0a35341348db099e72c041288077196e37046798ec5118a20f478a8f0d1bc6) (ReplayFast.packedGroup 6 0x39cc6ff4ddb9bb63d126d6cb891b5a2e0c632cc7115a22b5456b8c64a2ff32dc8b5517d98e618b48be8eba97bb41c47398dfea2fb31fc6098e291ce639946ff8a5920e2324c7278fe09fc72f0c5e38bb51712304c6d687fb0dc2033487e8c871c5239943cf8fe322fa45e45be8eed1f1a08743168e731bfe41c46498f8b15fa2f74638515d9cc63c3a8becc131c5239943cf8759190e2ed46568d6717122ffc5fc8dad02122a6404b917118d245f47018d3922ba41947768f8d043a18b47398dff20e2324c7c58afd17ba31c28becc131c520424732879f176a32b42128b891b5a327c7c6821d0c5a39cc6ff907119263e2c57e8bdd18e145c65da8c1117fe2fe46068b6316ce398c86d8df121ea3b5c8b4d1691c053f8e63f8fe11e0e3ab45d7906915523f8c8b8517b9cc637c28bccc1121f145c66d68b8915fa31c46098e291cca1e7c8b88b27026e32028bbc2e10f1e3c628bace2f20762fec5fc8b831d6645ce7a2832319f145c66098e291cca1e7c85c4ed39f1a3b4c73950f5995a10946398c9b193e43d45be51699a7245725eecb39026e320285ccb39026e3b2a87ed16d1822303487e515d87fa388c09590491cae13fc6958b891a464574183893518ce190c85c8bdd22d14576691915d1e16316c3218c66a2df45b4608905f20b545b66398eef1e2e3bb487a516b8b323ec28b4cd15217b330485e51679f1e30446098e90a2cb3dd48b1d04d111d4586147907ea2bf30fc0408caea2bb2ffc5fd8f50a2b72ee45db8fd2a2b330246f8515799723d928aacc870c79454e5a08b452282387a8a8ca8b00d63a5480c514f9a4e41fa8a6d11714763f828a5caab1e7d45262b1908899eb2ecc5d88cf4a18f3f848638c8ea28f26dc83f5145960238c4645514387e642328a0cadd1ce544fe5dd9010a27b2fa489dc6851f0144e613489911fc23be289bce4d1dda1bb45be84251bea3834705513594762574899ce31191539668378d7d175e322a658ccb11cb144c651490aca23f2e1c72d8ee71dbe447c8818d911b8e32148988dbb1be544c6837913115de136c4968137212644941a151319afa2ebc64550eba0e243aa897ccdf211d44b68908c8ca2573b84894d08f224f1f6c7b651259dc23db2891cce11e5d448680683baa23f36ec6f9906f1b2544767b687db2237337c8475119836a423a88bd0711b7944565aa8fc0a22738347c69063221e43fc64f511194b2057466f908d0166423a887ce0d1f1a418c0078c9ea21b41c4647510b97c644266938dcca20f41bc645510597ce349c6d8510395a22b54880ca8b20f53c5e7778f171dda3e346fa50ff95e632ec7d84e978ae23a5a87ed05f1bed43ee6c08b671b0943e6731905ca1ef36ec6f950f59f1a439a879c8691ea943c68778b6b16d22d947c88e2b1bce31146248e48a1df38ec5b58e5ca1db41c458090eaa1a32d3c5a490d120c53ca65a48b4b1e561dfc79450eb9fbe323c5d78e30a1d32c046be8baf20de322a873c21d1cb618b470090cea1cb31fc7ed50d9a1b23622871cc8b21ae2c048348dbd18fe384c718862d1c01438686b8b0120d23f7c7f08e3118fe437e6ff8e1321a943765b48b6521b73ae473890d9988636125c2cadd1ce637fc5808d93219b43347184ef99df22e14379870f02e12e165c08b85192d435e7838eaca1ab18b473950d39a3e4212868c177165a2662867cb01192543368388baf1b792c0e5828b031d2a432e1248d7a9c772da45b285711c7543268648b03160241c47188bb9176e2ebc6428dbd1b8d43265818d931916431e5d98bb11b8e3212862cb0116063be47188d929af72a2c0358d7a9d8318ec6a18b431d823aa445c4e5f9ae6397a6f6cc371bd936e66a18d4d1b713e26035852912e2293c2068f8898cb01ac29489710de6013463250c399d6354c1f986129cd715246ac8e6a9b43350c61d8da09b6b30e45f48db4a183330450d86030e2d42fe2d789d901a142f61ef849d01a1389e5b7886309fa389a78dc8630eae3c6a85dc8630ffe034285ccb6f061a389a85bcb6f0162389a85acb6f0d9a389a859c2051e353dc661788891ee142c633d80d09df71f445798efa9b572fb46a68d27174634146a1870d0a5e249c6d582c89d6f34146a685491d6d42be5d48d45063542b66ba8196a157355c5fd81a4a1532c7c6a6879aa14f2c7c6a68a8e9b672d146a98db2a14b355c09850a39aaa03c2749cb4f1d2542866ab8216a13f35ac5a58542a13b35ac5a5862ea13735a46008634a133351457c8902a12f33ac6a98798a12b33ac6a9806ca12733ac6a9842aa1232c7c6a68a8ea11f2c7c6a68618a11b33ac6a9824aa11733ac6a986129ac3358460285aaa113354c5fb85969bd735c46f550879ad6300c24650859a0a353447c4dd79a9a375a841cd051a9a27b26e6cd4d1a0a3732840cd4d1a0a0b2283fcd4d1a0a16826d7cbf51a8636ba6adcbfd1ab6301c405507d97fa356c60382b699f72bd428b85d519f541ee035852912e21c3c7c44d03997a218c3d58d0299672bd443183f519f52bee57d8cb29a6735545fc8d329a5f35545fc8d2e9a6335545fc8d309c6f2d3c71b5079966626943e24f61966609f43e24cd599aa18944ac8f60a0ef33542fa8f60995f145c3158caea0eb218c3d48caea0e710fc6574ee382ce32ba6f2c9071bca077a783c9071dc6)) (q (ReplayFast.packedGroup 6 0x2e144da8af11fc631fc60987fb0dc245bc71491ab1cca3bb43cf82511f1a08743168e731bfe41c46498add1fc12e1688b8ed31bfd2b767748b1516723db273ccbb51cf146368c2906b1b5a46346efcddf235643f26efceed1f1a087431690fd1fc631fc6098e291cca1e7c1288e731bfe41c488b8c930dc2377a8c6d18518e646148358dad15e2461483590fd231a36b2867cc7f219e445c5da8b7c98e731cc63f8add1d762e1410e8f8d1dda2df45da8eb2995b46ac6568e72a0d746a45548f8b20d641c45da8baf1bfe41a473ccb011cf1465673a84f51c1545e673e9088a28342246ca916097fb391475a4af9996e2bb6579916a9707070c7744b89967209443cf8b89170632047308ee915da179c5778af91f11377e7f08c81162a3ba25fdcee915de070c12451af9efa36dc8b04e7996fa46667398cad9dda18b47c6821c9fc73f8c65651b5828e438a656cc7f222e3b4c6ff4fe39fc645b46398c11182630345da8cad16d643f48cb8e6316fa38a47768e651f1a296410e862d1ce637fc8388f8b236a126419480cd1e1e3aec0d59198995b2ed46398c7f195a39e48d78bfb236a033475d8b851bbd32b65da8cad084a38345e38fe31abe359c6398c7f18262ffc5fe8bf9190e38a48d78bfb236a126419480cd1d76450410e8dff1f1a41c47768fe116fa45e44d48109012e382c7368c9f18d2194c7018c6b232a25028cccd5318fe41c47f08ce1233242525fdcf8b20e237fc5da8baf1e0e3ab48348b011ce618b410e8f8d1dda465c5be51b5a35e3f8c63f8dad236a445c6ff8ed3a1fa465c8d58eed1da546d66b3916d18e631fc6088c13181a2f1c5e191b5190e38a45fd8759232e398c8d58eed1f1a08743168ebb1ce61fec3708dff1e1e41c47f081091532025c8b84bfb97862f1c5da8d5f1ace31cc63f8bfb17fe2fe45c18c87236e304c7148c87176a32b42128e0d178e357c6b38bfb17fe2fe47c68eed16fa46c47c68eed176a32b42128e0d178e357c6b38c7f17fe2fe414689b5023e382c8bc8e7514761fec8ba9141128218546ff8e0320e2327c7f082ef118a31a46e19064a363467c15280cb1c7e395c7018c9f236240545da8cad084a38346b38c7f17f62fe45c18a3b0ff645046ff9071229a20f48b98e0aa36345e445e8731123e382c63591b118d146de10e862d1d7639cc3fd86e11bfe41c47f091b72372304c7148d5f1ace2fec5fc88bd0e62042454c809718d631a48b48e4d1ada0fac6ed51b9a2f246ac7768d6d054a032c80a8e3f1cae380c64d883d22e644da8dacbc7176a357c6b38c7317f62fe45c18e79236a39e47838ead176a32b42128bc7175e357c6b38c7f17fe2ff47c68eed16fa2c045c290690ff61b847f0916f117a26d48dc51b5843a439c75d8b7d0ff61b84776916f117a26d489b8d6d054a46d406551b9821239b28b4cbb5195a10945ff8bf91dda327c8b49064a36f304c7148c871abe359c5fd8bff17f2065414689b518d645e48d5913722ea25043bc8e0319360bbc4628c691dae348c1b483eb1e8a344479c8337126a34d47ee51b187d63d128d7cfe322da31fc6088c13181a43f48cb8e631c5246ac7328eed14b23e3410e862d1ce637fc88b8c93235e28ec8d88f0ea36b405471f9173a2e63d226b6cbfd17f231f47674dc39b86102c6b651b38f3e2d0c57881371ed946c60d5919aa33f2ff45fc919ea35f296463f90711926393c7f051ad9eae344c79c51ab990e37ec5be51a99e0e3ab2822d0451365469e0bf8f80a34b15dc1f1892321b532963c78f12990332045938ca4a34745b48b38c131cca43bc7148e731cf218b410e8f8d1dda2df46238c4b1d2d468663f8b6b21fa465c6fd8b7d1dda3e3410e862d1ce637fc88b4fe3a1fa321c6fd8fe3234237fc739862d043a3e34776918516f9468688b8c7ea33f31f48315193a12a2cf47398e1ea32b38bc1f591949c43461c6c44eb398fe39cc6ff9116a31339c475c918796c236128cecc992111466e59b892d212532566c28d809fc72ed45e38fe3192a1264194919b21fa46746ff4c959fc62ed46398c7f182632547838ead175e41c46ff90691602461a64acf8b1b5a325487e8baf176a462264acebb22822e1410e8dff1f1a324c7768b7d1cf238a4732879f1672463a8cecc87230d466e6398c7f1826433c8388c931fc2466c6b38109141e466487e8c73182638a47328a59233a304c7148e6514b2057465684251c1a32545fd8bff17f23e347058c9f1c0625047178eb30a221c347a28d6f1c42387c72791409d673e346098e291cca23ec7068bfb17f23acc7a6852f097210c46b7919320c5467610e8e4f1d75466e8b791791c522df47328eed14b23e3410e8e4f1d7546668cb90cf18e62df47768f8d043a2cdc75d5197982230348bd519597f62fe47a685111e89464e6358e7523232d543c78de8a31f04dc6405183a2da459c8779182a31b304c7148e650f3e2d0c730518b9876397a8c4cc131c5239946438c7f1b2646247188dff1ce618b410e8f8d1dda46145be51898f3e2d0c09b8c80a30b30446069184a30f2ed46088c0d1ce618b410e8f8d1dda2df48c2ce631be1460e5da8c131cca38a47398e790c5a377e5be8ddf0439435e8b6916718fe2c0486b8b8521c243bc8348ce10f3e29647c58dad1686422c4de8c80a3032ebc63f8d931c62) (ReplayFast.packedGroup 6 0x35f46dd8df2a3eb476c8fa91e90e4a1e5c5448ee11a0a349432a8ff71ff240848f78e9323b21dec1dd8e531bca3f346d391e5116e1c1c7ab8bc7196229f465d8ed71fd235547dc8137223e3a3c6ad8089045231f45998d5f165e0c3c70851f595162bbc6098d7d1b7637ca8f6cc9723f2470285dccc121752e1661d8b84a23f04bc143900ca1ef43dc8e451fda3fa3b7c72d8df5237a46fc5be911f23da47d45458aef23b6136c6be8dbb1be5447e76f8e5b1672447c6bc91dd15162bbc8ed84db23d547768f489910caa2f8c6468e5317c619546928e5b1bea36445c388b7053a0b544a08f9b15162644646877b1b4e47747328a590f3e2e945778cbf19d62ce46a48bc71cc23db46af89bd10ca422c7e08cc916663ec46aa8780a3bb46fc78b8991191a37741938d2b174a34143bd91e523ba36a467e8a8b15de2ce46a48bc71cc21e5c0339021209e47646f28f990ae61c9c7eb8c411f5d3e663838d05132232343bd91e51ece1c1c4c88c8d1bba0c9c1dd90051c8636a43bd8d0523ba3e641be8fd7187e31047ed8a231f5d47f672d8d911dce2e1c64b91f9238147ee6e291c8a3f3364c8fbd0f720dd47d68f491f397c647c64c88655191947be4c88c8ca3db37d46c88b870ef628ec7ea51eb9b8a35f28f4cdbb1921479e1d98fb0a3cb30d46178fd69f333d5c6ac8f9923ca2a2c7ab8f991ace355c51680b51e3a37e46aa83b319363d7c69f8fdaa3cb30ac51490aaa3c72ebc8e4915d1be53e265458f88a3c30ecc7f451df98760dcc78a51dd9abe22f4182837720b63a3c89d8e331c5530464378c10a3b72ce488e89bd01663db48978ef500cd476666b90c2a3af0de476d51d59bce38e28e9c15d1f6242446aa8d6f1e9544765778cdf1672422c1a190551dc244728e8d05b0c7a417c6048f0ea39f0c5480651cd9b1e37928e5cb5916be3f128e4d06f1915471e84591c58efe42328e1cbe719a6337c6d88e1ea383440c6e34ef9a2063be28dfcdc521d146f637684251c1a3b3c8318eed1bea2df48748df31cb636ea8aece5b1b7530366a48c7e98230c1474150cf82ba1e7c59c90cf21522cb43ed8e82a2db45b46088c0d22b943fe00790fea37739d46edc86f1d0545a66738c68a37315d4741517387663a128a6cb1f02ba3f04106908ea02b342c76d4dc3914e42028bac47913863a2c8128f12a363327c7c651b799ca2d0423e9090a2e333a41de8251145e11647b18ccf1e5d3ace672908ea3672d0405b9090a2fb339c3ef9090a333025c7974e8b8aee0f8c7454b8582b6172c78a50d78aee107c7894f2996922d3c1374cc7998e33147e051a390de1e3c70850f599c2422a581cd972109467e170878f0182384273cc1f7118e3a2a835cceb0f3e296476589bd10ca41aa86cce9b0706171c86c51839d3605fc04c8e20a3433a6c35c86431c4132b64168d84a32b38348ca8f8c97f339d47264bff987246a669a8e2695bb21bc7654c678dc62d5c54d8c66a34f0b8478c4ec39d863a6a633ccef1ba13b0e17882751c4145be08c8d84a30346046e94bfba23602cc8454d6d93ca3a62867c8fb02ba37a414a90a899273a6c22d85591c41377e8458fe3937a3db26d6caf1051a3982835d08b198e3f028c0cd8f1c3d304e59c90fd826e3db2639cd451ecd46362978dc89da73cc458c8ee8a32f02640bf8369231131fe63f9197222e3b4c6ff5197a32e463419480cd18e643f463f8c131c5246ac7328eed14b23e3410e862d1ce646046ff8e4f20e23f828c2cb3719c242525c4ce0f1e6d463663f918d222e3b4c6ff518da31a2e248c2906b1b5a3f8c5e387fb0dc2377c6498ed31bfd377e5c4918520d6377c6d64c939abe2f9459c916d22ce31fc60990711926433c7f081371dda3b3c6b687f31c122fec7328e2922de28843988e8f1c6630ec7618685234e319a5fdcaff15fa1e7c1288bfb1ed92e2663f8b89175e445c7698dfe971331fc5c48add1abe4614639918d20d636b459c86ed084a38347f191a918fe2ffc5fc8bb5178e32b45e38add230a31cc8c6906b1b5a28ec7698dff1926433c87e8d5f1dda35b43f98e091d9e45b46088c13181a38a47328a591cc63c3c8cd8a210e6235e474791a118d532b66568dff230639e43cf825114b241a48c08fe10c5a338410e908b1f1a467c4de8eed054a032c5be90171cae3cd47b691231dd22bbc65c8b0321ea1dac8d18e029713445c7698dfea34709e48324cad98fe41c46498fe115fa2bfc09b892d1c9e223c760904d17f544ee61d913aa3431a145f48c3b1f012b768c28c7320d636b47f191a9155245b48b38c7f15ba2ebc88b91a11bfe397465691a3171231fc5d791171bfe468c4f78bbb1fc625748b78f2916fa3bb47c6821d0c5a39ca5c4cb8920d92b768c2906b1b5a2ce48d4916d22ce31fc56e918518e61bb42128e0d176a435c5da91851fc628ec5c29183195a27bc8b78f2916fa466286bd0d716fa3bb47c6821d22fa43f256ed1171b7a46846ff90691cba468c3cf918e970b41ac6098dff19262e147328e2921f92e166d681370f3e3202740c51d1d0146368c2906b1b5a31fc8c68b85230a41ac6d6918d136a3b4c5a18af11fc631fc6098dff20e2445c6498add1bfe46cc6494add9cca38a48b78a3b1fc22b746708b1b162a422c8b18ee895bb3db47608067162e41347744b8598e6)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec703521f9f1a487c7768b0116d6486c8788ce5166a32dc5678425218a2ebc88b8ef915de44ac7778f2f141e21f482d50c596022dac90d90f119ca2cd465b8e0d21c62ec48628aef243a44ac797521f9f1a2c045b5921b21e2339459a8b01159e487c5d791171df22bbc8958aef19ca32dc5668eed1dde3dd479789f7224a05647f28fe910fa483a90fcce5166a2c042128e0d21c62ec48628aef22562bbc6728cb7159a3bb47778f751e5e27dc89281591fca3fa43fd920ea43b3bb47778a0f0ff6416a90dcce5196e2b34128815d1eea3cbc6c789f7213240a44c0512b9386198480f912aa41f416c08490a2a10f2f9465b8acf1a8e3e3477684251c1a2ed45dd8bbd177e300c6028d8b191637cc7398dff1c3e38c488b8b3519ca470477c8c9718b62bbc2df87971512019c900901f1fd241346e98dd524223b147ba8d171c16359c4fb8d451712419471a90f29cdf46fc5be8dc51b152e2649b8abf171145de362917698b72ce457781370b7e3db287ecb3915de43f27f6cb5916be3fb2581cba30a5e1c345818dc89ed7336c1d68f74a4271e7c1288fb1241739841f48f2ea09f33dc86952059a3e48125fdcb3502b214ac5fd51cf9526473a81cc7dd1e5d360e7328571082638a46c18f93188a31245b38e4895b72a746e690459bba3b8a734c5711cd12b4e6188c331d0e411456951e39cb6478a8ffcb3519ca44628a5ccdb075a452a902d20521a53c3e8429205864641fa90ccdb720fd42be6448edb017a42ba8f1d1e3175e322c837915d1be5478e77391e31b222e1c87b91f92382321464b9219240a2e1c6c88ee723f2470464b8c85196e46f487b8ba51a563c3c5c38d911dce47e48e08c9717ce32148de90f7174a46fc6fa91ff0c6e2e3c5c891371a922f1c24c880f23ba379456d8b3719c232dc5be8f17237a393c496916314b2054c1a1916513ee283c41e8e651ff2415458a8b191dae326c88d9091236e0a546b784e90e8a474478c84131d1e38cc61d868518da17e44ad822d1b4e1e042f9808118663abc238903695b735f46dd8df2a3ff46f45d291bf1bea352424c91dd1bca0de48ff8b3719c221445f38cb716fa3c5c727892d22c629640a9834322ca27dc7328ff920aa351458a8b191dae446c84882951f3244dc50791b709d21d148e88f1908263a3c7198a2d15b636ba8ffcd7d1b7637ca787d1e91a922f1c78782690caa341459b885117ce37d48df8b7d170e46f4496916323fe45944fb8de51a8a3b5c68c8f991b6244dc3bd83bb107a3f346d391e5201a326c516847b1ab63abc61f808104513c3e6be8dbb1be5481676f80cd21ed486677c9219240a3b7c5f28aef167232dc8de8ba51a5637d48df8b7d1e2e16fc609879f0f2e2a240338e65203e3fa48268d55240e379414283791a2e2f1c5e187fb1e1e2e445c68b8b20722e2c5c892051dbe32dc2df8aef1826019c82692071bca345c1428a891fd235543cb901f0e4a3fe47fa813717ca2ce45668df5237e2df48de8d590a9247a4672908f21223b147ba82951ade359c4fb8b192142413c7a28337110e36746d38fcd06f237f4743920aa07344dc8f08c9b242247a468290391a0a0de41428be5141e484c2ab8e871c52474281ccee911e63b5c81c8d171b3a47947a989011ebe343469e8edb1fba3a7480980ad075e1f0462d8f6aa0731dec2ab84870eea41fc74391d71ece343423890391cdd3c3e65b92071bca345c1bc82851fd235547f28be51bea46fc5be8f171e1e345c1bc82851aaa2f946fa8d9119ca42447628f751ade24946b389f71a8a44dc8518ed71ac621a47a684a7066e221c73e90131f9e388c803911f21123d9c6b090f318ae421a787d1e91a0a434c3bd83bb1bba3f346d38fcf1b3a479474e84a71c5218f47878e9d06f235546fa8b87237a48347748d4511e63d9c88f8ed708e2356c7578c3f04513c3e89b91e119363c3c7748d4511e6475c76b8d0d241d48666be8dbb1be5485632a8d0517462f9c29786371b922b0c00981e31b5236c46eb8d0f23ca485290bcf2f1eea27dc84c5215834e009c60a52098f02482411451259672363c84790990fb644943134e6f9282483a7a9cd9d1a2e3d6c6868d3d1db63f7474e9013015a0ebc3e08f5318b7316c8445039a072410461f83890f0208a43418e6ea42736748f28f0f1c5218f2908cce521222494762504f9abe159c827520f9eb624047af4f0f9ace283c7ad8d3f1e1d48366aa8b7d1ace48346b38d551e2e04244628f0f1dae009c4348f4ca41b326c7ad8e031a1a37e44a58edaa4173a741bc8d55196e37d45be8b87237a3b147ba8d6713ee351476b91d71ece34342388f5b1d5e326c61f83b30f0208a489b92098ace356a903ccdb0b2a3dd2902caef1d8235f46dd8df29d8304dc4968ec0a4073d4c4808f6aa40333946c78595203e270c7ba51ff922a16548b24f998a5e21a46e48adb95b6004a8b1cce11c9e458c762504f9e323a3a8b2cce122ca422a8f1d1fd23c6396c77390f723f20ca477c51dd99be2cd46c78ef3218547f672d91f7a3ee3f7a8f1d1e31cb647f437090f6a3eb22f48c751ed8e0e475a8fed1fd1cb63b7c8de8ee71b222e1c8f68a8b15de47d45f191e923b6136c6be8dbb1be547d687b8ba519fa34ac5458aef197e2b448df913702de37d45be8ceb1dce2ce45c391f509b6) (ReplayFast.packedGroup 6 0x45148b1821b0caa21445b58be71a320dc46d883bb0a3237f474e905b1d0e3d9c71583072255458e6e991d914b243c428c905a9cdb448c91982511386387c71d90f12042195413490c3211642546e98d511a3236c41dd8da91bfa004c7438daf1b92418473f8349108a416a90ac6ed084a383470991e31f1a3bb473791e11d763384915862d196e2b3c8de8e0b242a2ed45dd8bbd177e30046018c05180e313464591c11ce6325c6ff8e6d22c638c290acb7d16d643a47398dff243e485470f8fef17f53e6631b8ba312963e62833cc0f188a31248eace4923a9399e2b88b6916ca399c62190669ea330fc7ed52299c6a2df45808e731bfe433271acbb51c02445a895d0dd1cb948564289214a3c348ac37684251c1a47840a380cd21c547868de922b17462f9c37684251c1a384c3168cb7197e2b3c8f18f8d1dda3bbc5be8bb517762ef45df8c011806301c6238c4b189a362c64591c11be639cc64b8dff10a238c48f08bbf159e2ef48e08c9710a210947068e130c5a39cc6c58c4d1896311c6038c05180630045fb8ba317ce32dc7c68eed1ace39b41ee883d20ca327c89592011c3e341468f865504d2421471a8da10ef60eec0098abf110206e46ce92291c463724701847b14123d447d084f70ae646728f0d1e110a239cc6f98ba317ce3bb421286370a5e37243b88ac3002636946d38da90be630fc8728a93062a473c8698f791a8a387c73a8ee9166a339490080c1138641346e9901f1296423c83280b31ea9478689b91e11b1637cc65b8cbf1dda3bbc2128b3519ca48047628dd31baa094423c89c30cc21f748268d171cca407c84791b701661f6c910921d188e312c74b88511a8a2e344a58fbf1b42419473f8e7b088e2d8c724521da43a2cac7f69000a3c3387c68f865504d242146d0877b077637746d481b91d3a28fc0098abf1b92357c3968e750182478406088f30112097477484791ff23bf40d08f18a3c341948f08b2d164e2cac5708c991aa2375466d8595240e094423c87dd1d2e3bf47f682e11cba38ac82d4c9981823a748448d79193244941288479138619843ee8e97204a415c78e8d57201a35144a58dd319b6213c7f68efd05c221e482d8f131cfe3e428f0c0c11b3a362c6f98c4b188e30146008cb71dda3bbc8f08d511baa1654903825108f23a5c77e82e123a2104c7168e5ca3c3422464c8cb7224a19843ee8cb523c2355464f89a11c0548ce65b8ce51e5e400423c521fa46245145dc8bb7243d48c65d98bb1243f470464b4fc18caa4812892d2071dd2374c6a283071ecd48867c78f911c72483e6048df6a43b30146008cb523c2355464f921d054a032c8098e5723ae34346858f5ea43b31346038c0117463bb47778c7d04521be461f8e331c5637da7aac0891f7d44ae4288d8b1be6312c6238c0518062f9c6e98dd506f2345c4a5912b2452121c3b686bd0a3e3d9c70790891eaa0c1c5c88da1193148a66268c05180236747ed80811c0544ae4a5847b08e23d547b3904708bd421e65b87971512019c80f8fe9209a4842736cd6710a22e8c5f38f8d1dda10947068e0b0c6e14bc6e48e6d0ee22b0c00988c51c46369c71f90650be621a461f8f511e8e308c8724e359b5238d48698b91171a3d52915c6ed084a3834709862d196e2b3c56691e31f1a3bb4737922b0dda10947068e130c5a2b3c8f18f8d237a421c8958b011ce637fc8668ef91a922bbc59c84251c1a384c3168e731bfe2dac5b28cb7197e2b3c7c6922915de2ce45b58b651c1a32dc65f8acf1f1a2ecc5d891c1192e487432a8ba515de2ce46828be517ee32dc2a492050ef60eec6ee8da91f9a369c8f284a7241e1e7c1288fb11cc23db46aa8d5f10de39d4097911f1e9235146b38ee8a41f3bb47778f8f20c22afc5d28b6b16922d2c5858d0517ca2fdc71d90f1241e158c2b992211f59483e68f8be51dda3bbc7079089178e416c6bc920f174a2ecc5778b391dc232d47308d550e624494904520f85fa38943988a21241e39fa90ece0b243a1e7c9098e611eda33141bb88651f82414c83c521d96723e348788aef16922d2c7768eef243a48943fd905aa45345145dc8bb72382325c9138e0b24521e7c9098e611eda33141bb88651f82414c83c522995de2d245a58eed1dde43c4914922510fa416a843c6ed084a3834709862d23c63e34776908716fa10947068e130c5a39cc6ff90e91c3e352490f522b9d76338459b922b159e2ed45dd8c8b1ce637fc88b8e311df22bbc760522b96fa2c045b58e731bfe433477c863b15de48ac7978f7513ee48bc7b689bd21ea40040a9522f966e1c943cb8ff32042430c84c522d966e377e3cf8a591bbd48ae59b89c30cc240847708dde9d4715247518e6b21c948a67778a0f10fa416a913c65508d2063c59c8be51dda3bbc7c78549240a0eec6fe8e87179a447c8e78e7510de3db43cf90ef1d21489645e8e611e56488e81580a69e1b0ecc786902d00f548866208fa0a41f462c73a5125987639fa895cd1f17ca32dc5678d471dda1bb42128b7d176a2eec5de8bbf180230146c58c8b1be639cc6ff91171c623be48e08c5b15de16fc64b8a8900ce3fa432a904d1aaa481c6e98dd5171236a47468e5721a648145c6913723ae47846868d0b1ebe327a866d0cd1b2543166b38d9d1f9e3e34776842520ca37e44628c9f1c0f)) (q (ReplayFast.packedGroup 6 0x36ec6f98d7d170e36448fc91c1190a1e7c6a490fc964f382463651bd9eda2c6c84550fb96c643ea734c4db2171360e6c18b631cd148ae68f8dcca3c7478c7c68eed245639bc8de86ed084a38345938bb517762ef45df8d8b1be6371c5678e130c5a48a473991c11bfe325c7c98cd31a4a348468d8e1f1d76374c1f9911d1df236840ae8d8e9b431ecc4288da1161631346258c471f1a3bb47778f8f1d2e3a448308e7f1b1e3bcc73c897296532ce46c68b29165a46e2749ce931f013bae66c8eea99a30ca411790e29d8f193c7634e939d4a422288ed20f22393bae4e98eea9f272c9c5df8bbd23c63e3477686ed084a3834709862d2452470464b8e731b8e362c6f98b0b189a301c6028c01245639bc77791bd1f262f9c5d187b310a23a4c0ae8a5901d60aa475d8b3719a22cdc66f911b016635248454cd19c3e19546468b030ef60eec6d48e531a9219dc89b8da71b3a3a7400988b723b237246e98d5f0e0e40346ab8cd1233a3c746aa83b30452327c61f8cff1ebe3f6c68690ae99a337ec8e84e93977e2ef4776862d2452470464b8e731cde0aa475d8d491dda3bbc7488c4718963a5c3d988511b4231347c790611cfe2e8c5f38ad1159e362c58586ed084a3a4c7768eef1d22311c6258e971b4231347c790611cfe39747158ba317ce301c6008cd119be2cec5858eed069246ac42290951d4e419a668cdc91586369c2f98c3f1bed3a4e70f8655191a2c0c6d48e929f272c9c6258c4723c63e3477686ed084a38346e38acf1c2618b49148e731df237fc7c98e971a921e7c5dd8bb521fa38c46454f93964e478c37684251c1a384c3168f92a15f30ac7b4519f85ce44ca749c677226e004c8d58dc90ad61cb473a9029067200dc749919f1f6d419e37684251abe1cb42978e75226e1e3c23e8b28a41f136c8994e3d987612a46364e91989a312c6238b6316ce38f47484c11967230428ddcb391abe159c8dd4f939f1a3bb47778c4d176a2eec6238c4b1f263a467c78e911c56483a7c9ce731bfe3e4c72e8b6316ce39246a4879f21fa38c46454b27a3c63e3477686ed084a38345be8b27219148ae8f18f8d1dda371c37684251c1a48ac5938e13176a419a801cdd31baa400c74e90aea2af20f48ab4eb19d623b6a8dac0cd236938e679789f71ee9419e3168e01221946ae77791ab23a144a659c8159151244a2593d1e31f1a3bb437684251c1a384c3169229245639bc8de8b7d159e10947068e130c5a39cc6ff90ed164e2b3c2128e0d1c2618b47398dff243e43b45a48b4b1f1a2ce457790671c7210947068e130c5a39cc6ff90ed1a9210947068e130c5a2ce45778cd11d7639cc6ff90e91dda3bbc8ed8e1f1a4a2f8c4c88655210a394c45b919d226a416c878879f242a398466490e49c7338e490e8d49244948767068e130c5a39cc6ff90ed15de487464f8237190e3bb48e88eee9c732bbc59c8b49169610947068e130c5a334475d8e3915de39cc87489911c3e35248ed4e399c7243a46f98e7319a6332466f8cd71e1a387c6e98c9f17c61954842870719fe488271cce390a9a489271cc4251c1a3bb47778d4915de384c3168e731bfe4854878913520b5419e2128e0d1c2618b47398dff21da3e347058d4915de2b3c7068e130c5a39cc6ff921f21d23bb477790671ace220c4b286e5193e38e465d8aef16722d945a48b4d197e332c6628f27059627cc34a8ea121e23b8482d8e611eda1cc44329079165d38e671c8d251a42387c8ed8eba9c7305bc5778e0d1c2618b47398eed1dde3e3c90a90f120b638e47768eef21e232ec6508aef167243a45b58b49169a379c7338cf11e4e27cc34a901f1dc239847b68a210e621f6c7f98df6a0cf2b3c7068e130c5a39cc6ff921f02de2bbc59c90e920ce1e7c90a8e611eda334c6648d5f10de3ec473a8d55025e3d242538ddd1cda3aec66f8bfaa0cf2dac5b48b651dda3bbc7c790671dda3bbc71d8acf0c5a39cc6ff921f02de2bbc59c90e916d62d3c5a58f8f20c239b475d91db1c3e34945f18655210a1dec6ee84a71d46357c0ad856723463982593d1451df147161f991c5218539ee8ee877f1de72cd41f98d8f1de642328a2c329045e45127dfcb6b1cce379a90eccbb1e19488672988b71ead3d566fc8f58a1cb0fa47d85135960244d28cecd671dda10941bf85c520ca327c532912b99fe3d5a668ce731bfe39b271cd061181e38e27f9ce751cfe423c61f8e5f1c3d2fee70f8be322c7195484251a39cfe39d43928ff9234539b637085fb22894856709922d1d7617ec37090e29b8f1bb42128e0d21922df45de8bbf190a47049148e130c5938d671a8e130c5947068e08ad71b8d43268648dff1ce6384c31650059d3a3d9c1839004a3c32cd484850ab966a45f2802d0051d3a40347b38c2b215548ae37684251c1a384c31691e31f1a3bb49148d49237a48ac5d18be70dda10947068e130c5a32dc56791e31f1a3bb47378eef1f1e478475d8ce1166e48547368ce119d632dc65f8bb51776322c7398dff1c62393c2958fed1fdd39b65be8b6b21d239cc6f98dff243e21447368acf1ce637fc90f90e91be62dac59b8cb7197e2b445668eed1dde0f7422c883d141e41948b18ce11fde2fea8b1ce1f22c62dac5b28b01166e3384675849920b643c41288a591eea430c84c89811fe6430483b8cd0a2c7) (ReplayFast.packedGroup 6 0x36a40098dc917aa2f7c74550599d7633ac6708b0b1c9d3ca65f38f2921cb37246cfc0131b3e36a46eb81a721c93ca65b58d5f097239fc5aa88451e5241648c2523399c233ac65b8f8d1dda43a46f98e3b16d621442128e0d24663e4458591dd1e5e3dd471c8e0b230a374c04b8d4520ca18dc6bc884506f23efc4348e7f17fe3e5a71bccb715e638da8d1ccb717ce2bcc6af84b9226e16645079175196a35e43309089240e3752745c65521a636a468f8cb71f1a3bb45be8c4d1dde3e3c8308e5d1c56362c6f98c051802478c5798e8b0caa434c6d48abf0776402c74e8dfd0ef636746ee8d1f196e3e3477686ed084a3834709862d23c62bcc8d18f0d19b6374c6ea90890c82309c6868d0b19323ba43308cb51aaa3d7c8874f0d996e3bb47778af31e1a327c7978661196a35546fb80271a7e41d2745d1370b32283c2378fb322ea35e47458eab1cfd32666a288f31931468e6b38a991cd621a48325057996e21447c68eed084a383467292332402382c6e9863706f23e447ba8e391e5e3514832905710d2468a7c8d00108f1415e6b38a9920ca252c8795175996e32d433082fd1dd22c647984ff3996e3bb45be8c4d1dde3e3c8308af30dda3fcc6af8eed084a12e42188e7f1cea2d543c791751eea38e46a28c99a0ca21a48064ae19abe32dc4288f8d1dda10947068ce5246648047058dd3097210c41bc8e7f1cea2d543c791751eea38e47978d4520ca359c43490f32347406c3e04bfb9c82478a8eacb6b16d22d947c78c0f188a47527f9d1370b32283c65a86611e5d48ce50792329ccf338459e908ea0f31f748914f0d996e370483387dc9ee347dc7b88f0c965f32f469f8fd89bd70e0c2e38e489ee3396c19490f6984f3b6c6448b951296309c7358977215940265f68d050a5e1bdc25c84311b6219543bd83bb1b523f5c6fe90091ee219046048dea9d4336a40098b4d90a23722653cc0f194d3c3678691fca443066468c8f0e9e1b47dc627ce5b21ee32dc65f80cd1dbe33ac6708c4f02a614ac7f69000989f393c6e28d7c961732dc65f852b1fda3fba6d6c5991b5a41440334f09825e3c22782cd1f240a36a45c44fc39f863fa40ac51f7a3ee3e347768dc723ee3e3477686ed084a38345678e130c5a48a477c8f0516722c047c686ed084a3834709862d1ce637fc71890e316163f7c87891e323da313a782d1f71f1a3bb437684251c1a384c3168eef16fa2ed47488c8b1ce637fc7188f051f1a3bb456786ed084a3834709862d24523be48f18af31cde2ce47868f8d0f2e3bb45be8eed1dde3a448144f0da3723b4475d89d723553c167c68eed16fa2ed4645862d1ce637fc718910d159e3e34776862d24523be462d90010e493f9e2cc8b4f16922bcc7f38e411331416682c8342989f2bcc7768eef244b352451d8e61136a416a8f6c79716d640a2585ccb71f1a1bb42128e0d21e238ec5b58b011616478c57991ed244a3524376842523c62bcc6ed8e75167232dc7768e0d1c262b347378eef1cc226d40ca905b189e3fa429587dd0f4a1fec75d8ce11be94896705828d0b3241445388e4121a137d68ec92169b6b363c90b4c4f9abe3bb47778f8f1aaa003c64f8df71a02106407d8c0b1a7e3d6c8308941025639fc6ec8db5189d47b68008724a08f1c1c6908f8d193e33fc7068e0b02de25947ab818906de36748238f591a1a37548f651f7970e364476b91c1190a47dc72d8df5159e3be464b91e31f023b7c8df8b7d215e47a469289910caa2f8c8428e53116e32c489b92250b322bcc3cb8a8920423fa46648e791e0948968dc8d7d1b7637ca90ec203211539ae2538f471cd643960138fa6a42b26d47654eb79ca63adc6e68027208144d65f190849d4f2c6c8f54cb1967243dc67e8cb1237235f46dd8df2996335643cb8a892042419c6588f571a921c1c8ec8de4a0cf2bcc0078cbb1fd142be7548d7d1b7637ca6edcb39023e376a7c0c6e121ed46e626d90fc9cf32ce44968ef389b6422a754ccdf167224b426d908b1d5243f276bce5b23f147de72d91f7159e3e4c77c8ed71c82478a76bced71be6396c6dd4ed7970e36447c991c1192e37d472d91bf16fa32dc8f18af3190e18f46be91c918b616fc7608d2b1512019c76f8fe9209a2f946aa8599001e481c89b8c9b1bca34041bc82851a2e409c8f48d050a923f043bd83bb1bba36a45e387fb178a3f3c6ce91e51d3a129c55f920d21123f747748c5111e63d6c3238ed69c6f166465a511d8ef636a48f28fae9fef3d6c7af86471bf1409672d8dba9f872ce47308f6d074e1f6c7e18ef5211d409e68b828506f22df45798cb718b62a247f4800f193634042cc91371aaa2f94033904d1fce1e5c8139025203e1c947fc8ff71fea04dc2df8b391e2e2b34672908f21223b1471c8f75052a35bc6b38ed72142351458c8869223a2bcc4da80971e323cf471b8b551e261224137511da3a203ec707800d0eda40f47178f531e9a2e2c7434f939cb647e2643cc871bf62df47768f8d1f262ebc72d8dbb1be647227c9cf93190e37ec5be8eed1f1a360c88e8e5b065243da6d0d0ad1ecd447652c8f93190e37ec5be8eed1f1a47f472d8dbb21ee37cc6be8e4f019a3b7a7c9cd83190e37ec5be8eed1f1a396c8fc8ee71f263be278dcfdd18163c6a68dcaf1051a2c3a7c9cc871bf62df47768f8d1cb6))) (q (q (ReplayFast.packedGroup 6 0x321476b91c0a0732bcc81c4c07966e4762872c52f21c944de89b8c071a4a2ed456790590dda10947068e130c5a48a45de87b31cde396c7c691e31ee203ac52c8d49055219dc6688ebb16fa2cdc8ec8d8b1be6374c38381991d920eec72988b71c8221448068d57189a382c2cc8c0123c61bb42128e0d20b239bc72d8f71226e2ed46038d490cee0ca46688e1305523aec567862d24522ef46928b7d14b22cdc8ec8d8b1be6374c0cc8ec91ca622dc7208c4d1c1616643d98f8d059632ec861892d2116332c8d5919d1d01300664f8cff1eae359c8d5846f1e39301654e89c71fb5313656786ed084a3834709862d24522ef452c8b3723b22df46c58df31ba6066476483bb0e0e36a4009877b189a30146008e6f1cb636848894c07a26e416437684251c1a384c5da8f711cde18b452c86ed084a38346a482a90652334475d8b7d1b1639cc70f90c318072cd466f892d2115430e6458e011c6132367028f56976b1bb42128e0d1c2618b482c9229159e3be459c8e6f1cb6478c7b884bf0f3e39045da91e30dda10947068e130c5a41649148acf1df244dc7378e5b208e3dc25dace0b051a166468d90d116fa2ed46458e731bfe38c2823cacf0c5a48a45de816f1ab22ce45c08b7f1f1a2bcc52c879f0dda10946a48add1cea04bc143904717c619546278c8d0e0e1dec1dd8da521863f546018c071ef2357c73050479a922ce4737862d15e605743cf86ed084a38348238d49167239bc316815d0f3e2ed43708b7d1d7643a47398e1f224e44ba823d0e316fa30046028d8b1be639cc70f8d8f21fe3db46e990470fb644bc75d50c39a9239bc3168bb50dc22df475d90e923b2374c6f95137a0b239bc56786ed084a3834709862d24522ef47b88f81226e2df45a58b4f16d643a487190e121eb1bb42128e0d1cb6478c57c8e0b1c262efc7c68be7174237cc3168e73102e29640ae8d49019a3aec6708b3721ea430c05989bd0342374c7338e1f24423a846af84311c2239d2652cb551676329289bc6ed084a3834709862d1ce63dc482c8e6f176a37fc8868a59226e1bb47b891e315e610947068e130c5a41647378e5b159e48a45de8c01180a362c6f98bb51ce637fc8868af91c163e0431b8e4110a23f8c70f86551a92347c5f38fc107761dec6ce8f96a26f3aec7278e31191536866ce865510a22f9c31b900d239e3f6c69f802713f241d47018bdf109237227cbd00b1d3a32dc12884251f62444c6aa8e031f2e359c323860519b63ba46e98dd51a8a473c6d04fe390a218dc65b815d04a2109459a8ce51d663ec48898d4b1aaa35247cbcf751e5e38e46a28d6720ca380c4348d9d1f2d3e0637684251c1a384c3169229159e1e7c77c8f811cde396c7c68acf0dda10947068e130c5a48a45de91e315e61e7c5da8b7d16022dac87490e115f2382c6ed8e75167218b452c879f1fc604bc7398b3917ca486c70f85490caa3f043bd83bb1bba447c6a285491a0a34ac128879f1a922f147308ee923ca357c6b38e6a9fc73aec31d8fe321e93e066458e731bfe443462d8e30a437352490d50599dda3e3472d90f720b247f41948f80a3d724b48f54f819dda3e347c98acf1df2396c82c91fd237e2e1c6c891c1192e478c7b88f811dbe2ce4579879f1a9244dc3cf8af31a922b747478a59167247646f28ea723d206643838c4ea26f44dc81cc28d1cc148ce664908a989f05bc5f1911f077647ba56ecb39023e2b72753ccdf1eda3a9c84550599dda3e347c98f71159e41646278ef8a0b33bb47c68e5b0f3e316c6be8dbb1be53dc67b88dc71dda3e345c38d911dae37ae8e08c849b6b353466f91929deb3bd4826904b159a33946da4e919a6641d25dfc637177e382a623ce1f0caa3ca25dfc599196e2bcc8008fb2a3ef434481687829ee32b3c7b88f8d1dda1bb42128e0d1c2618b491491f7177b1bb42128e0d2462438c5be8bbd177e2fee8e08c96a3ef3dc47c68eed1cde3bbc7c786ed084a3834709862d23ee2fec154832919a219dc75d8c8b16fa46ac6238c4d1d2239cc6ff90611c62379c6f586ed084a38347098eed1cde0aa475d8d49233640040a94bfba3ee2fec4288d491ee23e347768e6f1dde3e3c37684251c1a384c31691e315e641645b28b6916d643a471d90e321e246d48ea90e11ce641845d08bc709323aec65b8de720b6338472492331c3e09a432a8f291c16283c2378fe7207141668fb8bfb1ee23e347768e6f0dda10947068e130c5a2df45da8c8b1ce637fc718910d20b23e347768b7d189a3bbc7c78e9120c21bb42128e0d1c2618b47398d8b1be6311c74b885117ce35248f181b92356415c59d8b351cfe387c13486551a3e434c6d48013157e468c6e48bd517be3a2a82bcf8d1dda2df40dc91ab1dde3a4437684251c1a384c3168e731b1637cc6238e97180a300c4288be71a92478c82b8f8d1dda2df40dc91ab17ee31347778f8f1d2241847398d8b1be6311c74b8c0518062f9c6a48af30dda10946af880f15c2387c32a8d1f21a636a455f8ff3198a336c6ea90891af245d425a8d5f15e632fc25c8431201239fc73a8b2116aa1e3c77b8a0b1e2545d689b8599141e45d27f9cbe7101e3e347768b7d1ce6362c3768d49180630147778e91188e3a5c6f98c4d1f1e41840dc91ab15c2387c32a90d3077621447f95057a0ae387c134865521a6) (ReplayFast.packedGroup 6 0x10947068c4b16fa43247098e6f1cb618b458090c324522c1477c8f8121c22ce45798eef1c8240ac76b912f0dda10947068c4b16fa4324709862d24522c1477c8b391f02438458090c31cde396c8f18af31dde411c87891ed244940ae705828d0b32434425f878321e240ac9124f818dda1094706912f18963b5c5be90c9196e351c709862d24522c1477c8b01218639cc6ff921f1cde396c7c691e315e631247778f8f20c243a45b58b4f1696328c7c08b391c7643c45de8e1f23d244bc6258ed716fa43a437684251c1a4324709862d1ce6478c7778e6f177a387c59c86ed084a38348978c4b1dae2df48648cb71cde396c8f18af31c82158c8fb8d1f17d61bb42128e0d225e312c76b8b7d2192384c3168e731bfe2c14914921f1cde396c8f18af316922d2c6248c871d6e35243fd800d1bce42244da8d791c4a39828f4cebb23d218ec705922f17c619542a48ee51bb62b8c7308f6d1cea416c6af81951a82254c4768e7f1eee172c0c98ddd1bad2ef659c8b0120b2416c3fd8bbd1d75448e6a485192246283c82d4ed79dda3e3476b8e5b175e36ec6f991c8a26f36ec6484f799ef23f7a76bceed1f1a3b5c72d90f71f262b3c89b8ef9019a3b7c19491fd19c23b5c72d90f7019a3b7c6758cbf065247f465b8dc50a563fb47f74dc59cb643dc0668edf1c9e37146be51eb8b2a481c812cb111de144de7768f8d1dae396c8f191371c9a2ce48128edf23d6408426d8d7d1b7637ca810c59915e640e43cb8a89204248cc7f451e9996e18ec6d650259dda44dc7268f8d1dae396c87b91bf23c6409437091fca04b2ce45688acf196e38dc6d685bf1f7144de7768f8d170e36448978ed71f26470464b8e5b21ee31248f19137204a47f40b791e91dae3bb47c68e5b21ee44dc81291fd215e1b8476f51e9a3d22f8c69286e11d6e3b7c45b8cb0a04b396c81291e9204e2e1c6c8912f1dae3e4c8e08c970a922f8c32a8cb71cb643dc8df91e315e6312c643863d0b7e3b0462d8edf1512019c2b18fc11a3e3fa4826877b077637746d4920717862f1c3fd8fcf1b3a3a742538abf1bca48348448ee918ae31ca813cd7d1b7637ca812ced7196e2e1c6c8912f1f26470464b8e5b21ee46fc8f18af31896321c8128df31afa16fc76092011dbe409c6f251379c82478a897d12f226e3e346e38eeca26f44dc5db8bb9225e32148e08e5b23f138969118e249dcb355c0978ee51ce944be89b86ed084a3834709862d225e3e347769229159e47bc77c8e6f208a2cdc0a38eba97a711a45dc8bcd17a62f4480d4bbb9c822f9c5a78b491f1a3bb47778ca721de361c52c84bf21a21ee46af8b3316aa38cc2e58dd71bba0c9c78a8d491af24612822d1370dda10947068e130c5a44bc7c68eed24522b3c8f78ef91ce637fc584904523c644dc37684251c1a44bc7c68eed17762df45b58af3196e3f2437684251c1a44bc89b8e130c5a3e347769229159e47bc77c8c871c921bb42128e0d1c2644dc8978f8d1dda39bc3169229159e47bc77c8bbb16fa478c0a38ebb19c232dc7208af302e640b437684251c1a384c89b912f1f1a3bb47378bb9176e18b491491c1192e2b3c8f78ef917762df48748e7323c6321c5da8e1f028e3aec0b98ce119d619545b58bbf196e39045f3846916ca3bbc5798cbf15a22b345848d55001e443c8ea825114b238e47978f75238a426404b89810f4a33548608fc4a3ab05cc7c78e3b21e247546fb8f2920c140b68169051196a1e0c447866121a246140d58f2e9c9314646f34fc99c1616648168fc8a08b08bc8754f29804e34fc7948dd717be41126f3cf8d1dda47447774bb596d63e347768eef161233947c88bb519d62c2c73d851923a12ed62128e0d236a3aea73dcce5196e2b340b98e7b1c723dd4845909901662ed44c0521ba0021c928f7cb39226e44bc7c68eed0dda10947068e130c5a321c91491ee9f8734ec83a4ae3936a15347304f71912e3c528f7cbb9176e470464b86ed084a3834709862d17763e347768b7d1ce637fc8748e6f1612478c8f791e31c821bb42128e0d1c2618b45dd8f8d1dda2df47398dff21d22bcc5848f711ce637fc5848ae316d63e347768eef16123f0c584921a9f8743c482c887d20b52b8e2fd90ea9ee3387c2fd90eb196e47dc5dc8bb72382325c6a49226a3df3aec8f78b09177a43ac7c68e411dda3bbc5798e0d1ee22b8c7e1895d23a147be70f91ef17c619545b58b6916ca3e347768eef1f1e2bcc5668e0d196e338431d8dad1c1615246ef90ef1c7647548308de71c9248bc6ed8e611eda39d46af89b5032a26f46538e7f22ca172c61c899d1e2a351488f822ca3df43ac234853d0caa26445f191ef077640346ab8e41169e2d2c7c68eed1dde2bcc7068ee51cea04bc705828d0b323f0c86884bf21de25746534ee5823e21bc6ed8ee51ff21c92917cce100ce413471c922f1ee93f0e4da854d21a2398481587829ee32dac6758f711a923f0a7b8d0010e492ef66758cb70c763f0c77acef500cd47de705828d0b3247da82cccb715e626544da8ef500ce39825dad01f1ccd329e6538e2b20b53de66e2906e95a732dc7d8512fa26e396c5d791c91b7637ca627c655189d3f0e5798b391eda21943ed8cbf19be3f0c897501ba0362b4c3b1819320fa3de26d6caf31b5944de89b8ed79b8e3bb47c68b871b22)) (q (ReplayFast.packedGroup 6 0x4354709862d19f205746c1863d1a9235648618e731bfe445c5d98bb10ff6321482e8afd203e270c3cb89731fea2a2c56c9071063a06d40e18f8b1dd23ed46328a99214a288464050d59c1a43548ff8e9515fa35ea7f2ce131fc9421e709862d17ba3f846a48fdf1bc23be4881908719f13ace7598e0d1f22364c8798e0d1b2639bc6c98e0d21863e4c7098e0b0c5a2f748768cf89cdf43548fc90df1cde25cc0ac901f0f2e270c709862d1ce637fc88b8bb31762321472d8e0b15fa2cd47f58bdd063a06d40e18ffd1f1631c42df918f0af22e0a737cafd23fe3a546bd50f39ac637cc8374eb39fbe384c3168bdd1fc2378477c8eb31fc2378488190c3218e43cc3cf8d4921f943ce6c18c7a9d6738c47398dfe9fd322f470550ed9b7a32dc67290171d8a283c3fd8ed69f23378477c91031f2243b46728b35218632dc5778fe91afa3acc8488df30fb643cc7418fbb1b76414472d81f91c1543b654592311916384c3168cf89f23430c7c890f318b53e4609b85bf1bc22cd45459101246247fc0da81c321ee25cc80f8e5b1ffa1e5c4e18e0b231e15e477450599a0e30fc5f05087966a04dc7398dff20e2431c5778f6d21e71e7c6c18c7aa1bf2bfc86f90cc9ac736ec7098ebaa1473d344c18f469fcb3aec6dd4cf99c6239cc6ff50d59c6237fc70990d49c0f25147314f539a2e303c2388f53090e3d9a80bc2511b0631ea749d1971d25415616b8ed9094e0cdc8098d9d1e333b6c6868f5a9ff335647fa8ff92142357c2b38f191ce93d266f090c91dce362c6f98e0d1e9238348619055202e384c31650179df2440c6a48ce5166a47fc6c7908f0fb644045778f6d0e4a44a47ff4f499c263aec6dd4f3f909e3cfa7f4c973203e1e5c62d8ffe9deb32dc5778b351dea3db282ad103203e41547dc89c30f2e3be46a48f8d19ca356459a8d4d026e43f48c78a8b2202357c91881c3036a3dd47748fb51972359c6ab8c9f05ae3fa45cf8c9723822eb47a48f8d193e129c19b90171b3a381a7a4cf4919f228d48178d9d126e381a7f4c2d71fd2129c19b90171b4e3f927f4cf4919f228d48178da7126e3f92703ce071e6d3f9679b85bb18f944a66ea8dd31a2e2cd467290911ade2f946a48d591a9a2bbc87e8cb72252019c7f28fe9209a355479790a31ace042476b89750ff62e248178e3f1db233e47a54d8b99ca356459a90c31b1641bc6be8d9315fe3be48e485bf17662ec49188ba515162bbc87e8cb722521e5c0338fe51fd2407c8268d5521223dd47978e391ade35146b390a31ac6042476b89751db20cdc4438fcd1b4e3f3c7118d61105e25d463e8781186630fc6ad8e1720ca102c87950c9a1862e1c6c88e5b1dbe35648644ee79dda3e345c38d9123fa396c7738d591dda3e346c88b872186396c8648ede9dcf393477392291b7637ca773cee71b7637ca773cee7166a47e46be8ef923823214577908721f948a677391f91afa16fc77c50c9a19236ec6f950c99a923b9c67291f921ee35f477c91c10ff6321457790fd196e44a40338fe51fd241347628b7da146042476bce1b20ba312e6048e62a25f33fc7ec4cad8bb227bc6bc8cad232d2ba62378a0f1dd22ba47904bcf8a5e2e8c5e78dc8995b319c7988cad1b0146be68c91aea287335c8a151d18b7e304a8decb4309b646f2861d0c3179a35248e8912f18963b5c5be86ed084a38348648e130c5a39cc6ff9229160a487c82c8ef921d23e4470f822f21da338465b826917da2cdc2778e6f1cb6478c5798df316023bbc651917f1c1619548ec8df50dda1094706912f18963b5c5be90c923c635546438e6f1cb6384c3169229160a416477c91d121d239cc7c88e1f1bfe487c13490c3045e43b46a485191dde45fc7058c4909de390432a8bbb17da2bcc7c790611c7643c46f38f291bed2eee7c68af31c1a327c8879067177537d67f4852b0fba1e946fa51d999c22cdc1288a591c7247648328dd310d24484910517f996e2bcc8bf8e3721e219848914f91a25e328c6258ed716fa1bb42128e0d2192384c3168e731bfe430c9148b0520b23be48e88b6b160235241178f9121d9474676b912f0dda10947068c4b16fa384c3169229160a416477c90c31cde051c75d5059a18644bc6258ed716fa2c1437684251c1a4324709862d245239cc6ff921f1cde396c8f18eef1946321c82c8b391bfe2bcc5b591d11a922ce47c68af321d22dac5a78b011696383465b8dad1c163b949178d491bfe2bcc8748e6d244e387a917cebb245e3e446ed8e611c3e39d46af865517c615245e951d1a1da17ec4ae8ebb23a2486c57150599c82478a736cb39160239b443e90ed20b247428e2ccd72389430e76b86ed084a38348978c4b16fa384c3168b0121863e047398dff21ea45148705067996e419c08490789f23338465b8f9123ba3dd471c90991fde1e9287ac6ed084a38348f1912f1dae39bc6258b7d2192396c5828e130c5a48a47398dff243e2dac8748cb715e63bbc5a78b4b190e390487a90ef21a244bc6258ed716fa2d2c7778e6f160a1bb42128e0d2192384c31692291ce637fc90f8b6b16022d3c87490f51c7643bc42891e31c82396c5df8ba115e631247c79061190e35248da84991d76329c5858c46a1a3382c2cc905114e243442378499194d2c2e6708b3719d63e445858e7a9f03478c8978ed70dda) (q (ReplayFast.packedGroup 6 0x431e23e907aa09b2d1c826520b8c76482a7e0cbe31f81376e5788dda95bb2bc456e4b8597de2e128a3cbe3228d444659e91109b632fb46d85143966e450a8c1d1830eb148165f5920495a72bbc5694bff8f7a2ffa834d069218d446e59e911aa1a72fac8695069a0d22b52880cde1220148c66f09230a02b40547ab4edb97522eac76d4e179afe312c70b4eada186302c607917a9e0f47247398e1e9d133a24861d0c318ff352463f4e33957e327479c515599c6068c78050699fc22bf48368baf20d145865f18d1922c135b624f8d6c97f3338c8464ffb94d63fea8efcc3b1e2a477c0ad8bf89c433a6c41f87bd1c4144766fd911c9c3337ec3768e1922aa417270bcdfb1c2d38ae7198e2a978337ec5e04f9b9bf63e6a834cf0720d13e766fd8f9c9f5737ec7d54faf9bf63eba7d6cdfb1f5940466fd90109fbb37ec7ee4f9f9bf63e7a7eacdfb1fa935fe6fd8d7ea0db3ab48364e5d9cba38aa6c1cdfb0ac945ae579916aa1f7337c59e9090a32f38ac72e91971c66468463451b399ce46ca8c1d18302fe026487d5169a34245a47ffc7591cca05748d98c69160f2d8c5b390da981b24548664dfb981a37ea905caef19c248b2828c69b20e9457e69f915ea34f03048d34adb9a4e34dc56d504d95de0ddc7304f7198763dc28cccce9132a466274fc28521113bae59a8eea98f7215c3338d109bf737ec63d90c2a25f34fc8974ffd996e3ec2748cfcb1d21440e31b88511e8e36646e44ffb9a4a4202782ced91c15421e57c8e0a95af1c348404bd597aa1902611ccb719d24662785cf0b18463ce283dcb412121439e84483db20fd46fe2bd8d291e71380e0b991849caf2f9c13486551bad32964998ca4a2932f948a45031a062395c6fccdf91c053be66f08ef89e2f364c6b18df320dd3bb65d18ba120c6459e72d90f69ddf2e1c6c88c972382396c8fc516da2da3b5c8614e2b882638ac6078eef22ce430c82f8e889c573bbc8b390c31c563a22756caa91e0f3c1c7564eef9dde3bb47c68f1721ce46fa56acad515a22a2c56b907a9d272f9461d86851d25317e61f8c0b174a2ecc7e68da70f0208a43418d5a99db317c676502f9c1a37848179087205e3c147598e0d1afa37cc6b18de11df23fec6be8de122063ff466d8e9f1c1a37cc5778cb716723eec6dd904d20a2396c7058d4924153ff66f09103246235f46f98ffd0caa347c74f8ba51c1a384c3168aef196e2c1c7dd8fff1b76374c6ea859d0cb61014825904d20a2396c7c68e0b0766327c5028d831a920ecc5778c111aaa32dc5668b391eda484c7308865198e357c45e837707d2199459987811ec23ba41528b6116c6351484c9013213a2bec7b38d751ac9360e8618d8318f53ff67068e130c5a39cc70f4ffb9c1a384c3168e731bfe38c46455087951648c48434ff1970e36446f5520b95de32dc9054e9f9ffe1c92817cf051bc23be459c8eb31c1a16fc09b902f1bc23be48618c5b0f3e360c63d502f9516440491881c321ee47247098ebb1cb637cc3168e0b1ce6387c817884f15563a7c23c86611fe23fec7fe8efd1dc2261429d8b7923ea427a74fd2071dd2330c8a5870b1dc23a7c2bc918ea05f347c5f28dd31baa0a3c5c4902f1b52413a782cde11c1a3c148118f051d6638346be8df31ac638346f08ef91fea3834709862d1afa429466d92091f1a2e946f0923117ca2fdc5778cb722063eec7ff8e73209a1c9470f91bb1a0a3f043bd8ddd23ca129c6f092311a923cbc6b38ea2a41337cc72d8dbaa14b37849188d7d1be632dc88190a51f1a2e945d98be517ee3834709862d1be62bbc7dd8fff1ce6374c82887251c3e0a3c6aa91bb1a0a3f045fe877b178e3f346d391e51ea24822852ce5b1b753fd6709862d191638c47398dfea0472a2c91890879c2618b46458e311ce637fa782cd591bc23be459c8eb31c1a16fc09b8f051bc23be484390c29e0b2a2c8809231038643dc8e48e131d7637cc3168e731c3e3c1466d884f1556408c23c86611fe23fd47fe8efd1dc231e452d918f0bee4292811cee9240e330c79f870b20463ef43db810a9f7b3b8474f80491f7a47448c78435164617dc28581f316f6427a782cbe51ba637541478f04a10f316c3cf8d8318f52ff618a8549240a069c5fe4eb39c1a3acc70690c3210e38347a490df1e9238347738d8b1be63f947a48e0d1dce43247c68e1321aa3834709862d1b26362c6f990c319f2057480f8d831dea33946a48cb713863cbc6b38f751a8a38e431e879717ca3834709862d15a2430c7448c5b240239cc6ea8dd31c6a37fc6bf9071222e41947c58bb317622f0c5e387fb18e2417464b8dc106f221a464f82d71ea6417a77ace311ce637fa67ccd9319f2339459a908f0fb6363c6a491291de933e667c8d8f202e2b446a48e731baa374c6ff9071222e3e2c5d98bb117862f1c3fd8c71192e345c6728b35211e0a543ed8d4b212235bc5f28cb71eea3cbc71c8d451632359c7d98b2d1656415465b8acd19ca356458f8d5f1ff23b5c6e080970d621d0c68b8f3d1daa3c4c83b8d791f8e42246608eb0a0ab415464f81091dad3ece6b38d6f196e2b346ac8fb31ff22df46b78d551db23b5c25383371b82404c6ce8f19193d2df67d89055193e042482e8d830c793ece65b869d16fa3eca67cce311ce637fa86acebb23f13f967f28d931c1a) (ReplayFast.packedGroup 6 0x30ac7ee917b18a63b8a890ce151bfe445a891ce151bfe445c8e48df3224637dc89092211a0a34a47c68e17084a3ab47c28c9f1a7233fc5f190810ef6394c45b87791eae3ce45ed8ba9179a3f747cd8d2d18a6321a891d16d1bee32fc9108d291c2e10947068e130c5a39943cf8ead1a92275c33b8d631df233ac5a191cb2072335c7058dd322461dec7298e370ef234d469b8fdd22f60bc463d5123a442458271bcead0ef6394c3bc8f3917b609d47ee5221938e2a748bd51219c2e10947068e6514d62bb47054f859cca0b2c5ae8b59001e14747c24df79cb647e46fb8edf1fe232fc7328ceb239633847bc91671b7637cc8fc8e650f3e0ca472c91b91df137de6fb8e5b1b7637cc77f4df79cb636ec6f9906f23f23fc4732879f1fbe37dc8908e5b1b7637cc06691c8a243316c77c50679e922d9c5b186b90c8632528f5ce650df609445af8b5b23d537de72d8dbb1be63962832ce5b1b7637cc77f4e4d9cb636ec6f9906f170e36447c991c1192e385c2128e650d221e7c5ad8b5d196e32ec7bc91c91cb234a47268d2916ce2d8c7a48e650d22385c5ad8b5d1a1a34e469a8d371b0245ec6c28a93037e176c6888d6700b60ccc8328ed709a2359463b8d571a8a076c8218de5053a1c9c8eb4e4d9e763ce44218d6706661b940a890651dae327c2688e4d18ee11bc5868b1519022c62794cd3722f5379e2bd848122f543c67568e89189630246f84e4f9cca29647274e3b9cca057459a908ea30337cc732815d23014186709906f0c5a37cc8c0ce7323013e3e732815d166a339c8474bbb985e38a2699cd1d02423cea8dfd1bf0dca05446994c87973a2e647eb4df59a3e48141ed9088a3b32dfc5c08f9aa2ff340467f8c8e9cdf2b348378d931ae942de61e8213216e3b8c26a8e6ea3eb41bc59191f49dd739cc732815d1be6387c7758dd2980f399452c8c069de7335c1018ef299472a2c5d78d7d15de1e7c6a48c12a3c71b8476f5201810248026cacd1f229236548a34feb9a3e30dc7524c8598723212876c0971e4539be4878d329eff0c548814bdb9e72315c7ae4f7d9efa2f6c7bf51af8d0a46ba879c9f9195d3e4633b8a3b1f7935ee69391469f6b348c8a44f559f9e36747aa4ad99d763de2642cddd064e0a645f784a91ef53c6668f8bef18720e246e68e531bba0034193908910763dea5bec1b920b9430e6b18c909dff351c77f4eed98fe3bb26cfcc7f1b3d439663f90e4a05f31fc81750df98fe437a8b3cc7f22cd3bbe63f8eee9daf3b5c8614eb19dae430a78bcc7f1e2d358e63f8d629d6731fc7594c0598fe30127c9cc7f1f253ade63f8eb69cd731fc73551fd98fe47f28aecc7f22b9456e63f915aa2a331fc8a84cf598fe33d270dce1b218540d663f9034a0bb41748614e1398fe384a7d3cc7f1f4d3abe63f8eae9fb731fc7ed504198fe410260acc7f18293e5663f8f949be337c48614fd398fe3f4a72dcc7f1cb53b7e63f8ede9f8f310471350779b7637cc72c4ed590a2418c70586371b7d3fe685d8fd8a0ab359c54c8f5d060e3c42596c91f1e453ece4798f109633364c7ef83291df144b65f189912259365e13482991b5e365c72b50178a92375a5e7c637179d44a64fc90749f87310434d8fc29ea7056c61d82b918d93d167a28cdf2121373e6838dcea43320ec1ed92191ef5414661f8d3720a13a965f282b922923a947bd4dcf8eda373c71acba717563f6271ec15b1c79480661f8d3f1dc52f3e5f38bcea03331fc80c4e399b2648c277ac2991c51407e59b8f45223133e66328c96976f0b9c8cd501997662ec480c4bb998fe2ee45db9018a1ab450c6e950c9a21632426c3cf4521f5385e8ac8e16a13342648615159a1863ab46c391589c2b31fc5b58e731c2e38527f2ce1f20de364c91891c8a0d341c48344d8b991e3f849184ee795fa3fd270ace150c593d263ac909c96f731fc6b14b238932441a87cd0f9218545ee8bd90c2a3a331fc7094fbda22e3be27a8cbb11c03380488b4d5d8ec6064c6198d5ca41338ac5b08c4aa14b2c0c7054ff5a19a48c46458e3120472ee45db8bfaa267146424c913296c32d9c5b08c451b11413e54590cd1bd648c4899509fa2c2374a8facd931df12de67f08ef89dc32fbc6e64efda0de3f7a7a2c15d1cc940c671f90310a0a3d126baca8b2462441a57dcd291a4e3f7c70f906e9bd72ee45db8dea9ccb399484ed0c321333ab48accc9b22b238a2635ced11df1417e67380971d8936de6db8dd6a0fb2d945b48c94a06f12a45499036969b18dc5a64d619f9a369c6ad88769fef250416a8ff699832f9460784a91fba30e40bf8f7aa43f363c6e94e9595260c54821521395de484a5fec8c117d62ff2679cd4719e537066a38cb91b8136fe6a18d731b7d44ee5f483732275476e57791daa38b2cdc8e24dc39a4a2fb46e14f899d2a3e22582cb05243d42fe66090bea16333048584bad975a31fc6b050bb975642ea619cc33173e41f26adcc33173e356a744ce8918d6417a714ce891c52417a625cc6b0c79326e714863ca0cb419464d4f1b941e3ba2802cd1d2009440e5f391029d270dcc7494ddf966e377a8a6cb35229946be5f191aea0d72d0c835512f9a0e44ba8dfcd37237d38f65f48e3c9bf737ec78d4b0397da2c0a86bcb3b21ad45de06091769da32ce47684ded9ab237b26dccbef1b71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384c3168e151bfe39940ae825116d6443488391d91f3e486c6f98e532092358c8338f6b1c3e33948e58b2516563ff46c1921123d63b147058dd31ace3ca27b5cd2324422fac6e650f59f02448c57190f51ed632fc90d8e6d1a3a37dc70b84251c1a39946298af91c16477c5e990671bd63a7a629ce151bfe3fd468e8e17084a383470990631c9e314c91350f59c2e10947068e130c5a38546ff8df31ba6336c8f58ff49f0341bc6c99231220d2b8e70a8dff20e23f84918910c9d3f2f9474f4f29a3be347479c8c7b1e5137ae68e8abf1cfa32746f5521b9cca33ac67091ca97a7385c2128e0d1c26489e75d8f17246243da736cf6b1bee3e3470a8dff1c2e10947068e6504a2359c89a8ed718d639b47b591351dae31ac6b38df71f1a385c2128e151bfe39941289173193e26847888ee911e63fd2736ce0b0e323c447fa88f31dd148be9108d1d20ce2f948a04c6b9c2a37fc0808ff4a2e739941658b5d16b245ca89acd671bee3e3470b84251c1a39941658b5d16b21e2c2908c9f22e6382a7b5cd491c2a37fc77390711f163fd457f8f891cde37cc70b84251c1a384c316912320d23dac6e98d1d226a33846728d631fca419c5f59221228144d670a8dff1dce41c47c58ff515fe3e248919069038639941288f749ed739941288cdb204a3daa8a0c28522813c2e1d68f409c8f394c6ee8e46a197359c70a8dff20e23e2c732825115fe04047c481c31dd1448e6fb8f8d1c2a37fc8388f8b1c2e10947068e650d220b2c5ad8b5d16b2448c6b3805b06661b940a88f111dae382c64f8e8507662a2c8278ee7219d448e6fb9123219648c454583291df22bbc59c8f0b1a9228ec7f44f0ba19634a489192311e160ca477c8b3915162bbc70b84251bee33f47c68e650f3e28ec7ab8ed71a922f1c3708d4517262994788913515de399434882cb0f3e2d6c5ae8b5913763c9c63b85eb1cc144d664f8d391eaa1dec89a912118d63962867caff09a23e241e48c769fd33fa476b4f0b9c2e10947068df72246432c9188a8b175e3ab40c48a3b1e163b5c6b78c051bce477c8788e0b0ad631e470a8e650f3e372c6be90cf1c3d3c2e89190cb246222dc729910b151639943cf8a3b1dae1b8419491211df239645778ed098f30ca477c50cba2462ec45d98e151bfe385c2128e0d1b26437c866906f15fa432c6c9906f1be6448c70a8dff219a34a470b84251c1a384c3168e6514b232fc6a486e11e2e448467592212396335c6e991612336394c6ee8d791c8d432e54590cb1fa61dec6f98d2918f21b848904e37947645b263cce17084a3834709862d1cca1bec5ad922117c6458483f8dd31a96213c0058c789c8f1de46f551239c2a37fc88b91231c8e17ec89091c89fd3385c2128e0d1cca1e7c0b78fe91cc1448670a8e17084a38346f98e1f2242358a5a7cd3906de41240c48ead1e723d745ed83071fba485662a8f54a3bf1d1c333917a9c8f448c6fb8e17084a3834709862d1cca1e7c8838f071be644845bd90671c8e2a2c8ec8dd905523be459f8aef1a92275c7308ed7136a1cc445e8a2120c643c45f28de723bd391e8918e17084a3834709862d1e0e441c6f98df71c2a37fc732879f1c8e0aa477c8b3f15e248548338d29050a2d3c1429067157e39f47468c9d1bd638dc5f28f0a969f2f9484452159ba633647fa8b1b204a3db2723d1071c2e10947068e130c5a34a48318c5323013c1658f8e6523962cac5928a8b1c2e1094706815d0f3e42447d88b0f1ade35546af81f91e09448658f8e6519d6337c8e550259cca1bec5af8b5b161a409258dce650df62d7c5ad8b1b162a3bc2785cabf193a419c5fb8f0b22f63b9660b8dce98a72f948338bf7050a422455f8e7d1d1a32746f58e371e1645ec61f8dce9c6f343469b879d22f630946444deb9d5a3ce46888d3502423eb2891cd291bee385c2128e0d1c2618b4910912320c62f8c6f58e17084a37dc7c68dad193e394c3bc83bb1d3a1dec9108d291cca0b2c7568b5d16b238dc3bc92211a523ab46868d351a6e3eac8bd85db136e34446bc906718ba322486a8df3239138de71b8f391eba2f6c76b8d7920ce3f746298ee510ae0c1c8bd8f11224241d2772d0d51be647226f5cdc323e245848a3907f22f60f6c69b8c3f1bd63be481191071be6374c5f78b7b17ee419c6e7908897df38546ff920f180d37ae70a8dff222d44864dd8d551d09435670b84251c1a384c3168e6514b243546b14dad9ca61de43bd92211a0a34a47568d3919fe36b2891d2211a0a34a46fb8f8d1c2e10947569123224237ac6ba910117de448c8909101244234a46fb8e151bfe385c2128e0d1cca1e7c8278ee5244234a46fb8f8d1c2e10947068e6505961e7c5ae8b590a3a3c9c72385c5137635547058f1114d648546ee8b4f094e34dc7a6850522f548566e18ffb1df22cc410f92149dcb45b4772922116ce2d8c7a48d351a6e36048bd8d850bb60bc468887791ca635ea772ce371b863be45788ee524422f8c7fd4ee59c160a3475e4bef993e34e467f8bef0ef6394c3bc8dad9e723d745ed8fdd1a5a31547fc83071ea92fbe6f992211c2a37fc70b84251c1a39943cf8dc31df22bc42f38b391696382c7fd8beb17de358c878920f032a3b2a5a5caf1051a3af290acaf1106a48525a7cead0ef6394c6ee8779094e3ce47ae8bdb1e9a) (ReplayFast.packedGroup 6 0x399440b815d04a246dc7d9921b1ac63c5c6f98d7d221632448b98ce51c5e472c7628b251656359c7fe8f051aaa484477c8e0b0c6e3b647a68431097203946ab8e7521e245dc7584fb3a36e477486190f522463f7c837910b22413cd662d8ef8a36f46dc6bc91dd224638546ff8e17084a38347098e6514b2394c8878ed71e6a3ecc7368e17084a37dc7c6912321ea47748db8d791ca6443c76b8dc1193e340469c87790ef6430c6958a8b197e38347328ead24362be48b98e0b1a0a18147fc8bdb1eba3eac18392149e6b3de48758bb71d753ece7368e17084a37dc7c6912321ea47748db8d791ca6443c76b8dc1193e340469c8da900261de4091877b218634ac7068e131cca27bc12890631f662e946b18ebb1a923cd46f98f7917ce21446be91731a0a09a47fc8dc920aa357c7695173a3ba385c2128e0d1ac637cc6be91231c263aec7bc8df71f1a43d48db8d79221e3b5c6e08c9f1a721de48618a8b1cca09446298c9120aa33947624dc19c2e10947068e131cca09447d98d631d7637cc7bc8d7d1b822a2c7c286551c2e1094706906316d641bc6be8d931fbe393c817810910a245cc8524dc1992233946e04fb39c2a37fc7328a591c062edc875510f9d5a0bc413a8faaa36f47748618e6d1a5643d454591231bee3e3470b84251cca0b2c5ae8b59236e314c682910f224643d454591dd236e314c8618df71f1a385c2128f4916ce2d8c69c8d351a6e327c6c0917b1b0a23047d985db21ea2a2c6fb8e17084a38347298ddd0ef234446b391731c160c547d4510fa21e448c87a8a8b23ba46dc6298d05218639b46958ead1d0a1dec72991251ff20e843bc8fab1a023ce479d85db226a210c8bd90511ee53a168db91dd218643d48918e17084a38347098e6502ba442c890906f1afa3f7c7278d631d7632446c78de4a21f442c3bd8e531ff21de46808f39193e443c6b38e849f5306fc7d44c53997e385c2128e0d1c2644848378d7d1fbe486c75d91eb1bc93ece8ee90c321ea448c70b84251c1a384c885912120de35f47ef8e4f1d7647ac6f251b7a3ba430c87a8a8b224637dc7c68e17084a383473282cb1e922d9c5b18b5d16b246dc7298fb318a60c1c42b81211e2245ec6c28d81187a32bc6aa914522be1a6c64f8e0b033a3a128a2cd551f1a385c2128e0d1cca0b2c5ae8b5920c645848a291211c1641bc4fc8fdf193e23147424c53a3ba430c8db8fb31ca63b3473690f51516448c6fb8e17084a3834732879f1d5a3cec2cf8c9d1b3a314c8ee90c3236e3ecc79d80072026167c73690f51516448c6fb8f8d1c2e10947068e95175a394c6b38d011c2e45841bc872722423d9c837894b1fbe3c447aa8a9901f645b25d6cbad0c0a382c8a2906306f21c9c8af8f6722f62e540df9042975b34047298e650d22385c5ad8b5d22c20de439391211ece35f46a2894b1e223d5463b80fb09a23b5a74ad1dd218646dc7d98f3b0b3e394c73690f51bee3a546b390c31e76167c7e78bad1c2e10946fb8f8d193e07347118007202643d48918b8d1c2e06645c98b9722423d3c8378f11118a3f7a5c6c7271c2e3d9c5c6894b21063c4489088c51df93a5670b84251f1a327c5458e6505962d745ac8e851e4e3a546aa910f001e35a462f917a98a73ebc892906322c22bcc8a291211c1641bc6be8d931fbe316c77c8ba117ce2d347fe8c53222635545e18bc71eb544962268fc6a28b2bb47324fb3a1ea37dc7c68e17084a3d245b38b631a1a34e469a8d37193e36048bd8d8510ae01d474a8d671a22001c8098c891ed231845ca90429d2b2a2c70b84251c1a45cc70581bf1d2946de87a8ead053a46dc6868d351a6e3eac8bd812100ea1c9c64451b78ef247748618e6d1bee3e3470b84251cca0b2c7568b5d16b23ce479d8d331ace215c7d5917b187a42d46b4808d1e4e327a861d0f5151632fc8918df71c2e10947068e6502ba379c91091df21e24484705906f1fbe486c8db90c2a3bb39b469590f51a46419c8ee8d0524422fac7b5877b1ca600343bc908917863ecc00690671d5a34d47da8faa9f673cec7d185411ff147767368e1523ba39b487a8a8b197e448c6fb8e6502ba09447d991451cda43d48918df71cca094471791251c2e10947068e130c5a46047f78d4f21ea2a2c5688acf159a39941288b6b19ca43bc87a8a8b1cca32fc67291cb02ba2c948488d6f20ce348c1288ec51ace37ac74f50ef9f76412c6a492169fdf448c70a8dff21d641c47f090f5151639943cf80cd1df2489c3fd916ca24b41bc6be8d931fbe33947628d671e0a033477c4fb39be641bc6be8d931fbe339476291cb1ace2c948488d6f1f6638bc78280cd1df13ece8338d231d5a00343bc8f391a6a3ed47d551dd9c3e35f48918e151c3e41bc7ef8d931922419c69190f51516385c2128e0d1c2618b48f58dd31baa3a7c1bc8abf1d1a47746b391351dae04046fb8f8d1c2e10947068e130c5a39941288ee9224a3eca8eed0f5151637dc70b84251c1a39943cf90791bce477c8788e0b1b96033477c5079a0ce348c6f58e9ea3d7336c8f551459c2e10947068e130c5a39940ae91451b1e374a870c6051e71451600690671a463a7a6cdcf391b363d6a913caef106a304a629d0f5151637dc70b84251cca181429791129cdb43d45458cbf15a22b3c5c08b7f224637dc70b84251c1a)) (q (ReplayFast.packedGroup 6 0x3fd40058ef106063d02841ce17084a3834709862d1ea238546ff8fd31766445a880ce151bfe41c47c58e17084a38348804b41a246332470a8e6502ba35bc6f3922121e22d047f24b1da246332470a8e6502ba2c748418fe51c0a35bc6f38b4121e1381658e8e05219634745b38b631e9241e46bc9067232634e45ed8d851b0209d476b8e151bfe399452c8ff5176e2f4a8c9cb1d1c2a37fc8918ff515fe2bdc8388f8b1c2e10947778f8d193e32ec7c48e6f1c1a384c31690831fca33247328a591af2419c5e98b3d1622464a83cce052196347479c8d111a6e41e25a0cb41212144067c490df22012c46588908ca1072c748658d1d2246332470a8dff1cca2964756922121061dec7298e47221e35e48338ed71fea2f4c1739095168a39548785083a442458272ac7bd107e3f72566cc71192d2c7658e90cb1a3a448c65e8707159a48844c881991eae39548414acda2462a2c65d8adf163a1c1c70290cb1a3a332465e8e17084a39940ae8f4916ce2d8c5668f8d193e34e47b48f29167e42446b78f3917b62d3c6c28f571b02352413a8fe89e532a2c56f8cc91c2a385c2128e0d1cca29643cf8e1f192239648de8eff1ac53da65668b1d1c2a3da470b842522462a2c65d8f8d193e34e47028b1d219634746648e0d1cca05747948d39224638148658d1d1992399452c815d21f62cf46b78f391af2352484a4f29a026419c7948f391c16379c86390f09ed3387c83791c91b260ca477c50139c2e10947068d631e2e37cc77c832923912b3658e8e5b1f2636ec6f991c9159a2a2c72d8dbb1be6472472c8b1d1cca1e7c9138a3b22d92b361948ef89c0b2c748658d1d2246332465e8e17084a39940038e05159a404c7b48d4922a22a2c8248adf1976327c7c68f931dbe48b477c5151a24632f486580071c0a2c7468e90131ed22b343bc8cc91c2e109470a8dff1cca057467a8eef1f7a3e3464f8cbb22a2423c3bc8e231ca64582847cfe5167e06d484750138ef2394c58e8e150e0e388c8098b1d0e0e2bac59e906917a52bae00391231c2e10945668b1d0e0e3bbc7c68c9f197645440228f111c2a37fc7fa8d45199239943488a5902ba2d6c5ae8aeb1c3a1344589916d13ae2f4a809d1611fc9388e8918cc91c2a39940ae8d6f1bce48848788fe51682429a566cb1d2246332470a8e6502ba2b346b78de7244243c471187071fca2d048484e23959a379c87891df244234e40e68e230b3e36740038e0520261de481f903b163a432c68e9123199232f470b84251c1a399452c815d1d5a3d5c7b48edd1a922a2c8248b91171e48bc5e38f5b1eaa306c18392031a623d9c6318d511fba44946bc90971dbe358c70590c719213da609f8f56a0d3001c73e8d1d20ce3a7a566c0071cfa347456690671d3d2b368918007159a454469c81cd1c463814809859f0ef22c748658d1d197a3ab483487071eae2e445c787b31a9248bc6958bc5178e3d5418392031ece3da46318d091fba15cc41d86cb2086407461e917aa09341245bf8b810dc217ec7cf522f95be332470a8dff1c2e10947068e652392445c6f98ef9245a358a834ccc91c2a37fc7328a591fea2f4c4968b371a92422a566c7791ca6448c70b84251c1a384c70a8acd1cde2a2c6f98dbb20d2001c73e8d1d20ce3a7a834cebb203e45847f2501f9992407a58ecd1d224632f457b8e151bfe41c47c58e6502ba46c469c8b1d151641a48278aff1f1247fc727922f1fca2f4c3bc80071a0a48845f58bf720ce394c73e8d152112262c8a7507990ae45ea917cb1d22462bdc70a8dff20e23e2c834904f15fe3e2454591b11a72432c68e8e6502ba47fc7278fe517a648848338f38963b448c6648e151bfe41c470b84251c1a384c7328a590f3e2b7c65b8f791fbe3f8464790eb20de2c748b6922f1d7646f424c8ef8963b448c6648e17084a3834709922f1d760b9c4968b1ca45f432c8918cc91c2a39940ae922f20f2387c6b78de721222d0487850659cb647e47bc8cb71fe146c670b84252361432e8918e17084a432c8d883331dae016c8658d6722462bdc70a8dff20e23e2c70b84251cca1a445ad8b5d20ca3c4464f8cbb219e413a832d1231992399452c879f1f1a396c8fc8dbb1fe237cc56f8e592392419476f91bd06523be28d8d1b1196e32e45458c9f1f1a3bba8d8ce151bfe385c21290691ef232ec8d88e5aa197359c8918cc91c2a37fc8388e17084a3834732869102ba2d6c5ae81510f1618144d08ed721962a2c65b8f791fbe3f848758e5b20de3e347058df31e222c5c2688c771aca2c346ab825d1cea2c746b190f520ce2a2c68e8d771e9239943cf8e9f050a0a1c3428e7d1d26489c6ae861b1df143d687890c7245e387a865c78b1dae05448918af71c2a37fc5718cb721963fd258ece6514b22cdc8454b179cca1a445ad8b5d162e2c7463b5123a24643d45458cbf23ba2c246298e151bfe43ac70b84251c1a486c6b18df31cb1314e62990c323ba43d48338beb1ed6394c006904b97a24222629ce17084a3834709862d18a6460470a8c531c3e37fc83891dd175e448c6478ce51cca43d45458ad116122b3c5b58fbb20962b341288d4f1a92485a629d1dd16123962861d1dd1612348c69391211cb1477687a8a8b224647748618d1d1a4e314a861d1dd218643d45458cbf1bee3e3470b84251c1a) (ReplayFast.packedGroup 6 0x2cdc7a49123160e338c7328a5922fa35247a49123160e338c7328a59212a2cc46ba8ad522022c7470a901f1aea37cc7f88ad5220244447a49123160e13948b68d791c2e10947068e130c5a39943cf8c071ba645846ee83271c6e357c40988971df2418c57885e71d95407e70f901f224145f6878810f1a92425271bcf151efa30dc71b4adf922a0a2c7744e37895245ea598cb1d166e33ac7a49123160e338c7328cbf239632dc65e8e151bfe0ef452c815d16b62d6459890f1021e46cc7a18b111e4635bc7fa8e5921d6359c70f8d2513222b7c71b5075810241d2888c299071245ea8f8d1f10652394c8ec4adf9ca63732598cb3119d63d248918b0719c6399465f91cb196e2b7c56a8e151bfe41c452c879f222245f470b842519d63d248918b0719c6399465f91cb197638146f98dbb1cb63e3464f8cb715be32f470a8dff20e229643cf91bd1e92448c5838ce31cca0ef45ad8b591a4a47c47298e371ace08dc79184e51dad46f68758c8f162246f42728ef9093245b2888cceb1e92448c5838ce31cca32fc8e58cb715be38546ff8a590f3e3fd45718b11237a139477c867722d945f64c89139237a43aa71bc8b71e92448c5838ce31cca29647ab8d49179a42548ec84e51c6d2cc66758f4922462c1c6718e65197e472c65b8adf1c2a37fc52c879f1662385c2128ceb1e92448c5838ce31cca32fc8e58cbb1c0a37cc6dd8e5b1f1a327c706815d1c2a387c8be8e0b212235bc65b8adf1bfe29643cf91111e92448c5838ce31cca05746758cbf239642446b78cb71c2a37fc25c86371bda29646a48c029bdb43ac4b28ded22f60c542548f47220603645ef8b26a2233be48de90eb02de25948888d5f14aa39842a68ed6a22339946f6917b062a12a47a380d91c123df46bc911096633fd45718b11237a139477c867722d938166758f4922462c1c6718e65197e472c65b8adf14b21e7c8378e59239246f458c4b1d963a381458e8f4922462c1c6718b311c2a37fc7328a59219a2c440878be921e138165f18f4922462c1c6718b311c2a39940ae8e0517c63d248918b0719c6385484e8b6719d63d248918b0719c6399465f91cb15be2cc452c879f162246f40878ef917ea43c25b3ce591c3e3ffc5f490f09c0b2a2c7f290a7016e2fa48784b1d9c2e10947068d63163a3d248918b0719ce42747ff8be921e12c765f18c90a247385c2128e0d1c26448c65e8b1d1c0a2a2c65b8cbb16ce167c8d8906717ae2f648308f8d193e34e47fc8d231a522b62830d06723622f9476f5067a362448c7028a8b196e2c7470b84251c1a384c3168e6502ba419c8c0906123923f7c3708d631d76473464851b196ce1de47298e052362488488551b1a24638145458cb715be2c746648e17084a3834709862d1cca29640ae879f2361419e5b387791ca6381469392211b9946c68c090611cb247246c98fdf237a31e25b3d1231c0a2a2c65b8e17084a38347098b6721e246c483390d5168a2d1c6b18ebb1e2e3be46f98f790652472286ad1231c0a2a2c65b91b120ce35e456f8b1d1992385c2128e0d1c26399452c879f21aa37cc8378e591fbe2c4475d8de5163640947b6901296232c4484a50d5a362419c6bc8b1d21a946c65b390f12246332470b84251c1a39940ae91b11ade48848ef907b192236ec72d8e0b236248845b390f1224638145458cb719923854732815d0f3e431c70f906f1cb247246c98fdf1b960ca477c51b196ce43c48918e05151632dc58e8cc91c2e10947068e130c5a38546ff8e6514b246c469c8eef20ca43ac7ef8f8d20de37cc6e98b17204a3ce46918d2722a648746b151b1a24638145458cbb163a332470b84252362327c7c68e5b1b7637946f98e592392478c8128c0696cf448c7028a8b1976385c2128f4916ce2d8c6f38c951c9a32546f391231c0a2a2c65d8cb7163a385c2128e0d1cca057469a8dad1ca643247c68c9f1dde3f7c8308d271dc139366c08d851c9a32546f391231c0a2a2c65b8b1d1992385c2128e0d1c2618b470a8dff1cca296469c8eef20ca43ac7ef8f8d20de37cc6e99025162e3ce46918afb1ac62cf490e4e4d993e3e3472690c91d9e37745f482b918760c9c7bd4b17a246332473286fb1c2e2d7c5ad8d6713423c440ed8b171de143266f38e05163a39940ae8e5b1b7637946c790c89b5b30e469a8d2d192a379c8918e05151632ec65b8b81163a32f470a8dff20e2385c2128e6502ba42c485a8dad2362327c6948f8d1f46396c6828de51b1e44da6d6cd35011a323c777cd2902a23ce264acf4916ce2d8c3de883f192938167028eef1f1a36b48788b412246385c2128ead196e32ec5718c9f1a52054469c90f7224632dc5718e17084a38546ff8ff515be332458e8e0d1c2618b471c8df31ba640945a08e5319ea322c70a8dff1c2e10947068e6502ba1e7c8308c13219543de3bc8f3917b61ef47d550cb9b863ef26d6cb1d1c2e10947068e130c5a38e46f98dd323022d048918e05196e2b8c70b8425197638546ff8ff516123bbc7c68c9f02a236b46e18d051a7234a458e8cc9197a3834709902521963ce43bc859f19ea3fe487b8fbd17ee2fbc75d4e39a0de38e48e450cba24633247328a591af2419c5e98b45212938168918af7220239bc6f98b1d1c2e10947068e130c5a374c6648e151bfe399437d8b5f16b6))) (q (q (ReplayFast.packedGroup 6 0x45f470a8dff0ff606e47de4f519ea22d7c70a8dff17663ef27a8ce17084a3834709862d16be3be47a88e151bfe41c47c58cf8a1db448c7a491a521da472e5af917d1c2a37fc8388d751fc23be4066910ca1db3d248918b071cca0ef45ad8b5919d243b26bacb5f22fa38546ff82a90dc23ef25afcb5f22fa275c76b8d491c2a37fc6ba8ee723964404732879f1b22179c84f4d919aea385470b84251c1a36447f28b5f22fa275c76b8d491bfe3b9c8e591011cde37cc6dd8e5b1f1a3484732879f20c6179c64088bd0e62288470590f11cea29ac8c54d919e9238546ff8d751dce472c8809123160e39940ae8ce722332ce488c4b87970e36447c98bfaa3972bbc6a48d751c2a37fc7fa8e650f3e304a5afcd751e92448c5838e151bfe3994128879f15c633a45af8cbf15de32dc8e58b251fea16fc58a4b5f9e92448c5838d7515c633a470a8dff1dce45f470b84251c1a39941de86fb16be2d6c5ac91011cde37cc6dd8e5b1e1647f47f28beb20ca0eb47a08ef11a9635448418f0f171241fa832cd7515c645f47a48e151c2e10947068e130c5a37fc773910123fa3f945f58f0b1cde37cc6dd8e5b22462c1c6748e65077a2d6c5ac8dd31baa0a3c84191611e1e2e266b78e0b08b23c92841d17d1aea385457191fd1fca2fac7858d430ef636a4841915b24622e228fece6502ba47fa785ce6f1be63d248918b0719d245f470b84251c1a384c3168e151cca1bec5af8b5b1a2e347c6e98e1f11b23c2a6bacd7522fa47f483285fb15162b445678b8116fe2dac6c15065a3fa35d45458ad1159e2e045bf8b6b1b064194545917d1a9221f46118ed6a0cb47f470a8dff21d547f66ba8a8b1c2a37fc8388e650f3e47f48328a8b1cca1e7c9135065a0ca45b28fecc5b191d41964eb917c9aeb2a2c577917d1cca1e7c5d78d7520ca35243fd8ed723fa26d459c8e60a3fb350c8be8d531c2a37fc70b84251c1a39943cf8b6b20c63b44866902f21d5308e7a49123160e39941288c22a0cb2bbc65f8d431e92448c5838e6504a21e7c72d906523fa36ec6748df3239639649148b25162b3db458a8f749aeb1b848bece17084a3834732879f22fa358c78b8df320de35d482f8cb71916396458c8d4921f9427e4da8c80a0bf3d2470b84251c1a384c8be8ebb22462c1c82f8ce91ef2358c78b8df31aea41bc732879f191639646a483291df22bbc609505f9c2e1094706917d1e2e358c6f98d75197e384c75d8edf1cca05748e58b251cb2417c6b7909f1cca417c6b78e17084a38348be8f171ac637cc6ba8cbf23962c9476f815d165642448098e0aa13f3de484f8e0b16624244648501399222cc60d3802722f5417e70b84251c1a45f46b18df31e2e35d465f8e652396384c75d8edf20be3de45988e0b1657385c2128e0d22fa358c6f9906f191639645958b251cca1e7c51d90131dae22f45874b319c2e10947068e1322fa3aec82f8f79166243c47a48d631be63c5c6ba8cbf1cca472c72c8bd31dbe3e348918b07077a0b2c3cf8b5b16ba2d646ac8fb11ace25944418f23193e3b5c6bc8f851e4e3b544e690fd1df13ec68be8e17084a38346b18df31cb22cac5928f171aea39943cf8fb11aaa2c746af84b9161e3be258ed17d17a605bc70b84251c1a358c6f98e5920de322c78b8d75163a39943cf8f4b01b238bc7048e3718f23ab4508899d1f5531e676b922718f1417e59890f11c2e10947068f4922fa358c6f98f171aea32fc73291cb1cb241bc6458bd316563b7c7c68b1d22462c1c1288ead213e382c82f8e17084a38348be8d631be6399472c825122223b1282fcc9120be3ff48b68ec51aaa29546b382ef1db2327c19b80d91c5e340407d8e091fee38dc6288a111fb9427e7a49123160e399412884591d892cc670b84251c1a3d248be8d631cca384c75d8edf22462c1c1de8b5b16b22cc470b84251c1a3d248be8d631be641bc6459123160e2d6c73283bd16b22f4c84f8f251e8622c451d916c96633de45988e0b1ffe32448888f25070a3c8a7ffd1231ffe4272888ce17084a38348be8d631be639647098ebb222234648f58de4a22345f45e985491c2e3b7c7c68f4922462c1c0f88f1110d2109404b916d1ace38346b18df31cb23c5c6ba8b1d1cca1e7c7568dcd1bba39ac0728f3496633d248918b071cca0ef45ad8b5908b228bc792509f99fa45f476f8f8d1c2e10947068f491ac62c748918b071cca0ef47568b5b16b202dc1c28a2f19223c8c70589911a4a359c75b88b71eae28ec5328ed70e723c428becf4922462c1c70a8dff1cca2964671917d213e2cdc8be8d9320de3d248918b0719c63854732815d166235bc88890911c3d2cc658e917d166245b48fc8e5b1e92448c5838ce319d638546ff90711c2e10947068e6514b20944890917d166245b46a48ad4a2433f848908f87239632fc54590830bf2303475f8459212a382c6bc8a551c6d44868be8d9320de3d248918b0719c638546ff8e6514b205741288e1f22422bdc65b9101219a429c58881c315bd427e878810f168a2c448664c0d9c2a37fc6064f879b2641bc6f98e17084a3834709862d1c2a37fc73286fb16be2d6c65b8a8b219a420c7c3877b213d2b566c98f4922462c1c6718e151bfe399452c908b125a25747184b319e92448c5838ce31c2a37fc7328a5909ca2cdc58890cca2fb) (ReplayFast.packedGroup 6 0x33cc8dc4c5b99e6316a68dccf31a3530466798c109bb733cc6ed51bb9f1a33cc8dd4ad395a6399287eccf321f92b766798adca427484c7324c03a17e300a6efcddf1cc940e66799038a3ff37bc8ff4d8f9bde363a8a5cfa522953af66798ebca3a7474c7324cc7998e39928a6d14d1cc92bb65768e64a2e345c4732506ba0d6399257ccaf91cc9435e71b90d6a2af2f848ab5177a1da45da609ccf31825463e679918ea33742fc8cd507799e642e2633cc671cc946568ca8ff097072f845c15185a17e461288dcdef22353de66f78d8ea1ff43fc7324e4b9c963e32798cc9f1f193c0685f8f00a0c7418c7f84e759cea3e3277dce0b1fe13b165f08ec49ba3374473251139fe2444c7324ebf97c23afa768ccf31da12c3e6798b0ea13b427477d4e99a1e23a62854cdef215136ce85f8db2a12b42fc84a5093a17e424a7b6ccf31ed942466f790909ecb2f847b24f639b223d8a846d0bf2119422e85f908aa2f745ec7984ee997c23ba2797cbe11e5d3cb65f08f2c9e5745ec7954f219aea3c8278fcd751e3d3c766ba8f1c9e2738dc7894d8d9c6e3632730ccf31cc131fe84e845498df35d46374c759c6e31d2640ccf319013a0e6798e829e933d2463f88ba9b9733cc6e54b01a17e459c7014b0596022c1272dce371676107c4638c749bd330bc61b8fda987330c415c8faea0db32dc836513f985e30e489f4d9790a2365a5bace371b1a2dd46f44b878e8e41427c6cf8d1fe1459e86c88451c553fc67f89167170e396c7bc9076a22b39946758b45222942de68c8db0984336046108c9aa0ef396c8b39077216d312e6258c49241142de85f9167166e35248454edfa0021d0c79e4f7997ce338466f8f79226e08bc8f851c7a17e471a8b3d1671dbd3e4e5118cc0a2cf3fc40669166a41338ac9048d851d353fc66798ff11f263be46a48aef1cb636ec6f98c131cb141de4969076a3f342fc845909319c639c482e83830b8e436a7f8cff11cb647e25b7d05d1ce331a47388c6916de42dc8c44e719ce2311464d4b01960243328cccbe1196e466285bcc491935306e6798b47032a2c3a843ce65210e418a611cc3b184530866358e9a983f307c6108c1b235242dc03f8f7298d72d7c6c25123801a38540c791231f55427e5d98bb11fa5322642b8c889a072e9c6818bb31fa52b8e69a8f3aa2032e8c42883491b9136461de8e649c6f23ec732517b93de3992878c2cb1cc943b640b8e64a13b12fc7324d7581d6399285fca591cc93e9637d8e649bdf05747324be184a23992679c79f1cc942f65d38ba91ead3a7e0668e9e971714bc5c54bc197a242225c5cba31699405e32a90169d3f2fac68f8d2b1a0a3a7c32a8a8b15a22fac68f8baf176234146fe8b8b17d6347c6958d050ef6394c0068e1517823f745e291e4971747cc86991091e1e2e2c7328a9d138e3abc61a8c2f1d0e0a1479a90bd1be636ec72d8f8d1c2e10947068e131c1618b45ee8dd51ce637fc6798d2b1a7234047d18bc517c133ce64f91e71df244e48668cdb19e53a7e1dd9109153a271c74f8c35185e2f146f74e9f875e38545d88d2b1f4e38a482091a11f563a7c69a8bc3217e3e925e0cd2b178645b270ac6b9229145b6729800d0ef634d489182851ff133e6674809702023cb26d5cbed1a4e249c6d5908117363f4c3bd4f259a1e42027a1ccb70202481a7ecce5324093bce5a18ef2a3cf32ec57791e699e333743fa8cf09f4323ec3cf837716512f268a7891d1ef52f2e87f904e9f8f384c31691809d6f2f945c08b7f1a3e3adc583c87d160d36066228c491b0a360256dcd2d1a6e341c6048d2715b62a746e6877b0776394c6d48fd11c4e3f1c80587791e723cec32a807f10863a4473b8521022615246f18bcb17923e847ec837d06b240327e3c35f1f8d2d667328a591d3631a48aa8d8496b7384c3164b5f988636228c8ce6511f6464272ecc3b0df23c5283ed07d1cb938867a48e20a2d33d248b451979e92465a656ce5d013205fc65650d99e9243628c4d1891cb93b0e7a48ec2a34b469472e51a19e924682649cf49192536267a48d889ce339c472e4d819b023972829cf4920a52d467a48b50a0033d2480050299e9240a274dcf491d352db67a48b6ca1b7436c72e4eb99d723972634cf4918d1437686e8e5c9943328472e50b59a6a310426a90b4960f1fec7cd51238c862f948444b2d9a2e3a7a678ccf11659308e5d28fd697b73ed46918abf193a2f6a79ace650f3e2a2c8378d7d1b263cd47ef51cb9a0a2fac7d04f519cca43fc64f8e17084939767a48e5ca2fb38647884f499e9245f40668f511e9245f46a487fb2396308c76b4f5195163d427a4cf4922462c1c5af8ce923952d7e5af8d6f1e92448c5838e65077a2d6c5ac8f431e4a22c467c916c96bf2d7c70a8dff178235d484e917d21da43c48c18bf31c2e1094706917b1c6e051c8be4e37a2ce47647058e531bb238dc4098ed71cae36448804bc1a22e3be28bdcd7517022dfc8be917b064e051c5e051019c2e10947068e130c5a3c1a6bacf4922462c1c70a8dff1cca09447738d75220233e476b8d492396025c7fa81c31dd145ee84e917d21da43c48c18bf3097238dc3f288cd22f535d67a8917d1aea2b8c84f8c6b1845427e0dc916c9b233d248918b0719ce39941de8b5b16b21f7c35b8f24a1db43b48b68cf996be)) (q (ReplayFast.packedGroup 6 0x3b946438f9f97023e7a68bc56317ca345c7ef4ee598323b927efcabf1d1a003481e8da3037e1ccc7818edb1f3d3e065ad90709cb3384c3168e731bfe41c2725cf8b1c9639cc3168e17084a38347094e4b9bfe41c26c9cbe51a3e26dc7874b5b96b637fa837ce011df146365cd8b9923192e5685e8f951f3e2e5467e8f569c8b29ac7fd8e45214544768f29040a2db2fdc8b6911c9dff37cc6554b5b96b639ca655ccab1dfe41ba74cc00f1d3141be8e4906f1b26392c72c8f81151641bc62d8fde9c97392c77c4d9f94f2324c7154e4b819a32aa6bec55908b63f72651cb470e623c62655ccab1c1a385c21250d796aa194c86b51079bc62ffa5c5c667097238842548f7c995741bc6c98f8119562e2c5f1910720c6328c77d85491afa3f7c7258ef910a2367c71f80271cae394c8378d931df243a46bf84251a9247d482e8e5923922e845e38bc31b92357c2188e7505c23fdc79881091e5538fe5c58df09e5714747954ff79a7e27e47fb4d9f8a9219545f18d9f181637c26bed06f1b2635f482e8e3f1df20ca48e44ca3a0de364c7c08a8b15f23f7c8e48ca306523be2883ccab21d22e2c6bf906f220e41745ac8fdf19e632ac5c5910716b23e0468791c9175e3cd2679cefb19e647247c08851174609a45458af9141e32dc32a8be3084a34146958e5902023b147748cd31a8a23cc8b18f110ef60eec5e391e5201a355c516847b232a3f6c78e8d5518bd2d6682e8f81151641bc6c98b591df239645778ed099473e046518e64a20f441c7c08baf1476126479a4b8ba0de2e2c7378b8b164633ca737cfdf1476441a679cf81151641bc6c98ef918b63962687c8511a1d35f6441895d1f0247cc5f1906f1b2635f467991069c973e045458c5b1cb12e2e655906f1b263e0476b8b8b20c62f8c32a8e4b0a9238fc77c91c91cde34ac5d08d5f1efe2d32737cb8b1f0241bc6c98ed720c638fc77c88511956392c2a48a8b15e619545f18e131cb24724695832917423f7c7378f7f169a040475d843109722f1c6258b5518fe35540078f431bca43c485b8d6f0ef60eec6ee8fcf1b3a3d346b38849201a35147744f4d894e3d346ab886922ee37e263fcb5521ae31fc3718c209c7f3e045458af3136a38fa725cf811516418c579906f1b263bec7f8846f1fbe392c7c08be3045e47c2725cef91c7f41dc72c4c3998723dea5c5cb8b175e47225c5ccab1f0219545f18ed71c262a2c8378d7d220e34ac5d28b8b1afa2f8c8378d931f0247c477c88351c7d2e2e7ef8e6f1e6a040475d826910a22e2c77d8a0f1e863ba46f28d45216e0eec6d4900d0026355c6d78dc91c2e312c396842522ee39d26fccdf91c95343e32a8ba31606343c5c5c2690caa2f8c7bf8b8a9c7f3e045458aef1825313e6a4802915ba313c73a4f7f9a0a2b0c8f28d9e9f332cec8c84e6fa0de3f7c7378e4f1af92d665f1822f23e139c65ac8e709b332d546c64cab99562ebc8e44e6f975e4722655d06f1b263e045458d7d19563be46a490fc96df1c1c3728f569957441c1948caaa32324cc8c88ca5070a46945b751379be23ab46048e88988724cc8c84d8fa2ce417485c8c4a9923312c715905d18d2319c6c44cab9afa41bc7ef8cab1922393c6b14caba20e384c6558ba11f022a2c8378fdf196e35f46728ec51c9e3aec6c78de5188635bc89b8d591f022a2c6728e3b1a962cd465b8ec51ace39bc14a8d991f0221445f38d591ace43a42978b8b1f323dfc56180131cc638fc6bf8ed9218a0b5c64f4d99a0c62bcc70b84251b32357c21880e51cea3b5c54c90ed20521f8c8504d9997ce18dc5458b4d1b32474a89bcd431df6283c8fa8ed69887393c75d8c43226d32ae79a8f80988733948f04c839906310c65552099af636543bd8b299bba0c9c6604e77917e167c79c8f3b108639da566cfbd17662ec45664ae98bce32028d3cc05245543c659d90d71b1a0f8c6104e198ad646946c64b7797022dfc68f8147019a36c47218f9ea0fb1ae4321907c9b9f34dc6e7517d996e33a422c8ec49d3332ec74c51bf8c5a3b8e7398dfe9d33127c74c4c37800e084c69b857b186e46fc7714bdb8d722f6a78ccaef132a3982630c73718d944a669f912897e72fcc1c48c3724561dec7298ddd1bde003419390891ef6318478c8fdc9bdf05fc04c8fdca0ef20d483b51fb9df2393c8664ceb99d63aec8fd51cf8a92473a71ec7e51c7939ae7de8af11836413a5accb5900462d7a83fc29920fd42e60fb88c71841421e8388fe11c9e43327f8d0871fe133ce67985491a562c245458e53116e37743bd8d051a4a47c467e8ef91eae35245e28aef172a479485c8d5f1cd533e65f08cf89e872f847a14ef3a17e3bca7a8d1e71cc93e867d08e6497972f2c7324f8d9ea23e32588d0bf162144666f791189cd333cc7344bf9a17e2fe264fcf8d193e0424462917c993f327c2128b77153238625a5ccf3169547866f791e0a28742fc8a1521f9bde487a788cf111f19455685f9154976f42fc5db51b39bde46ca7d2d0bf1c053cfe7d28f3e9adb43c46b652079cca165466d82510df6481c6618f3ea1db43b48d350c79bde431a6bacbe11aea2ba2826ccf32099482e9058e649b6b42fc6da4e3799e638dc5944ca59c6e32928e2d0bf2389399e6f78e66a15737bc85550c5a18a3fc28b5d16b1cc939e685f8e78a373) (ReplayFast.packedGroup 6 0x30e477d828d15e234147298dd9207635ec8408cf71dde3cc44f28c6f15ce26147418e751d5a2d1c89d8e8899031de46a48c8115ce3c846378d6713ca2e528a7d14f138e2a7466d514f9c1a2b446f090631a0a392c5f28d2320962fdc5a58d511df6453c7068ad11bc23bec831800d0eda2afc7298c9d1af6370c6448ff11f1245b470b8c0b1a6e344479d8d6710863c7c29d8f10a2db398c6f8514f9f6a422415481b91a920f6c644914f1fe21dec6ee8f8922da35d470d4cdb9cc637c26a8ce0d1dfe2b446f08b4b17ca348c8a08d051c96384c316904b17ee1c346fa9081000e1dec729800d1f6a422415481b91a923544644916d1c3639cc6e98c8b1bfe336c718859519f63cb46618cb722963e2267dcc391ace04245ca516d981634dc7d68c3d1c692d2e7068ad11bc22f94691914120c634147258e130c5a2f747008bf71df22d2c5f28d23228234148258bf71bea001c8b68d05001a1db47298cfb23ca35ec7fd90411a2234dc3028d031ff145b67da908907b63c3c3bd8e531966048c8b68d131e721b942908f3696973bec7228b4b1f114476006911d0ed932267068e130c5a48ac6444dab974634146918be50e1a42046d58ba722d93ebe68283db0ae63ebc8a74b9f9a0a00343b68dcf1ca647946bd9040972b3ce469c8f309c8b30e47a88af91e623bbc64750b59c1a30e45688de117ca348c8a08e431df6392c709862d2096380477c8d051aa62fdc8148b391dde3cc47a88f890bce42d459c8d051a462f945fb8e53229e35ec1ed90890eda373c6e6904106ee479457a8e82a16b00347da90891a920f6c2b98f6d229e2bd47d7c77b1b5247947eb8c411f5d373e61f8dce9ddf34e467f8eef1ff2167a721cbe51a46412c6a98e43205242d47068e130c5a380477c8af117ca249c7298d7b1a9231d46e68195168e398285ac123001a3ed479b90b51d5a3eaa63acb8718e9390e4938d051a462fdc7fd86e514d61dec7298e431c8a22dc5ca89d7190e2e7c3f98b33185e31046778c41187e30bc53581e3231a2ecc27c8fdb1fba069c6148c2d1ff60eec6fe8f030ac63cca677c77b1ff6069c49384e705ee43e47148d8918d233bc6338a9b18fa35a46e850299c1a384c3169033245739cc6ff50e9a1d232bc9154b619d3631245b08d849f6f378456890291f6d32be6578f9f1b46383477f8e130c5a45a460b51a99a723bba657ccaf22d230647068cab031e2f946919089157e3274746876d001a2a2c7208d4d1ade3ab468891f51df63f1c23e91a89a233ce46888d351a6e3f742ed9040a3eb30e43029112995f383477f8e130c5a45a465791f51a4630628face0d1956063c5f28d4d1c2618b4844800d0eda2afc74691f51c1a32ac8318d4d1d5a30645c390411526448a8facefb08fa30648d49180995f3e7c6d18c17965a487a8b4cc19234242628d4c379080246a47b35123a302100442b8f669b9b37648208df1186230bc7bd8c4aa45743a46b78be5245632ac7068be521d235bc709862d08d2063c7398e1f1a3e19546e683bb1ca637f4743912318d24262915ce0d1c2618b48ec8f071ca648aa71fc85700ea3d9a874d0e91c7e3bac8cb9169213138fe59a90e89dd732ac7068d4d1c2618b40a38f9f1b462cb47754b359c1a384c3168b351ce637fa59acb3515163ef457790a91a921f6c7b651a99d5a39f41d7800d10ae04847a48e891f5a44fc2bd91a8983331a484c50e99c1a32ac709862d21d232ac7068e130c5a30645bb8e731c3d30667208c191c7e395a60cce0d1aa6384c3168c19182e347c5f2818f211232bc6349098982f476472991f3206639cc6ff50e9a1d22ddc7398e1ea1d3383483190e9182e38fc72b4c93a132324c76b4d7f801a47645e0cd1f17d62f02874ce0d1956384c3168e731c3d305e70686551a3e2f945458e130c5a305c8ec8e011ca63be47878b391df6352481c4e5798d2426271fd1a1213130667068cab1c2618b47398e1e982f383432a8d1f17ca2a2c709862d031e17ec844800d1ca639cc7878dff1df641c457c8c8e97e7347c5f94c1fa3b23c1c72991f2a067383461c8e130c5a3804817910c995f19545f28b8116fe00343b68e53207a3f548d38469031e3a1a568ce0d15a137866f08e0d9c1a30e670b842497ff1cfc32f8c2098eb34dc73bc76d1a462cb47da8e769707136c7fa4b5383422d4a827c5bf1fe93c664ba84190b7640c2903caab240e3fd2651c9950e62328c5748f8895fb41c47c58afd159a322459c8af1136a41dc78c904ea097456c3b6904a9c0f2bf48388f8b1c0d38d684f8c871c6a3f526aec58f128a403a703cacd032a2bc45878ff49ae335c47038d5c9beb39f46ee8df4a02f3fec80b8c88a1bf12e478a51079fa2441a56dcc3d15b536ee6dd8efe95a32b44709862c95a32bf47398dfe95fb2bf4568904e9bc3437c6f04aff906a3fd283acd3f20e93b9e8388f8b15163b9c57f8f89209e04045c14c89a0e2362a57fcaff209d3c7e79084c91e3d34763998d331a3a1c9c6868c889e03231c7804b5383ee2d4c63a4be997d21dec6ee8da917fe0c9c61c51a98c86348c5f2818f21122afc64e876d23523f445d78d351e723cec657884300fe40cc2908fc31bc540ce3218d2317ca063c8448abf206639f43b685fb183d30968408c2521093e7e5bf8f9e9a0f341c6d1876d182e)))) (q (q (q (ReplayFast.packedGroup 6 0x3be25bdcb7f170235bc885877b1faa394c3bc83bb1bfa37745458d510c5a2dec23483270caa2f8c5c38b851be2312c6b190511f4e42e4743914321c52dee5bd91a91c263cc25bdcd631aa218b47398e0d1bfe2d9488b8ef8a1bf437c60c8d510c5a2dec60f8d510c5a44aa5bdca8b1baa35443168b7aa1bf30646ea8caf21be44145bf8b810ef608bc7ea50dfa20a36a400983bb16fe2e043bd8fd504d219545458bcf20c6358c86f8a8b15e62dfc5c091050ef63f545848ddd064e394c3bc83bb1bfa19546938be7197e3544316892721323a6c6218b8b1dc6396a86fcff11c1a323a870cd27124e43825c5cbe7171637a486f4e5b989637c469b8f390a42417458090ea98872cdc5aa91151886396c5908e751d8e36125e7cbe710a235443168bcf174637246a48bcd17a21cb48028d63180e374a657cd510c5a39cc70f4bc195f2323a811cd510c5a39cc6ff9116a0fb35443168e731c3d2da60fb8d80a25714f46948e731c3e26448f98e53116e1de48d6912b1c262a2a895cf3102a244aa8d6cd290dca249c8d6517f9df634a46a38f511e6245fc0a88f5696f738045ee8b7b16ca3be25adcdd51ac638346ef8b5b1df1377e5798c8f19c218ec6ef4b65a416323a86ed2011c263cc2871c3711ba541465f186551a4e3c3c6ee84a7124e1dec82883bb0a9211a418a91cf214610042908dd3238a386a6eacd510c5a375473990e321ba2d945b48d8120fa2d6c8118bc11c3e32bc7758b3497832fac6bf8bc11ca6469c3b64d17965a345c006876d1bb233026eacc191baa468484c4dd59baa43a48a790911ade392c1548ce5191138ee57c91ff1f1133966728d510c5a47fc71d8f891ace32dc7398ec51bfe3fd26ead0e9229e42446a8862d1c023be459f8dd51ab2453c6a8862d21d2380477c90911e7a453c6a8862d21d2348c5f2904b212235bc6a990631d663de463a86e51be2304490f4dd59df611f46ea8af1051a35247304dd59aa218b46918be5209642446b78bf720c63de490f8dd5165a00343b68dcf1bb237346f88fdf1982312a71dcf791c76352c81e4f3d967e35443168e731bfe381c79e90010e85304681e87331cc54246608909098eb302463a4c11a1520aa464450a999ca4782848ce4b1aa218b47008ef9167e424466490a9182235443168d2317ca412c7008ef9167e42446728c8919b242a46a58bf70dca375481e90891a0e199c7318df098233bec6088af115da0a345724c11967e424466c90a917ca348c5fb8d510c5a418c0da820d0fb63e246ea8aef211230446638e83001a373c73a8b331abe0ddc6ec8df1227a312a572cf8915ca3a0a81ecbe51a4637546e99089001a1db455f903d1d1a327476d8d111fa62e6c7434ee795f2283c7734e0d9c1a3e0272cce0d1cb12d6e7068b5b222d2b365688acc995732ac7068fc69c2738347328e130c5a39cc6ff8baf2392445c6f98ef922ba479c7054ff19c1a3fc28c0d1811955474670691d0a43f487c77f4f119c2e3c425bdceff1c1a2dea817cc39205d3c5e7068f169ac738346b18efe9d6730e47594db59b6a32aa801d0031dfd46ee61c91baa387470c655513995a244e2798cc391e61418e70690629f772b446f08fba98e32b446384d519c1a384a70fce1f1955438e70690e29ceb30e473a4efb9c1a3bea7c4cde115a23e226e9cdd31dfd444e61c91129f7337845688fb89bab375477f4e439a363fd2783ce0d1956384c3168e731c3d453e60c914f21d23c1c8d090989e0f3834709862d1c863c1a5f0cc39083e1e3c6c28e7518ae3572640ce0d15a2378477d8be521120aa46a48c8119123fc45f04b4b9c562d847444e439c1a384c3168d6f1c862d2c6a88efb230e36ac6918be517ee2e8c85a8b9f1be242246258c3b243136ae7398dff055232245078daa9697390c6b78b4b216a37c462592091cc5461e7069187216a3ed28c3d063230e30e45f28d23228234148258bf71812302c69b90411c6a3fe461e8de9197a3f746258e2b17b641746c48d670f1635b479851878372386a7dac1b91c3542d66828d2317ca412c5fb8d37187e38d48204e439c1a35bc709862d1c8642d46a88ee31c1a3ab477d8fb5230e38346828d2317ca412c5fb8d35208238d461e8c411fb635ec1548e5319121de467d8daaa30f426474d91871b1142d67068ad11bc230e47218d6f17ca348c8a08d051c96384c3168e0117ee3be45a590b515e2328c6448eef1e6239cc6ff8c1b179536ae7f88ee6a0831dec6bd8e769f6b38346918be517ee3ed46ca800d0eda2afc8208e53193a373c6e18d1120c632246b38af91dcd35466918be517ee35446d58ba3173e3ed2721ce4303723b5a721ce0d1ade2f9469191411a0a384c3168bdd1c022fdc77c8b4b216a390c77d8e451ce637fc735514fa29e30648d09098a29f43a460c8e0d1c2618b48a78f06a0e32f948ad818f20e21db4707905ca1cb43e482e8c0f193541c66f08ad120e2408c2fd81471fc2328c5664eed9c1a1c348318eed09c64392622cc45189246225f0cf891e370eb45f08f1a9903383477f8e130c5a37528a7d14f19023ebc4e38a9d1cc637c27d7cba317ca348c5fb8b9f1f6a3ebc8444c819902271c54e8e631be132067068ad11bc230e47218efb1c96384c3168be51a46380477c8d0517ba2fdc8a090b5051a39147c48c811c1a) (ReplayFast.packedGroup 6 0x2c7e5458af3167a337c58f91151e022db40fb812921193ede6a8862d1ce637fc5bd8a8b225a3edc7548fbc96db2d448ac8b6c9f6f45647db4ceb99d621445f3906316f644b459e90530f6636d47a2822f1ade47646df8ecd22ce440476b50539c1a323c8968e4f22b2414c7dd4db59aa218b46a48db499d72dec545912d1aa218b47398dff1baa33ac5b991171b0d2dce5bd912d167a337c84680b32235361e66f8ef915de361c8a68b730eca40047b0512d9baa358a5bdcdd516f644b46a88dbb1d7635e46a8862d1ce637fc6a4919b1fe944b65bd912d16a6408c428865504d237546ef8d63188a31a45c08b7f1af235443168e412286374c68c90b70ef60eec6ce8fd51d3a402c1b88401213a2fb47b391d7201a38ac8c4913f185642b46868d0b1dea31547ed8869145226fc7ac8e90a25b2e045bf8b7b1af237546a8862d20c644b4884826910a22f3c6b191431ba642dc3bd8e531b523f5419780130a32320a884d1091cad44b66a8862d1ce6387a811c6551baa377c6b18a8b17022dfc6bc8d510c5a450c8118dd31a4a26448f987070ef60eec7298fd51d3a402c45b846906e244b480a8f6718ae30ac8984bed98ae31747b34ddf9ac6377c1348bed1a4e2e045bf865510a244143bd83bb1ca63f5445b8dfd1d3a35443168e731bfe35e48a18dd306e210048438e87213a38fc7158c4b1d86417485f8b091c0643aa6efcddf1ac542766528e7515162c243e6900d025e3bec84e8b511f71377e5bf8b811a4e38345b2877b1faa394c45b83bb1d3a19546bc8d510c5a377c4c8853d210e450c6e94ddf9bbe2a2a843c3711ece25dc80a4ddf9aa218b47398dff1c1a377c8434e3f8f7a20fc7ee4b658caa2f8c54591f31e1e2f0477d4b539aa218b47398e1e990736bc6415109951635446ea862d1ac644246b7809f138e2d4c5b08e731c1a30146ff877b23e62d925a9ce2b1c5235245a951099af237546a88d6322862f8c8318b8116fe18b4884877b1faa11a45f19109077637f474e8ddd0ef6349c32a8a8b1ba60dc42008e871c7e3f6c5c390dc96cb2d94843d0871df12dee5bd8f0720d634b460c8d511baa36ec75d8eb916c2350c6b78927138e07ec77d8e891d362d145aa87d11b1a2dd45b44d439aa218b475c8e731bfe2fb46a18dd51b763aec86d8d510c5a2d8474d8d271b861dec1dd8e531d3a1de48b08e530ef21dec8ad8d510c5a39cc6ff8d371e7232bc885919f19120ccc83e905c995f2cdc6038caf1ba634cc6c251619fb6352459b8c07195e374c68e8d849b8735443168e731bfe370c8858c88a1b7436c64486771a9235443168e731bfe37546dd8ebb22c2312c7fa905d21b2466a696d06b1aa237545bd8dbb1d763c1c84c8b6118d234b44e381fb180a1dec6a48b5f1d1134b66a8862d1a5a374c6a48c0696d307dc6354eb99aa237546dd8ebb1d7235bc49389c703f63bec7148e2b0fa22da45a28d989d733ae46ff8d510c5a39ca75ccbed1a8635446ea8dbb1d763ae48858c891b861dec8ad919f0cee439275cceb91b66393c7fa4db399123fd44968db3233619dc85c905c9d7338ac8b0cd510c5a37546dd8ebb180e374c8b08ddd064e3ae46188c2f1ef53ae66a8862d1baa36ec75d8c071ba6390475c91611ca61de41dd8e9d1bba1dec61b8f9123523f6c8838d1d1fb93ae664490db9c9e3fd25afce9b166e35443168c07195e374c6c2828f16be3b240fb918519112d4e5b48b37195e424c5a98d80a217393c7fa506b9aa237545bd8dbb1d763c1c31690df20d631a47398c451bfe442c77a8e2b1706436a885cd510c5a41ac7398c691baa2dec783910b1c9635443168e731bfe3ae46348dd51b763aec86f8b4320c62f8c82891610ef637748ad8327241e436c7158c3b1ef63dc415c916f23f1436e5a18caf21b607dc8cd8ff4995f04644639092a0d72dec8358f06961f2d0c1468b0f1fe9437e6a8862d1c023be2835ce4b1aa237546dd8ebb0c5a41ac86f89271df632bc7398dfea1bf392c6a88dbb1d7618b486f8b611ce637fc5669051195e39a477d8d5f032a26d408f8e75235e3a24625856f10ae41742908c7b1aba073286fcd510c5a39cc885506b9c9635446ea862d21322d847398dff20a234b44e38a9d1e9141be6a8862d15e241ba885ce4b1aa236ec75d8dff159a41446578efb22c21dec6ee915b064e483c56e8e7522162bc45aa819520d5442e715868500e63df2734caf11cd23fd2657cacd051a2bc47348ff495c70ddc5744d2d97c6418c6938d0522c21dec1dd8e531d3a1de46968fdb10ae34745714d2da2b634dc61f8d331c6a34b47ee50519aa236ec75d862d159a374c7798ff4991b46a40a88cff191a001a5b4c8c716d12b8e5718fdc96f72dec8288dd5195e442c5bf8b8120a232bc882877b1faa08bc8288be71baa32bc5bf8b81220a1dec7ea8519179e418c5848e530ef2437c6a88dd50c5a39cc6b18dff1f4a349c6b78a8b1a6e3ce48708d671e623a6484c8d8916be2b6a7d2ce1b213243647d290eaa2172a2c5e78ff116fe2e04882877b1faa2c246a8862d1ce637fc11790ea96f731a484c507d9812398a5e7d1051b52004c5bf8b810ef63f541dd82690caa2f3a828d0511baa437c83e8b7b20c62dfc5c08d6f22161dec7ea8a8b1aa218b48958b5aa0a331a484c50239c1a37546b190231bbe)) (q (ReplayFast.packedGroup 6 0x3f745b88ed718ce2db25aacb391af237545aa81951e26107c6498c6716d9381e7038efb196642247038efb1966392c6a8862d1ce637fc77d8e4321be2fdc68f8beb1c8245046e98cdd07123b946258c8116f933766ea8cdd22822fdc68f8d051c960aa48738c8921762be422c8f89075a455c7b28b2f1e6142266f88c4b1b2a398a721cb391c8532ce6ea8d8d0e7e197c5b64e079a3e2fac6ea8d771c0e32cc38690890e1a2fac68f904b17ee3414605802721021dec0dc8c3d19223fac7ee50899be2312c2e584b92102394c6ee800d064e422441d8f7c9967381c86f8cb3004e392c6a8862d1ce637fc7208fd921ce374c7e88c5b209e3e22659cdf11896172c5fb8beb1a0a39048738d95196647947ed504fa09e481a703cd510c5a39cc6ff8e071be22cec5aa8d1f17d637546bb8e411bea398c6c98e53001a42246a484e31cc206e470d91911246194c73a8f13086235c2730cb3b21be41bc0ca8e609c0f009c6058b3b17d6347c8258bf71a0a439c703870d2102394c00691491fba30f661e8d3b1c693f467ec90bb1fa2009c6058bf71a3e2fac6449017225e394c006914913ae3f746f18c3d1a76389a7e9cfdb158545c66ea8d4922e1321e6438e351fa6314485e896521652c265829063161240ca574ce631be130265c28e4b1aa218b47398dff20c636ec75d8bf717d630246058c3f15d22e146a8862d1ce637fc58290631b763aec6d38def1c9635446dd8ebb1b4e418c0138c3f181635e43168e731bfe2c145fb8d1f17d634146ea90711812398a838d07120523fec535877b0776394c6ee8d7d1f86321c71a90751d3a22dc82e8fad1fa634347988c5718ba2ea485e8f6f14fa3c446e94def9bde351c58490329bdf009c6058c091aa218b47398dff17d6405c3bd8def1d112ba677d8ae91af237545178fa121be0aa46448ce908b23d8c6678d491d7d2ba684d8d9f20ba2ba46ea8c61181630248318bf71a3e2fac6a8862d18b6322470091c11ea23cc467f8d3f181630246828bab1a2a48041c48e88a383470464b8b9d173241647d58e8898c3437c1548c8922fa3fd2574cf8915d2437c5d18e89071237bc7d586f90bf2318482c4ae9917a2bfc5744fa19f423752584cb091fe9316e62d8ff4a13730247314da7a0c61a6c0138c3f1816347c5f5852f17461c34840877b1b4e3f446be8fc320ea426c3c04b859aa236ec75d8b851df637ec6f89147189636547318df09b2b347c5f582991b2a41fc59490e6a0ff26dc83f51479df637ec6f8906317ee347c5f58d051baa35dc6b991471e361dec7298ddd001a061c8a49089195215cc6078fdd18823f5c5d18bff21bd3c6e6fd8df11baa28bc59d8e4b1aa218b45f58d1f209638048318d771e3637546fd8df11aa218b47008e0f145e0ddc71b4e0f9c1e3be278dcf8917fe3be45d18f1b223a2ccc70c81b91c353c6e6a8862d165a0aa40dc8d491ba6322478d8e1aa23b35443168e731bfe2fdc68f8beb1a0a37543b683af223a38d44db8d0d1d92400c6448cdd155611641d68f6519863cfc7fa4bff945e0ddc71b4e0f9baa0aa46a48c89196e383a71bcbff1c6d451e5f58d1f2096418c5fb8d051c96439c7318c0f228e36547298fdd001a31048448e350ae634f47eb8f3115ea2e8c86f8f5106ee3af47c44dfb9baa35443168c09181645046e98dfb1baa33746048e4b1aa218b47008e631a922b8c6a48dd5209a3be41548c89196e3cba571cf8915c63be415481b919123c6c82e4dfb9bf60e247444dfba0c630fc6058c0917d6347c8258bf71a0a35dc8738e3520ea34ec6fd8ea51d11439e68f8beb0ef61db4873514197ee347c5f58b2d1dca45025c2cd511b763aec5f58d1f209618b47398dff160a418c5c290631a3e2fac0138da91816418c3bd8e531bba3f0c00691491f5936a68408ffb0e1a40ca5c2cdf11fb2374c5c28df11aa236ec75d8beb1a3e412c8318bf71a0a37547318c0f034e26dc6c98d950ef6394c6d48fdd116e00346209089190e38d47768f9d1a2634f48148ba913ae3cc45358f571c3629f44918f10970b312c61d8b850b960c9c90c91789e233c446c88cf09fb32cb41478fd9001936365aa8b3b0fa228bc6c64fab82fe02647d54b659a3e2d927dbcd631f6e35e46a8862d1ce638346a48dff1c3e35fc5bb8e531f823bec6de8ef915162ce46458b771baa43f471885fb21d633a488b4fb79f6e35443168e731ac6383470f8ead1bfa3bec5bb8dd51b7a3be47d08bf31be2312c8c18c9a97e730245f98e889f4328bc7d04fbd96ee3ef2707cce91e5d37f632a8d1f17ca418c5c08b7f0a923f043bd83bb1ca637747e68da71fa23f546fe800d031e11a47078e87179a473c88f8eaf1ab630fc34d802720ea3f0c84d8fad045231645ea4fb79a923eda88bd117242643aa7dbca8b1baa35443168e731ac638346ff8e1f1afe2ddc32a8e5321a63f048f98efb1f6e2ce477c913920da33a47974fb79baa3edc6748c8e9f6f2a2c88b8c8f24273be465b92129e5f11647974dd59baa3edc6bc8b7b19be2cf484680b3223537566ea8d629f6f3edc5bd8d511baa36ec75d8d510c5a39cc6ff8ff51a92300a7dbcc191f6e2c7c3d98ceb16f644b459e8a8b1a9a34a47a28cab1ade43fc3838c8d1e612c7e7068b7b19d62c7c7258e3b191d2c7e5bd912d19d62c7c66f8edf23c1) (ReplayFast.packedGroup 6 0x2f0c78392311baa347c84f877b17c640d46c98cf7184940d65d88bb31baa2f8c68f909f0ef640d480c8cf521a642c4902908519ef375484f8a35019a1b8467b52319baa3c5c9184bc39ac62f0c5458beb1c822f946a8862d1ce52f966ff8be51baa39047e0877b1f9a30cc1dd854915162bcc32a80cd1d3e35443168bdd232e303c0d38eb7223e39d47cc8d951bb643e42ec90771df2367c2ec82e118ce025c0808cb722f638ac4e08c6a9b3f1b847f050f99b3e43e26edd0cd1bb63be28cbcdd51f82394c3bd854915162bcc0668e9f1a3e35443168bdd1cc631148cb91991cbe2db45d98bb11ca62c1a5b6d05d18ce435c5b64e5f969637a472f8e751672176465b907716f12ce65d98bb1160e41728cccdd51516398c74f8c45232e03348668ef921d6466482e8ead1d6d2f9677d8ff117ca2ce468d90eb170247ca5f2cdd5019a347c5f28d510c5a2f7477c91391fc22e048b14beb9baa2f0c0668e9f1516354431686e117d63bec5bf902f1baa2f0c74f8fdb183140be6ca902f1aa218b45ee917d1fc23be45778d49182540be8178e731bfd2dfe6ea8bc317d63bec37080cd1d3e2a2c6a8862d188a2dfc6a8862d17ba45f47f08ef915de35246094b7fa05e39cc6ff4b819ca62e045bf85fb0dc23e6a88fcbaf200e3694143858f223e3574784873d19d932de6a8862d196e025c0808cf91fb232b47324fd98b2a3f646e951978dc237526cacc69232e3652817cbaf20c643348759159205d3f6e6ea8bc317d63bec37080cd151635443168bdd1ce637fc7ed8baf20c6372c86690eb22b240ba7edcef91fb645f47f04c45988a31a47144beb9baa418c74f8d510c5a2fac8d28c691ce637546ff8fc1034e35242a483151bba129c8518d670dc203345458d510c5a2f746748a8b15a643f48754ce99df23f6c7f08cb719d23b128d2cbeb20c6354431691a51ce637fa8d2cdd5234a37546078eb721ca15245f28db71c56069c18a8fc11bba129c8518e5307420eec6d286e10caa3a7c6af86c517f946962a48be51b6e38ac74f8c0f1d6e43948d281a7062a3f046ee84a72146359c1dd8da50dc203346a8862d17ba355477c90cd1fc204048bd8d6b05c239d42b382870b1e3dda5fecbfd1cea0b5c143858f1aba447c7bb873d1f0535565458aef15a643ac398907695a72a2c5778ad3237635545fe4bc39aa218b47398e1ea1632ec46ea8d2b1a3e341414790b117862f147d191cb185e30747d350d39baa427c3bd8a350cb2481486980cd0dc233da7edcdd51bfe43340668ef897d734ac6ea8fc10ef634145f59063174a47947ed869b178e317a5d7cbaf1ba92ec65d88dd49a5734ac6ea4bb3976637566ea90df170a36e484c4b85970a437c59e8dd517f202cc7c750df9aa2437c6dd90df17ea44326ddcdbb1d76392c6b98f89170a47fc1548c889ae737545c28d73215247626b9d0ab1df542a65c290a918963edc6b98bf11a9a35443168f8d23022cb40a3800d0eda345c6e68de9225142a66a8862d20c62e145f88d4d215235bc7db8e5d1cfa0c9a8ecd0a9170a375405b9136a1532e1485482a919112fd65c28dd521563bec6b18c4b1f6e12e45fa814723b23b346ec8b4d17be3c52886cb851baa437c6b19137016e35443168b851ce637fc85482a92219437e86f8b85167e37546738e4b22323e245778f8f0fb635247b64c4b9d5a1f944668f489cfb39f45969180a26f312c89b4c359a0a30d46188c6d064e3774792901c9b6f172c4db8db71c792e168c18b849b73008c0d18c6a9b2f09a46cb8db91fa636ba73cce791fe9460e6ea8b3719c6460c6ea9155004631ac84c5183962245645a88fb89b2b36547154d9f9b3e41748729183189531ae6358e9aa1f343e482e8d9518953ede8c19098970b35445c28d631f6e35443168e731c1a37fc70f8a8b17022dfc32a8b650ef60eec7ea85fb178235245e68efb0a92447c73a8add1f792e166dd8f071d762e147038c0b1be22fdc6598d791a3e2fac38690810e1a32947318e75034e309421889450ef637747e584a71ca23ad472081631a5d420662591830b9612e48408ddd19360c9c6188c2f18d932ce77d8cb31896460c84c4bf7981637c46a8862d1ce637fc7038bf71a3e2fac6828dd51aee437c7218b551df6367c6258e1b2306172c57e8a6b1ff6326c3bd8e531bba30bc8ad909a970b35446dd8ebb170a30246f88d8d181237c45c28d510c5a39cc6ff8b0520c636ec75d8bf717d634145dc8c091be22e146bc90631aa236ec75d8bf71a3e2fac6828b3b16122e8c73189b71b262c0c3bd80ab06fa0fdc73a8fd71c361e3c59986c51e252c2659d8c09170a35e46a8862d1ce637fc6dd8ebb17ee347c5f58d051baa35dc86f8b090bf629ac5748c0f034e26dc6c9877b0776394c6ee8d7d116e386c3988c8716663c4c5f08e9b21312ee662591831876172c0ad8c9b186a30c463683271bba2ee480e8ffb174640ca6c6cefb1b1a35e47d090df22e20aa46444d8d9896460c84c509b916e321a605cd510c5a39cc6ff8e071a3e2fac6828c0b0ef6426c6828beb1a3e381c605877b1af237546c68b551df62b5c86f509b9b3e426c82e906f15ae3bec77382a9191141be6a8862d1ce637fc703906f21be30f46a48e60987b367c84d905d136a41dc7fa4ad7804e2b5a605cc0b17ee37548ad8d7d187a))) (q (q (ReplayFast.packedGroup 5 0x358c4968b37176e0b9c2e38d79070647e46108c371be14176872905d18d243945b08e530ef21dec6028e212352444a634cc691ce22fe281cca8b1a9240e267ecdd523f62bbc6a8862d1ce637fc70f91f31ca622dc3bc8cfd1ac635443168f571ba635246034cfd9df2433451d8d63166e34944968cfd21ca358c496816f166e354431691c5176e0b9c6e98d7923f21c1c8d64cfd9baa358c0b78cfd1aa218b46eb4db99b7231a27abcdd523e6394c45b8d2502de33f43838f571872313a577d06323f635443168e731bfe387c5778d2b1baa358c8f98ddd064e34145d28be30ef647941dd86551476264489d8dd51ac624b48f98e53116e195451d89911a4a2cdc67e8d510c5a36dc6eb8e2aa27744ec6718c3b18461cdc8028d631af236e47bd8c0518d140166a4919aa27734ac6ea8d63125a2cdc6a8862d21ca38ac8e28bb705ce308c6e98d7923f215cc1be870722764012577d0cd1df234ac6ea8d6323e6394c45b8d0520c62e945f1877b23ca377451d8991166e2a2c6a8862d17ba2bbc7b68d6315162bbc6a8862d1ce637fc8dc90cd094e418c8dd8ea31ace1b944b28f31197632845a88fb89edb35246038f6d1ba626f4383917f23f1363e6c78d6299c7358c6a48d8f2335375e6eb8ce319ae31a45b78dd29baf358c6a4908a9c57358c8728e2b108a2eda6dbcdd517c62e9461d8db70b96056c6eb8c350ef60eec6ee8fa7064e3f0c7a99010a3f72a2c6a8862d23f639cc6ff51fb9ac635443168bdd23f63f8487591b91df147ee6b1920b23f5358e6ea8d6319ea00349188bc31a9a2cb47db8d77236535365e18d4d1aa218b48c04d639ac62a2c5e191591a463bec6ea916b1992431c87f8f31199a2bcc6a8862d21563de48a68fb71ba630645998b5721322cb469c8d890eda023471351599baa2ebc5e1906322b23aca691cd231f6e2a2c6228d231aa218b46a6911323022cb4006876d157e376489b8c4b1d5a0c547c990369d5b312c7568f491bd234fc8794fb79f6e44da691d1b31aee31145458d230cce398c3a38df09a47348c6a8862d1a9a47d488991811a7238cc5964c45988a34046ea8baf062a2a4c5d28a8b21fe3cc450282d7226e312c61d815b1c7a12a42fc895b045a403c6b090311e32369480382871eee0c446764d019a0246ce8d98c189a0335dc6ea8c450cce348c54590ff1a023cc26bbcd7722d134065028d0105ae181469c8d9a988b2a2c6228b4b22be37547318a051a0237c46258ff6a2bf43fc7984ff7a2be3fda622cc451cc63ab461f4c45a366311261fcdf10d3630fc6918b871a6e1d1c3b68e7720e6385432190109d6703343708eb29787) (ReplayFast.packedGroup 4 0x3a761948dd49c8339046ea8d2b1ac63a745458d510c5a39cc6ff82690caa21445f38ba1166e33846ea8d63166e2d846a8862d125a334c6d8877b1a922f1c24c91f9180e424c6028dd31af2363c5f48e531bd133868758ce11fe23dfc6e48d49226612e46c7909499a7358c6698d271b722c4274ece411baa34ac6b18a8b1aa218b47398dff04d219544288be717423a746b18dd5166e35443168e73125a471c24c8dd4a38f439471591c505ce471c5db85c71ba647e48e18d79070636040fd8bc71ca62eec5f44e9da1d63fc47bf8dc9226612e458090e49ca7394c3bc83bb1d3a07ec6428d1d20212bbe5778f071766358c6a8862d1762325c72c91d11ce6362c6ff8ce11cf12ec65d88bb31baa2f8c84f85f90ef63e5464b8d2516c2474477d8ffb034e009c60a4efb9df633f45d98d63192e47445788c71161d33f68318cfd237e358c5a18be309b624b48cd91f91af2363c0fd8c3b179134965d98bb11ac637546a8862d1a4a2f8c84f877b192e39647398f8b1bfe31947fa8b4317063bcc6e9828f1e1e3bec8c788bd147643928dfcd51237e3fd2638cd51237d47465d891d118e218b45ee8f8a99fb28ec6ea4aef9baa358c5778cfd1df62cdc72091fb1aa218b47398dff1c3e47cc81c8ef9219a28ec6b1892d1bba2a2c59b8ce320ba)) (q (ReplayFast.packedGroup 2 0x2bbe5778e9d15de35443168e1f1baa0ca45774e1f9c3e37546b18d510c5a21447398dff1c82418c24c8d2b16c2365c6c78d49230a466c8754d2b9baa34ac6b18e4120c612646a8862d1ce637fc682885117ce2e8487291c51ba642dc3bd91e51b2e38ac58090ea9c3f39cc70f4e9d9ac63a746448e4f237d) (q (ReplayFast.packedGroup 1 0x2bbe5778c031ac52cf659e8cdf175e37546b18aef151635443168e731bfe35248ed8c03211638c40598e6716312cf65778b3d1ac5337e5778cdf1ac5) (ReplayFast.packedGroup 0 0x11bf1a922bba8dfcb3d237d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000040080060000000000000450000000040400800410000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000040080060000000000000450000000040400800410000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,28,34,47,58,66,100,102,106,161,162,175,186,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b50,b51,b53,b80,b81,b87,b93,b121]) rfl
