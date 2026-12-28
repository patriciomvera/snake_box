import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 69827243663455)) (leaf 68725718556749)) (.fork (leaf 876496006111077417330701516834) (leaf 58384695))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 836910939368709853920291733522)) (leaf 96218475782191)) (.fork (leaf 95117218521101) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4563499)) (leaf 46843117578)) (.fork (leaf 1049843277800734667185862017064) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 43756789853) (leaf 85221614641283)) (.fork (leaf 35738356211759) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 469148033815)) (leaf 66526426865737)) (.fork (leaf 42686259806) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4489723) (leaf 48933166964745)) (leaf 792339655980340863884071403552)) (.fork (leaf 4227429) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 69823216607263)) (leaf 85214231765019)) (.fork (leaf 4489725) (leaf 54628696190))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 62129722466349)) (.fork (leaf 4522421) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4211019)) (leaf 58384717)) (.fork (leaf 42334217707533) (leaf 4571545))) (.fork (.fork (.fork (leaf 4506097) (leaf 99517815234611)) (leaf 455590388467)) (.fork (leaf 53332287348809) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 117110136348821)) (leaf 67627683438675)) (.fork (leaf 911196409186092210184164016208) (leaf 41743278143))) (.fork (.fork (leaf 4571561) (leaf 1247920940039705221737177612408)) (.fork (leaf 1129071441495703231432567619656) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 58219437)) (leaf 43432789811215)) (.fork (leaf 136905641205941) (leaf 4424081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 841863304062557166928214392852)) (leaf 851768033450220264447797690392)) (.fork (leaf 57729259741193) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 57629541)) (leaf 64328209031237)) (.fork (leaf 136904298930329) (leaf 4243755))) (.fork (.fork (leaf 17043571204103) (leaf 66524279119913)) (.fork (leaf 58186665) (leaf 131403384938543))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 438945358537)) (leaf 4391267)) (.fork (leaf 58384665) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 135805726941411)) (leaf 871577492225609516479488393296)) (.fork (leaf 123709622509721) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 137996964618331)) (leaf 4358525)) (.fork (leaf 134706081079523) (leaf 4505999))) (.fork (.fork (leaf 17044108140551) (leaf 99513654550581)) (.fork (leaf 635) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 673482905652448238364382052364)) (leaf 136905775440087)) (.fork (leaf 4391295) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 585)) (leaf 1119161876109595754168954421316)) (.fork (leaf 130) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 119311441272983)) (leaf 653673446877058986333161201670)) (.fork (leaf 641) (leaf 4440499))) (.fork (.fork (leaf 96210421899303) (leaf 96217938927759)) (.fork (leaf 35737416605737) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4440571)) (leaf 55253571)) (.fork (leaf 141304224751841) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4243787) (leaf 4407695)) (leaf 67626341195803)) (.fork (leaf 4211023) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 53332287234073)) (leaf 1188499817268446144018875940960)) (.fork (leaf 57729796874249) (leaf 56335047))) (.fork (.fork (leaf 55531042021381) (leaf 5021748)) (.fork (leaf 54532587) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4571575)) (leaf 53332555767885)) (.fork (leaf 464852542219) (leaf 70925010083873))) (.fork (.fork (leaf 476933612333) (leaf 96218744414255)) (.fork (leaf 70926889525345) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 120406926254107)) (leaf 95115071070253)) (.fork (leaf 4325697) (leaf 50467438656))) (.fork (.fork (leaf 132503030849709) (leaf 18144022454295)) (.fork (leaf 645) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55630449)) (leaf 4587977)) (.fork (leaf 732911281978543932467369525284) (leaf 4440517))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 34637770743847)) (leaf 85218258313243)) (.fork (leaf 437334549187) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 64328745918563)) (leaf 58384685)) (.fork (leaf 95115071037453) (leaf 463107498759))) (.fork (.fork (leaf 25841275035655) (leaf 472369652513)) (.fork (leaf 4424149) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 53332287299657)) (leaf 45501833335)) (.fork (leaf 44535388905489) (leaf 57826173))) (.fork (.fork (.fork (leaf 4588005) (leaf 657)) (leaf 4301323)) (.fork (leaf 935920755438411884356153589818) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4268551)) (leaf 53332287299617)) (.fork (leaf 66527500738601) (leaf 29140078338053))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 460288582399)) (.fork (leaf 4309361) (leaf 802244385921482852506127581188))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 4227369)) (leaf 4440531)) (.fork (leaf 53205321) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 132507057823917)) (leaf 4260129)) (.fork (leaf 458543538941) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 5021876)) (leaf 123709622509769)) (.fork (leaf 66526426865689) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 117110136316053)) (.fork (leaf 4309265) (leaf 47830836387863))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1124114240803434059977488121926)) (leaf 114912455172233)) (.fork (leaf 4530727) (leaf 4522489))) (.fork (.fork (leaf 56367819) (leaf 56351433)) (.fork (leaf 138003407855771) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 4465183)) (leaf 4456953)) (.fork (leaf 120406926319643) (leaf 226))) (.fork (.fork (leaf 53565813) (leaf 40133315338245)) (.fork (leaf 54494462076) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 67626072694811)) (leaf 137997233119347)) (.fork (leaf 4243837) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 437468783299)) (leaf 473980461859)) (.fork (leaf 62127843385361) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 72018481422339)) (leaf 629)) (.fork (leaf 53332689936415) (leaf 4243757))) (.fork (.fork (leaf 4424185) (leaf 132507191861423)) (.fork (leaf 68727329169461) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 445120127705)) (leaf 4587989)) (.fork (leaf 647) (leaf 466194883345))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 55531042086981)) (leaf 4391281)) (.fork (leaf 4243835) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 53762445)) (leaf 52231030431771)) (.fork (leaf 88521223381137) (leaf 140203907735759))) (.fork (.fork (leaf 4587973) (leaf 57731139051561)) (.fork (leaf 5014110) (leaf 35736342749209))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 767577834835439091427274276902)) (leaf 911196408632676376074215096368)) (.fork (leaf 4473321) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 54696447) (leaf 7129)) (leaf 463241732871)) (.fork (leaf 4522457) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1208304440598833875863278780520)) (leaf 62128917192777)) (.fork (leaf 1143928535577249675705230868558) (leaf 125906229502117))) (.fork (.fork (leaf 40132468775) (leaf 66526963769417)) (.fork (leaf 940910596906454227163330347068) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 30239724216359)) (leaf 4440557)) (.fork (leaf 990414902064898750246514917392) (leaf 13745036271623))) (.fork (.fork (leaf 70927023808577) (leaf 136904835915977)) (.fork (leaf 458812007165) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 125909316690019)) (leaf 599)) (.fork (leaf 130303739076653) (leaf 69825498701903))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 47245819920)) (.fork (leaf 138005018599603) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(limitC h true)⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66528037642341)) (leaf 99509627953173)) (.fork (leaf 792339658304644129070137147440) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 130304812884013)) (leaf 4210991)) (.fork (leaf 631) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70926084202601)) (leaf 4588001)) (.fork (leaf 44) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 94018647187587) (leaf 136905641074869)) (.fork (leaf 1059748007188411278803332268172) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 62126769446957)) (leaf 70926620958785)) (.fork (leaf 444985893593) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4325757) (leaf 458677773053)) (leaf 54680061)) (.fork (leaf 46734143692805) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123710025113807)) (leaf 55958169)) (.fork (leaf 4211071) (leaf 55810695))) (.fork (.fork (leaf 136905372803241) (leaf 1208304440598833875863278518376)) (.fork (leaf 767577834835439090877182820374) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 87421577420827)) (leaf 140204578857083)) (.fork (leaf 623) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 51129505521691)) (leaf 123710025162911)) (.fork (leaf 16079734143533146123) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4440501)) (leaf 141303419347153)) (.fork (leaf 57105189) (leaf 53188935))) (.fork (.fork (leaf 139105067229307) (leaf 172)) (.fork (leaf 86322065793051) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 96211495673871)) (leaf 639)) (.fork (leaf 40133852274697) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4473257)) (leaf 4243739)) (.fork (leaf 4325725) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332555702301)) (leaf 55056939)) (.fork (leaf 4456905) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 31339772813353) (leaf 69827109511255)) (.fork (leaf 141304358985975) (leaf 4522495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 22541666164743)) (leaf 4210987)) (.fork (leaf 1252872095844639916863203786938) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 633)) (leaf 53331750412365)) (.fork (leaf 4538777) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1049843277800703140339202981928)) (leaf 454248047345)) (.fork (leaf 14844279480323) (leaf 58384657))) (.fork (.fork (leaf 55530505183301) (leaf 52228882915351)) (.fork (leaf 123710025162959) (leaf 1030033819615609698665949691936))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4260159)) (leaf 58006419)) (.fork (leaf 132506789404841) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 56924943)) (leaf 767577834835439091427274276886)) (.fork (leaf 841863304062539150880236142612) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 643)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 99513654517813))) (.fork (.fork (leaf 69827243728991) (leaf 4522493)) (.fork (leaf 1010224360840251973481320841240) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 454113813233)) (leaf 52822711)) (.fork (leaf 4227457) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4227393) (leaf 123709085573321)) (leaf 1129071441495734758279361364040)) (.fork (leaf 583) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 62125695688749)) (leaf 445254361817)) (.fork (leaf 45636067449) (leaf 54319569))) (.fork (.fork (leaf 4538769) (leaf 467805692693)) (.fork (leaf 72019286728707) (leaf 51133264076869))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 649)) (leaf 955748349207967563039883952259)) (.fork (leaf 64328477483107) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 140204578889951) (leaf 70927023808625)) (.fork (leaf 48933703852101) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 47380054034)) (leaf 4555235)) (.fork (leaf 136905641238745) (leaf 452637237995))) (.fork (.fork (leaf 123709622493337) (leaf 56711925)) (.fork (leaf 29140078370853) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 5218508)) (leaf 464718308107)) (.fork (leaf 4276601) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4538837) (leaf 70927023824991)) (leaf 56138415)) (.fork (leaf 1228113899115946189564484649072) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 990414902064898750246649167888)) (leaf 4522491)) (.fork (leaf 70926889607261) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4571523) (leaf 68725718491165)) (.fork (leaf 52883652708) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4424089)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 42145980485) (leaf 473711993635)) (leaf 4407803)) (.fork (leaf 4424105) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 61027123585063)) (leaf 111610833232003)) (.fork (leaf 1005271995260933923337441165334) (leaf 139104933028021))) (.fork (.fork (leaf 35738356211743) (leaf 681)) (.fork (leaf 132507192074449) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 58384671)) (leaf 124808194449539)) (.fork (leaf 822053845287203943693542834188) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 56515293)) (leaf 470758843163)) (.fork (leaf 655) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4260209)) (leaf 4473241)) (.fork (leaf 35737416622125) (leaf 141304224751857))) (.fork (.fork (leaf 4391269) (leaf 14844413698051)) (.fork (leaf 792339658304644129070137081888) (leaf 55531042054213))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 136904835915945)) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 58384765))) (.fork (.fork (leaf 4587983) (leaf 62128917192781)) (.fork (leaf 121506572230797) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506057)) (leaf 250)) (.fork (leaf 29138736029701) (leaf 70926889607277))) (.fork (.fork (leaf 4424177) (leaf 136903761928345)) (.fork (leaf 4407703) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 107212249784323)) (leaf 1247920940039705215139034103928)) (.fork (leaf 51407077454) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1228113899115955198962762645616)) (leaf 139105067180253)) (.fork (leaf 11545476112387) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 97318389293101)) (leaf 436126442177)) (.fork (leaf 53008689) (leaf 55417431))) (.fork (.fork (leaf 58384741) (leaf 48185458718)) (.fork (leaf 123709622493385) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53331750395921)) (leaf 62129454227497)) (.fork (leaf 53795217) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 57285435) (leaf 4456849)) (leaf 57269049)) (.fork (leaf 55530505150469) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 138005287166179)) (leaf 56892171)) (.fork (leaf 132503030833297) (leaf 133606166782051))) (.fork (.fork (leaf 135805190037703) (leaf 55777923)) (.fork (leaf 53331750395977) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 67627817787491)) (leaf 57088803)) (.fork (leaf 461496689413) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 58384681) (leaf 70926889590881)) (leaf 125909315919971)) (.fork (leaf 88521223397517) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4366867)) (leaf 96214716899343)) (.fork (leaf 4235779) (leaf 96210421866511))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 950815326183454877938036244544)) (.fork (leaf 4309317) (leaf 26))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 577)) (leaf 45631544647683)) (.fork (leaf 4243795) (leaf 136904298930389))) (.fork (.fork (leaf 4571543) (leaf 55827081)) (.fork (leaf 871577492225609516479488393248) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 132506252353737)) (leaf 911196409186092209084383756336)) (.fork (leaf 1158785629363652716749034520660) (leaf 432904823479))) (.fork (.fork (leaf 56548065) (leaf 133606032564323)) (.fork (leaf 57645927) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 127007486189767)) (leaf 569)) (.fork (leaf 7194383321030331514884) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 58384705)) (leaf 53332287332425)) (.fork (leaf 135801968418967) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 34636696870927)) (leaf 4260161)) (.fork (leaf 58384725) (leaf 62129856700463))) (.fork (.fork (leaf 4407775) (leaf 827006209390692394298373619726)) (.fork (leaf 473846227747) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 141304224686305)) (leaf 123710025179351)) (.fork (leaf 70927023349823) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4374829) (leaf 136904835899561)) (leaf 4522465)) (.fork (leaf 48856629288) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 443777786579)) (leaf 136905372803301)) (.fork (leaf 96214716899371) (leaf 132506789404873))) (.fork (.fork (leaf 70926889525313) (leaf 57730333745161)) (.fork (leaf 615) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1218209169838954549289179250796)) (leaf 98)) (.fork (leaf 4571573) (leaf 56498907))) (.fork (.fork (.fork (leaf 470893077275) (leaf 119311441666201)) (leaf 5218380)) (.fork (leaf 70927023611969) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 23641312026627)) (leaf 822024830477183337389646970892)) (.fork (leaf 4571549) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58384727)) (.fork (leaf 69826572574767) (leaf 140203773255855))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 140204578889967)) (leaf 1084509830362490931464203714614)) (.fork (leaf 57662313) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4325659) (leaf 4555257)) (leaf 35737416605713)) (.fork (leaf 101716973494325) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 22541666164741)) (leaf 42336097181701)) (.fork (leaf 4432411) (leaf 132506252353681))) (.fork (.fork (leaf 53332690051161) (leaf 53746059)) (.fork (leaf 4301323) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4489713)) (leaf 54876693)) (.fork (leaf 130303739125805) (leaf 53401953))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4292877)) (leaf 671)) (.fork (leaf 18143888236565) (leaf 48933703852041)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1247920940039705221737177874552)) (leaf 51944013910)) (.fork (leaf 99516339658901) (leaf 132506252353743))) (.fork (.fork (leaf 48453926946) (leaf 1168690358751333830316596461656)) (.fork (leaf 35737953558581) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4538785)) (.fork (leaf 4276505) (leaf 4587979))) (.fork (.fork (.fork (leaf 435992208065) (leaf 138003542139035)) (leaf 55433817)) (.fork (leaf 4555177) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 43433863536647)) (leaf 861672762837928402911926845468)) (.fork (leaf 31339638497305) (leaf 38521659407))) (.fork (.fork (leaf 4440533) (leaf 475322802985)) (.fork (leaf 68726792233005) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 43435608825863)) (leaf 53332690001951)) (.fork (leaf 62125695672361) (leaf 478410187567))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 54499815)) (leaf 136903762026697)) (.fork (leaf 99517816021045) (leaf 70925010329689)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 141304358904033)) (leaf 985462536780692576485103419406)) (.fork (leaf 56187573) (leaf 5014111))) (.fork (.fork (leaf 4506083) (leaf 4227441)) (.fork (leaf 114912858284177) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 70925010313249)) (leaf 136904298930377)) (.fork (leaf 99515801968661) (leaf 64328208916533))) (.fork (.fork (leaf 48934106603593) (leaf 61027123585039)) (.fork (leaf 85214231748619) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 464584073995)) (leaf 4596271)) (.fork (leaf 137997098901619) (leaf 116008879808643))) (.fork (.fork (leaf 67626206978075) (leaf 4473289)) (.fork (leaf 53778831) (leaf 62127843434573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 1084509830141125496230477217846)) (leaf 132507192058031)) (.fork (leaf 123709085573265) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 1158785629363652716749034913876)) (leaf 132506789159081)) (.fork (leaf 68727597867061) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 46734412161093)) (leaf 130304007577645)) (.fork (leaf 4522451) (leaf 4342033))) (.fork (.fork (leaf 139104664330421) (leaf 40134926016521)) (.fork (leaf 31338296188937) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4555241)) (leaf 69823350956063)) (.fork (leaf 100617059377319) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 55450203) (leaf 53975463)) (leaf 72018749874179)) (.fork (leaf 4497955) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4555261)) (leaf 653)) (.fork (leaf 53823291506) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 44964896879) (leaf 4342113)) (.fork (leaf 822053845287203943693542785036) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 70926084087889)) (leaf 70926889607285)) (.fork (leaf 53330676293661) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 87421711769627)) (leaf 4456945)) (.fork (leaf 136901614297269) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53025075)) (leaf 66527500640329)) (.fork (leaf 141304358969569) (leaf 57252663))) (.fork (.fork (leaf 47832447049751) (leaf 452771472107)) (.fork (leaf 80814775779332) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 15971647750865510403)) (leaf 439079592649)) (.fork (leaf 34636696870935) (leaf 4456873))) (.fork (.fork (leaf 54352341) (leaf 54335955)) (.fork (leaf 51132727140365) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 18144022454287)) (leaf 1049843277800734667185996464168)) (.fork (leaf 464449839883) (leaf 4243797))) (.fork (.fork (leaf 4227361) (leaf 68725987057741)) (.fork (leaf 136905372803303) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 119311307448473)) (leaf 48934106603603)) (.fork (leaf 1119166711812874212685653246020) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 42817151055) (leaf 66528305913909)) (leaf 4440493)) (.fork (leaf 58399683) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 138005018534011)) (leaf 4210999)) (.fork (leaf 139103322218653) (leaf 51272843340))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 57731139264581)) (.fork (leaf 1228113899115955198964373258352) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4538831)) (leaf 69827243532351)) (.fork (leaf 1183538385630951721292142985310) (leaf 4243813))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4407779)) (leaf 822053845287149898848545570828)) (.fork (leaf 47830836371463) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 69827109511223)) (leaf 131407143362735)) (.fork (leaf 22541129293829) (leaf 47782756376))) (.fork (.fork (leaf 53017886822) (leaf 4506087)) (.fork (leaf 4407759) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 53221707)) (leaf 4522397)) (.fork (leaf 1010214688548219814063071363096) (leaf 4407751))) (.fork (.fork (.fork (leaf 4260137) (leaf 1262776220732490710621275799678)) (leaf 14844816416771)) (.fork (leaf 4210975) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 1010224360840251973481320742936)) (leaf 58383297)) (.fork (leaf 58022805) (leaf 476665144109))) (.fork (.fork (leaf 138003407790235) (leaf 26941189365777)) (.fork (leaf 1119166712108040132263515553860) (leaf 58384753))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4571571)) (leaf 120407194820635)) (.fork (leaf 137997233119323) (leaf 97318524526737))) (.fork (.fork (leaf 128108608430249) (leaf 4522391)) (.fork (leaf 101716973658265) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 737863646672391243276268879882)) (leaf 18144022437905)) (.fork (leaf 4588027) (leaf 4972590))) (.fork (.fork (leaf 120407060602907) (leaf 4358465)) (.fork (leaf 123705863938193) (leaf 846815668756377456688769843222))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 53286355050)) (leaf 52229017165851)) (.fork (leaf 4489697) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304224768237)) (leaf 70926889394241)) (.fork (leaf 110511187435657) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 56875785)) (leaf 4276521)) (.fork (leaf 140204578660475) (leaf 139104127590573))) (.fork (.fork (leaf 53926305) (leaf 123705863905425)) (.fork (leaf 139105067245805) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 16084304263614980227)) (leaf 56171187)) (.fork (leaf 70926621024345) (leaf 442032743119))) (.fork (.fork (.fork (leaf 51809779796) (leaf 871577492225609516479219892256)) (leaf 132505178595473)) (.fork (leaf 55073325) (leaf 4489709)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 58039191)) (leaf 101717107974313)) (.fork (leaf 693292364427837485998026178580) (leaf 43354087511))) (.fork (.fork (leaf 136901614280873) (leaf 1010224360840251973481186525208)) (.fork (leaf 434515632827) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 46574649350)) (leaf 95111849811981)) (.fork (leaf 767577834835412069279418597398) (leaf 133))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 1129071441495734758279226654792)) (leaf 53582199)) (.fork (leaf 132506789388457) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 69825364418639)) (leaf 469282267927)) (.fork (leaf 131403384741935) (leaf 4334095))) (.fork (.fork (leaf 95111044505613) (leaf 742796666782183246296282071052)) (.fork (leaf 56531679) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70927023808609)) (leaf 35737953542169)) (.fork (leaf 575) (leaf 139105066262651))) (.fork (.fork (leaf 4456857) (leaf 812149115899509319876720771140)) (.fork (leaf 593) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 99509896421429)) (leaf 4391251)) (.fork (leaf 4506093) (leaf 58384719))) (.fork (.fork (leaf 140202833862871) (leaf 138005152948451)) (.fork (leaf 62129453998121) (leaf 70926621089889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 97318390276241)) (leaf 132505178546321)) (.fork (leaf 4292909) (leaf 4243789))) (.fork (.fork (.fork (leaf 455724622579) (leaf 110512261243017)) (leaf 140204444672231)) (.fork (leaf 1188499817268455153417153937504) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 58384737)) (leaf 663578176264681548157429039108)) (.fork (leaf 1079557465668652625655670014100) (leaf 95119232573485))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 51132458688525)) (.fork (leaf 437603017411) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622460577)) (leaf 4440573)) (.fork (leaf 457201197817) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4276581)) (leaf 435857973953)) (.fork (leaf 140204713140347) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 66524279119897)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 4505987))) (.fork (.fork (leaf 48930482233353) (leaf 4235779)) (.fork (leaf 139100905971885) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 42334217674757)) (leaf 35736342749201)) (.fork (leaf 4210971) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 4563499) (leaf 931005867666333557036501762104)) (leaf 87421577486363)) (.fork (leaf 101716972740661) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 86322064891931)) (leaf 931005867666333555936184696888)) (.fork (leaf 443643552467) (leaf 62127843418185))) (.fork (.fork (leaf 134702591025205) (leaf 8246941245443)) (.fork (leaf 134705007239381) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 85221748859011)) (leaf 136904835801289)) (.fork (leaf 127008828317795) (leaf 470624609051))) (.fork (.fork (leaf 96214717030447) (leaf 15976151900248694787)) (.fork (leaf 136905372803273) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4374849)) (leaf 4571537)) (.fork (leaf 58384693) (leaf 134702322327605))) (.fork (.fork (leaf 107211712913411) (leaf 46732801155093)) (.fork (leaf 827006209981051255601953816590) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 140202833862863)) (leaf 46732801122309)) (.fork (leaf 136905775554777) (leaf 4522461))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 18143619751945)) (leaf 136901614280857)) (.fork (leaf 4506031) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 55040553)) (leaf 1158785629363639204299945443412)) (.fork (leaf 50601672770) (leaf 4456929))) (.fork (.fork (leaf 140203773452463) (leaf 38655893521)) (.fork (leaf 135801968320663) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 461630923525)) (leaf 1143928535060736335292688089166)) (.fork (leaf 96214716899367) (leaf 39192829977))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4243805)) (leaf 4268551)) (.fork (leaf 58384761) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 66528037642313)) (leaf 53942691)) (.fork (leaf 25840603750407) (leaf 472235418401))) (.fork (.fork (leaf 44535523156041) (leaf 123709890961617)) (.fork (leaf 39033266823171) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 72019286745091)) (leaf 98416693764227)) (.fork (leaf 469013799703) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4260113)) (leaf 40133315338247)) (.fork (leaf 53959077) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 12644987756547)) (leaf 461765157637)) (.fork (leaf 68727060930605) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 49796268086) (leaf 69825498701855)) (.fork (leaf 4424161) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 457335431929)) (leaf 40134925950983)) (.fork (leaf 140203907735727) (leaf 437737251523))) (.fork (.fork (leaf 62127843418129) (leaf 476799378221)) (.fork (leaf 4432411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 140203907735783)) (leaf 841863303177095435342177665044)) (.fork (leaf 4522431) (leaf 124808731320451))) (.fork (.fork (leaf 22541129293831) (leaf 4440451)) (.fork (leaf 457066963705) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 123709622460617)) (leaf 128104447402121)) (.fork (leaf 47834058006599) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 53598585) (leaf 4276569)) (leaf 69827243728959)) (.fork (leaf 96218744217647) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 68727732084829)) (leaf 53330676293649)) (.fork (leaf 53330676293663) (leaf 69825364353055))) (.fork (.fork (leaf 122) (leaf 990414902064898750246649135120)) (.fork (leaf 80823433846787) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 127005338443943)) (leaf 4407783)) (.fork (leaf 55528894341157) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4407727) (leaf 140204577906811)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4506001) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 123705863938201)) (leaf 30238650343447)) (.fork (leaf 99509359501333) (leaf 54893079))) (.fork (.fork (leaf 55614063) (leaf 43085619283)) (.fork (leaf 99517413531813) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 822053844696854088489839919116)) (leaf 105015105675311)) (.fork (leaf 124802288099427) (leaf 55990941))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 85218258296859)) (leaf 46440415236)) (.fork (leaf 56908557) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 46173003905)) (leaf 70927023743073)) (.fork (leaf 53332690018391) (leaf 66527500509225))) (.fork (.fork (leaf 57056031) (leaf 698225385127853240133640929290)) (.fork (leaf 24740152582149) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 141303956119769)) (leaf 133605897429091)) (.fork (leaf 1247920940039705221736103870584) (leaf 51129237069837))) (.fork (.fork (leaf 70925010280529) (leaf 43488321625)) (.fork (leaf 665) (leaf 7147429601283)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 137997098901595)) (leaf 4424093)) (.fork (leaf 52212482138) (leaf 53328528793617))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4374825)) (.fork (leaf 40134925950981) (leaf 4522453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101457f4b4b95fe02f45804b4995fe239c5804b4795fe0b7c5804b4595fe24845804b4395fe097c1424b4195fe1b2414249c993922bfa59fcaff04e62c0259ec40f15fd2cee2fb8afe96730bb457f4b378e5a0a3a59acb010ed20dec3d885c700262cc61a584ac95e32bc45768939006e146415d82cb049a05c43198af49667201c2fa84dd16562abc5568aa90a5a0ff45998aed12722bc45578aad049a05c4593863305fe2bd420682cb067e146421e826302462cc2599c2bb006e0e0c13182cb024627e4585c38d1616076a598c4a703b52cae3ef8aad16552cbe11781da965b1f7c595c84103b52c9e57689391446287c12681710c662bca594c9a71652269452e8a61164e1672594ca5f11e92c9e4b6864704522c9646c852712312c8e57587d71352269c03083ab104e120447a86fd072e20ec1e34b219302082258fc55d0a5a0ff44fc80370706098c16581231556129c0ed496990fa163c13c496d915625b44b38969104e120403f843492db2bac3eb80e90dfa01fc413896d09012c765768939049a05c43198af896372c4c58d84cf11b2149c3c98afb123208a403f8a6109012c6e589879313462c6652e859c9627178c0f48b178ed608a44558b15162e25a44b68b12962f2c5c14e86a50ed60c2411488f500fe29142404b1781d210d43eb8aeb12ce209a58ac96b12de2c4e575882716231bf43eb4b0f939623ea586c2bb07060ff2585c4a70e092c263ef855d10821c145814b07878e1202582c15d087a16d42538b03871a2a940ed4b0191522bf257fc5b115fb1acc1ec4afb95f6268452f88f495f729742ce4af9959e2b4c57bc3e914361b0257aca1d14422bce1f48acd0d812bc64638aef90c22bb649c831a95d7189c29f4ae98c6e13b2573c17509d92b9643184ec95c70f942764ae18a3a13b256fc38709d92b7648384ec95b7180c2764ad9842a13b256bc4ed1136067a56ac4ed050e067a569c4ed084a067a568c4ed0f82067a567c4ed034a067a566c4ed06ae067a565c4ed07f21ba2564c4ed01661ba2563c4ed11ba1ba2562c4ed0bce1ba2561c6870b492b0602d85a4957f24a42d24abd83ba1ba255dc9110dd12ae630586e8956f1d843744ab585221ba2559c0db0dd12ac632f86e8955f1ba43d78422955b1ba413b842295571ba436e842295531ba447c8422954f1ba42fe8422954b1ba43a78422954713b40dd80d2954313b41b480d2953f13b400c80d2953b13b44a980d295371ba4377835095331ba42168350952f1ba406c8350952b1ba43e2835095270b742d24a91824e1692547c8170b492a360f885a4951719ec2d24a8980a61692543c3850b492a162d2803905092a0e2d2890505092a062d282f9050929fe2d2848b050929f62d2813f050929ee2d28213050929e62d28697050929de1b680d294eb006c0694a738cae034a538c33d01a529be3d280d294db034c47887bc94d7034c17487bc94d3034c23d87bc94cf034c41287bc94cb034c29b87bc94c7034c0fd87bc94c3034c1d287bc94bf034c02e87bc94bb034c49587bc94b7034c379835094b3034c217835094af034c06e835094ab034c3e6835094a71e442d24a5186a213340694a4f86a206140694a4d86a221dc0694a4b86a216040694a4986a220740004a4786a207dc0004a4586a20e7c0004a4388b6067a520c10f033d28fe400819e947b147c0cf4a3b83aa067a51cc90d033d28de303819e946b01c40cf4a33913e067a518c28d033d28be376819e945b10ac0cf4a2b833e257c2764a29833e199c2764a278692067a512c19f112213b2511c19f04f613b2510c19f083213b250fc19f11fe13b250ec19f05e613b250dc19f0eaa13b250cc19f0eda108a50bc19f0942108a50ac19f02ae108a509c19f107a108a508c3d30509283e0448284941b17041424a0b855e0a12504c7110509281e2708422940b22242114a038b36108a500c275084527fe211847f0dd127f6211853d0dd127ee100842293f3108c11f86e893ef067c09487bc93eb067c40c87bc93e7067c29887bc93e3067c0f987bc93df058414249ed908a0a124f5c563050927a6119828493cf0f4414249e5916a0a124f1c5bb05092786156828493bf1c2c14249dd850a01bc2d249db850a22742d249d98b4e0a124ebc285051216924eac285084e16924e9c28501aa16924e8c28509e216924e7c285034e16924e6c2850cca16924e5c285019616924e4c3f50509271e26c87bc938b220c3de49c38b2a1ef24e0c26b0f7926fe20387bc937b02fc3de49bb91d61ef24dcc5f10f7926de33f87bc936b24943de49b38c3e1ef24d8c3130f7926be3de808701a526b63de88b701a526ae2df87bc93531ef438780d2934f1ef407b80d2934b1ef428480d293471ef41b980d293431ef401380d2933f1ef449f80d2933b1ef43c280d293371ef426080d293331ef423e8000932f1ef40998000932b1ef429d800093270a1418085a4932320dc142498f84420a124c6c3bf0509262e00080790f79262600088a30f79261e00085ad0f79261600082950f79260e1e780009303020c000497f915e00024bec5b7000125ee00f800092f318d40004977863a00024bac77f000125ce00087f906a125c6000875906a125be000882f06a125b6000854b06a125ae00083b506a125a6000806d06a1259e000889906a1) (q (ReplayFast.packedGroup 6 0x2f544b04c998fbe32643554cc1892a1bc2658ca89170616642858cb100a132fe59584dc98db31b41474cbd8ad21c5c10e4c7998f2201a65dc7c70dea139265cc0a307d22bb42e94cb78ad2111c05389450d35312622a86c10efa0f8257cc4bb049a0aec324838308aa0b2c1f0856f0efa2be2650c43d163a15741c68aa7194132765fb855d087a0cfc2fa840d09ba0bfc3ef8c9d0d5531be637801c95e32bc42c44b13848a2c4a582cc49160931c66388270963b2c742da4cb59892129a659c2cb0e560e0c3674cb198420a02579c4bb15e5325664a87f697ff27e45ff4b0b989227e45854c5791c225341654c2583be154c21883470dbe1d441d884b5184a315c15b869d0a4e14841478c1918022c92657c00308da19a2656c28f1957148434e4ca98eee329e2368002994b2f7c3208a390391328e401805899430b2c4038c9f870631e264ecad115ae0fa416588070ade19dc22a8c9b929a2382636c3a718d9326633b8806992f1e241f74c958d821df435d4c938182324609b835294b72f4c52d4c25984a2c4a647c34b0be531fe5108ad115aa0fa43608c7f100d32363a4888713f22c0c5108c8d09ba23cc17f8ad115aa0fa436088070efa19dc35d88e10fee1e5a581c1bf0d5608bc0788b02991b2bd422a864907fa27e4584852d100d2bd625d83e10ade1df457a4c8b88aa2bce1f0856f0efa2bca63ecbcd0d092fde5fb82cb159e201c2968c7d07d13226367872a990f0adc3234c85828e01cc2578257088e18fa550cad715420b2a641c4af088d318631f8c60990309a44764c7f97e214b463ec56f07fa11543244c7b8cee1aaa63cc3fd0a59308e611888e98ef2e8c3fe4b1597062c5263ac13900ce216257fcbc315fd31ce5eb8108960323cc4964aff878a1a8c57f812b160131c64aa8c6f854a2c760ae8c499892098c578c03715e22c7415d4c6d8ad2045c2238c6b8c7e1b12634c3f3065e0adc62acc550ad5319e31f83a718cb15a42234c63987617ca596cb2d0f4e00fa630c25700e52bbe1c18aef0145317e440873a98bb135c3104c5b92162e443024c598dbe1d4262bc8d9099e113442c8c5580ce1f1c09c86f509ca104a629c4130272019a628c36f02bd2a8656883e9161b201c5768b0d0a593096612824494b7296c54d8aa1159206a2627c0f1110d313635a80c90a8a24ca625c70509b931260918806988f03c41c64c4597ca10e2621cbef089a1ad449985450192223c06f869d03be14842a984310dea0d1c27286df08261d4409c83b100ce05ac2b588c3056e00d432383f311b2047c2938afb10762c1c47a8919045230641474c418fd61e2261fca0d0a4530f626b81a098770d2c4094c3988da048261bcb83033530d63e381af0dea1eca617cc2f12ce209c21a8b1b089a1ad449985450192223c06f87c6986728a41dc4c318fb627441504c2f95d61f5c0748b1b089a1ad449985450192223c06f87c6985b300447a4c2b970206f2614c6b50f8e24cc06f8545111e0322613cb6b177a0b642a08b610db5309649985450192223c611c0df0f8d301660289649843305c4094c1f97ca210c2cc891c962b2e6c3dc4b0792e22c1c58a4c1d96d60a7c38683ac95f7184c1cb852711b2191c57d4c1b901a2bf260cca4712d9305e1a58964982b06f43ee88e90d1e12c2609c66118230dbc1ed4c0f8a462bf2606c4d709ed302e37d8afc98131c8c0e94c078be630161a58012964b292452388f512e22c5424083c715f620ec3238c030c25267648c88f49337266c4ce859d11ea191c5924c0391b2149a600c91904512c4e0c987f1030e2c4a5ffcaa9155a0e340ed884101e12ff61f482cb15da2fee15d838297f32fc43604b0b95522ab45854bf7849a0aec1c183fd0a5a201a5fac4550ade0fa25f9c1df014e1e243f586b1125a23cc26e855d165610f419f840d074e15a4223863f0d8a045c1474bf1927218ca576caed02e12bbe577809a97df1e4c5894b1790222c5a5f6c62710a52bf61208afc97d7025445f4be98b9a0ad25f3c71b08912f9607e87ec97c7144c0e54be186fe00c25efc9490c852f76196878e97b7132c0c04bd990ea15fa5ebc2590d8d2f561f880ae97a723542ef4bd185a21cd25e7c46502352f361c88046979724543064bc9860a1d925e3c49902992f1611286a097870f0c03d4bc181ca1f4a5dfc4f903712ef61b38014977725443274bb9866a1e6a5dbc87d0b1d2ed613386d29767100c05d4bb183162c025d7c58516012eb61308b0097571b345804ba98c4e15425d3c62704352e9631383ba97472c041eb85a497432c0404885a4973f143c5804b9d838e2c025cdc37b16012e661958b00972f1e2c5804b95898e2c025c9c29716012e4658086f715fd2e3e58087cf15fd2e3658081b715fd2e2e580836315fd2e26580864d15fd2e1e580833315fd2e1658086b90b492e0e58083df0b492e064508b0096ff16a45804b7d85262c025bdc62708ea0d425bcc67315fd2dde1cc8afe96eb013457f4b7392362bfa5b8c61515fd2dbe1858afe96db2bfc019828496d72bfc322828496d3235c57f4b678bc22bfa5b2c2d315fd2d8e39b8afe96c3119c57f4b5f823a2bfa5aec1e515fd2d6e1c98afe96b32c043288afe96af2c0419b8afe96ab1e7457f4b5395fe13545804b5195fe16445804b4f95fe1b545804b4d9602) (ReplayFast.packedGroup 6 0x1f1c2b786f5097613944818897082604e40c9806718d2310c2b5811f0b3a0adc68d85af164a337448c85f908d6294c4068afd0df6309c0de8d31133630aa698cb7d028e1b6c07580f306f934763608bf119b615bc50883e899672abc5f88cdb0ade0fa450e8a0b1965349654d8a95028e2e045d7848e99b70f8454d8a9517e21df42b7866d07d22db46198b5916ee051c5c0848e99bb1bfc42e802e9613341c34e80430bba1314286808f0c46298c4d982ff05d6201c57682bb16161e9c01f84dd11e624b435887eb0f12029c0ef8553047a221c5ff8455155e2b642a682e3071213fc5d08a5d135a306454d8a951492291c2f5876f08e20fa40a3856f18b62e0425d8bf117b2225c36087c7032631a4621811f0b3a346c2d78947177a1bfc0de8a530bf126ce52e8a1f07d2341c34e80430bba1314286808f0c46288c3e386c113662fc4443856f08aa2ffa4d9ca6314c2297c3a482eb125a0bfc35889a503261fac2ce8789014e310a650cbd515362a540968baf0eb92c1621e8b051942201a680cbc117062edc68087b0961f2a4c5db80131026167c15380509a2f16ac1a34bf7944a288c50f8bf696572f0c41c4afb949a293c2af499d977608ea579cb6b01fe27841024c99874610e25f9c9e116d61e0c1d18701040a31fe63f83c895f3317c0da4d238d5e2e2c45d4c9b941618e440284fc9a3f2ef40254b038d6a24cc2a280c9111e037c2a988350dea1bc42728b5f18e933264fb89f1141a138c2514c8d9232155a668ccd1014e1e243f586b1125a1d244438c8d1992064c5818d1f08aa2ffc64d84dd0bea0e9c2b484470c7e1b146914b0399a2029c3c487eb0d6224b46468b031456332457c87c7151a2b5417f88f317e613742a98c9919361bd4367845509ca1cac57984130272019c0c9856b056e26745f9855318d2047c57d883b16ea2db450488f309ba2cac5a189fd1512276c68a8d1716361bc422681c310b20d0c5af845d161e26cc4b78061160d26ce5af8a8913b626cc590806107562fb2587c97512f21eac1a0865b12ae0af446483e3082a120c10b8b0e9367276c414813b090e26cc15e88c907c6105434c874d161f2764587810b040932365128c8c9607334405387890fd61ac44968ad519922c0c17f88f3161213724cec97112e6268c58c896d0a4e08a452f899c9653232434c89d8936720a424382bd07c608dc3a6820500c626f44d989aa987f15242434b0399a2029c3c487eb0d6224b43a48887100e2b4c1658d1f08aa2534470867716052c3e37d8b0f15fa30fc4ec4cd18f8e077c2a986f509ca104c09c80670ad6064c15b8a89151a2a2c4ed8ad51456334459486f108aa2bd468f8af305fe201c66e8cdb03be154c634811f15f620ec58388f5184a0d0c5af89c916d630bc4b6869d0452346c0218521123217e42ee828f0a4e34942628aad0a1a023c31182eb110e2cbc33b86cf0e56070c50580630906232434c8d1d09020b6c4b68c69023e346c2fc8aeb0fae0f1c37e81ef104d2ca63e381df0aa61bd427284130272019c2b58ad5056e30bc594869d05fe010c29085dd051e1314286808f0c460bac5ff88869a5f2f0c2aa4d2d8e9224b2695c6b10fd534a64e482089a4f2dac5af80631a4b10dc58c4aef95de0b2a620c0a70d623102691cb290f8e0adc2b580670272104c27286f50aa6045c1474d21979e2a5c54c82b89a3f287c5118af299ff2f0467f4d1d930a26244ec4d1b809212740a98b07072e23d268cc55d087a0cfc06281fd02d20acc016857d10121cb4362828f0c7e2cac22384dd0ad217d41d34d1797e620d461781929a2b03a421a87d7104e259c5754d1397d21dc42288cfc9a2327e45fbcbf71a1f2c345fc4af595ea2be2686c6a707512c9e22a89f113ea287c5118b2715e6174c14180a316e6068a629cc530ad5327e3f78cf4963323643238b1896172c2c64f8b2a9a17282c1b880ec97f728945938bfb059534260ef85529a0f30bc0c94d0580d62d3c3bd4af795aa2b44576c24d15da2fc457b4d0388da0d7a680cc050f7133fe3b48b1499fb10745c6889299f72dac4df89c70a8133e65e0876905b233ca67acb6b19e933de59088e30405309e37889e10fde309a67ac7d916c21502679cb830f7230144b44cf199d6301c4b44c1b8df6306a677c8350de133b612685d299d72a5454b81f899d30b8c4ad8ab099cf05ac4614c6786961eda59bc2ff18e207f40b482b3005a15f44048b370d8a2ccc6334b0d959a2b4c1f48b0d059533961d48c7f8d4e0bc261dcc3b0f6d2c7e640877696172abc58582ca97df11345f7859c994705ec6514b0593f22c12650cb1f19412b5e4038ad70a5a31fc1fe4c8d943a323263ac41318ea0d0a671c6c5022d33861b780aa98ff2b5463f8a1b143a1b041658bf115430e0c12682ba98ff31fc5504c9b8fbe210435581db1556201c1658c9b0ced337e5bb8960965f2cbc0df4cd78976335a66dca4719b533765248cdb995a30ba66cc45507c2335e2b7877d15ed2ffe4038aaf155a06fc32483fd0a5a2ffa623c841188d2ffe5ff82cb129a076c4708cd58cee08ba669c6b101f133460ef8835185d333e15e8009144d33363ef84dc9817148c6054ccb952a2a5c3404cb180d232c2664caf907fa14b44034cc797aa0d52662c9f9160a0cfc2fa840d09ba0bfc63f8b089987))) (q (ReplayFast.packedGroup 6 0x1da69dcbcb0d0134e65f280509a6f2ecc2684d35976e065a699ca2b12752c0e5b58b02964f2f545934d29978234a2665cbcb199533ae5e58cea962b2f0458a4c5b97aa316a67ecbe919f9348e5dd8d2298672db46194d0597d234124cdcbd50f7e2d4c2774c3197ca30c267fca8f19fd32766628c9c97ff2ffc1d54c2b97ca0c32698cbcf11a620cc0e7858299ef27245b28cf6981f051c42787ea9a4f2f54445844112c12c0e03182430a81311e5f0871499432dfc6504b19960e149c58c82b7032534965e187309a3b2f0c2314c2595262edc1e682a70b3d336e1bc825699eb1fbc4f08cf4996708c41558b08964b124c3f586890d61346e52f8a6112d233c43308c4396f60dbc3a14c69979e040a68ac29d1a29339e36f87510762339a5f8c02d18030acc57bc169160b07f4638cc71018a0cfc58282bb15ee10f4600855c95fb0cfc2064b2f8c462c2e0478aed8a1a25ce2628b378bba32aa68cc14b15d72bac68c8bf7166d30065fb82fe95d72b5c68c4cab80861a746834c2f985e1a742908a49051d2c6e58d8192985f30bc0c94af58c922bd422a4a47948e32ac5754a47948e0a3a58dcd15089a2c6a575cc2f03252c465888aea998b28745128cc499af335c600897312d9335e4b888f517ff2ffc66b80d3108e0d4266bccd70f7a1e1c0694cd7800221ac1a84bff97fe335c000857706a1335e3de832501a52ffe069816506a126ce5f4827e960f30641148a49148e184c48c883b160e23d2584cb091a0e1a7402185dd098a1434047862314c626cc17f82eb110e2ffc22a8cd70cda0d3c48182110d2a201c57682bb16161374479892d0d621fac3c480a703be20d42a983ef065203e411e805f0ba62ab45978677155e2b642a682e303320ebc1c4834d109a297468a8b1b183208a45248a470de22dac57e8d0703be20d4378855317fe11544038aad165e19dc52e8d15163630641148aaf1492291c5f8856f07d2287416587c707061bd41fe84e50a5a104c09c819300ce11346348c430ad6047c2ce82b71a362c9448c846b1966336c5f580251849336e5ff845517e215bc1f48b6b19b63474508869a99b72ffc22a8bf10ade0fa45568aa915362a5434d8a1119b628cc20081471a4a316c0518bd9073a2d8c25b807303b61ca46234cb3955e2fc42b783e9143a0b2c1c186cf16d62a6c54a872b0386282c68e8cb314661a6c20081471a4a316c0518bd9073a2d8c25b88cf00e52bf63608a2105961f1c1c186f50d9e139420981390326019c2268c69188615ac08f859d056e346c2258b25123211ac57e87c71a0e20d43788beb0f0605e4612872a95fb2bf45ab8b0316c22d8c36d80a31a4e2d8c051877116c6303c0514d2796fa237c170872b0b8e27b43b483ad086e17e257ecaf30df6203457e4c279a2a2c6c2268192993f2f8445c4c25814630945398a75101a2bf437d89e1193e1b6c1708b9f1766171a612c69b1a4a303c61288df07f61b6c2fc89eb193e1bec4068afc984b30945ec82e10ee61b6c24987d916761ea41634c2597be18ac25888c517a21b8c10e85f908c210dc4f5898f10a1303e2a986f50d6a24cc2a280c90f662d5c5af8b0316c22d6c5c18a91038a13ac36d81af05c22df446f8cfd071e0f5268ecbdb01ce30cc5bb81469613341c34e80430bba1314286808f0c46298c4d982ff05d6221c5ff845519ae19b4481880715da0aec58584dd11e624b435887eb0f12029c0ef88350f4e2ab45978677155e29745248a47007e2c245ed8d1d181e1bc45b58c251a0e077c41a86f1100e2ab45978677155e29245238a2105961f1c1c186cf0e5627b40c98c430b3a112c60e4c258d822fc42b783e9143a0b2c3e383830d9e1cac50589ed032630cc6218b4f0b3a0a7c0314cd799ae0f82607caaf14c62b642a682e3100e341c34e80430bba1314286808f0c4626cc17f82eb110e2ffc22a8aed05762c2c26e88f3125a1ac43f58789014e077c41a87a7007e2c245398d1d14ee2f6c2a983e1069a297468a8b1b183208a45248a47181e341c05381df106a154c68a8b1b183208a45248a4709762fc448188970d821f1c37a84e5082604e40c98067089a31a46218c250ad6047c2ce82b71a362c9448c85271a4e309a607c56f07d2286c36087c70efa1bd4481889709ca104c09c819300ce11346348c43184a15ac08f859d056e346c59289190a4e11ac69387c716da2f6c378829f181e17e469889e10df6203457e4d318aa61bd435a89330a8a03243d9806316062d845ad86db035e092c67f4c0f853e27ac1d687ef138e1bec66e8c0e9a4f276c5488a93068617e469386f0984f16bc68380a703be20d434e804307de1bc45b5829f08960eb41be802f0d1a27ac5ec884917a22c0c2fc80730c2233c268ecd1d0a0e1bc268ec3e90ade2fc436083230de12c265848d070d3a010c2ee84c50a1a023c3118a6313660bfc175880715da0aec58587a7007e1374479892d0d621fac3c480a703be20d44438d1d1a0e077c41a8bff08aa2fc42b783e90a0e1bc268ec6c106461bc2584cd070d3a010c2ee84c50a1a023c3118a6313660bfc175880715da0aec58587a7007e1374479892d0d621fac3c480a7065208f44438bff08aa2abc56c854d05c60e2427f869b1612347468381df106a154c5ff8455174229744d68c19045229245238a1b07d2) (q (ReplayFast.packedGroup 6 0x12ec6454ea59d4a269452e8c869d4b269c6018cf394c2297c616896c982b26b45d08c149b6f0184240882711ea17e412e87390cde36da5f6c06117d92cd65478bbb16692f065478bc119e536e60308481104e23d41cb8db89d47018424088270bf201246db4cf9951e2e6c67c4ea196d60e042a04c1f95822a3460f4d4796861a9c0068d469d3f261435380451b313a765a1854912ae351a63bca29026e232c63b4d9d88da0b9c6ce4e9b959613cc43d80b69b1f26b427982a31b1d3a665a285d700aa186a74bcb430a9e196c6a349cb9396153c37088fa9d2b28a4391845718ed3a4e39184791b393a4656587230da202da747c9ad0e461f746c74e8d968606b46a34e8b968606746a34e8994520b0463b4e879452027463b4e859452175463b4e838e8e3672740c9ad0e06363a73fc9ad01de363a73ec9ad0876363a689c3eb0ee6344a664c6b71322332273dca5717720b3273cca57177204525e4ca97179221a2590c9c917822c8260ec9ed18392a7e5ee8a9f016139de5e387c898fb27dc63e4e7593e22f6c3cc4e7393e22f6c2694e71978a025a737cb6b0d1939b65b580629cd72dac1d64e6996d60812733cb6b0a8139965e281fe9cc72f7454f825a9cc32ed452684b29cbf2e0c5e087b8986f2f0461b4e5d97062f0444a4e5b97822e0c1404aa397822e0c2754a9d97b62a740a84bcd95322f34551826c97a72f4c4cc89009cb3018424088270c2636e25d4cbc7152a2ea25d2cbc7152a2e925d3cbc7152a2e9a588c82711562c425c2c9fd02922e1268cc7c7035e34642d586629a2f1f1c68c8d1698b30d0c62c83b109692c4e1a18b1301921512643c193190e16725f7cbef0325339e67381929caf064c15b832e9cab064c22684ce95432a841654b1d871a00fc38287a695fb0e3417f8b1d15f9338e1c6803f163a1962625cc4b0719313e627838c96170bfc2498b0b11e6017a637c2ff007e31bc206497385fe10f457e4b0196020bfa597cb2f05d60bfa576caed047a051a641c147160a320a57bcaf70b920872669c21d19a625ca600c28f0d3630041bc8ce297e30a3c0398bf110de045a635c28f18d6045a729c0350b39325664a83e899db33b40514c7198e214e42494e518d12124a66dc69b00e6300466d4cab8d3601cc655894507dd393e34d8945014d2cde59b83290d35325e0398c97195533564038cd503b52bc6403872b15e214b263dcc7b100d393642081da996b32d40ed4e4b807e10f432c4cc1807e1f7c3d34aeb95d63302724c6a70779391e35380e09c8b1a9c1e44e438d4e013a720c6a70ea538fe2a4820c9c7b152448f4e3b8a9201d271cc54904a52b6609b875b15b12ac609b84f5156138de09b89629c6b04dc4254e3388da176c0894e3188da06cc5584b7b88da1b5c5bd4e2f88da00f2716c46d061d38ae23686909c530d2c11c49d9818e050c4ec49ab818e1dd44d54e27818e23da712c0c70bfd289e45e87c3144d30ce45e84911865388e45e85fa972713cc1118b929c4313cc0c68b7a9c3f13cc0be4e1d89e621c2699c36f004634ca70dc36f0a9a2b6270cc36f08be044a70bc36f030538561b7863a9c270dbc1f64e1186de24c26a0c5d7058a35024fdc5d70e9627ea6a1c5d70676350a707c5d7046e26aa706c5d70661382e2eb88209c13175c24d4e078bae1412702c54f06b2289a5aac54f002e2d52701c54f0aca26aa700c54f043230ca6ffc54f129d37f62a786ea9bf7153c13e4df98a9e185a6fbc54f026137d636d825d05a937ce36d83f308d52c5e36d88d9162d323647a85f9072e054a68ac8f50bf2323468a4df18e4620c456c4def8e4600445584ded8e4622945c94a878e46146c5434deb8e4617bc5bd4de98e461d9a6f3c7230851379639186089bc709446a04de18ebe30ca6efc145186537763368c329bb7035c5134dd9882227ea6ebc2f716a9375624489d89ba720b46a14dd182c626aa6e7c7e51a6537360a08ad89b970bec56c4dc9891a2b626e3c0a5022537163e58ab09b870f045c94dc18f2e23826dfc1bf110d36f63c480a69b770fcc08f4b1392662c4a6dbc49d1b6d36e641d8db7878e2c42587cbe5161d33c65e58cf099632f046584cf7978233da66ecbdf19b9328e5e58ca29a4f2dcc6934bc397862d840e684df0aa9342e5f28d0a99372f9464d4cdf97aa337a5ebcbd70ff536d65ea80049b672f9448e4db197ca19d26d7cbe50c3136b65f2839a9b572f7c0324da997be0c5a5e7cbcf0571369e5e7844e9b4b2f3c38f4da3976e22326d0cbb70b3d367e5db87b09b3b27744114d9b97c217126ccc993092d365e5ec85609b2b2f0c4054d9397d212da6c8cbd5091d363e5d081bc9b1b2fa43724d8b97aa1d726c4cbd505f9361e5ef862a9b0b2f7c3bc4d8397760f526c0cbbb011935fe5ef84b09afb2f2c1d04d7b9796249a6bccbcb03f135de5e580589aeb2eec2e34d73979614d26b8cbe9126d35be5e182269adb2f0c0a74d6b97d616f26b4cbe90b41359e5f480ce9acb2ef43ca4d6397b2164a6b0cbdf128d357e5dd82c69abb2f7c0e44d5b97be14426accbdf06f9355e5f4862c9aab2f3c1fb4d5397ca03b26a8cbe509f9353e5ef86409a9b2f7c0174d4b9796159a6a4cbe50e01351e4fe87aa9a8b2edc4284d43935e1e7a6a0ca2b0e4d34fe5e785829a7b2f3c3654b85970a) (ReplayFast.packedGroup 6 0x323439e86791b713cee72b8cbb18a53ce64fc8f37996a2c7279ac9f91e6732d46254ee3955a3b8a798cc81176633aa797cdbd1a1232ea576cb33074e341c5768c0f1dbb3b745804f2d934626845248f29131a3cae33c8db89e53278c08c8d449dcf2d1c5568aa91dcd33065a38aad1c9a3302793c9e907ce35425a3cd071a5a2cbc6958edc9b232a6c54a8bb11b2135b65b08bbf049630d40e684df1ada2d1c6af4f259d1e25746cf4cd5816a080a6dfcdbf155a3352532c24b1545299e5338a651bd53c8e5528c4a9e433ad44d389a519e629747294f1f998a2c342ae4f1d97ee157278dc9e913da3c2463a4f1980c22ffc7104f178bd6141c6ee4ab398ea2c6a766cd69175e33bc6418c6a9e2b2f2c78a82d7102630f458d8c6719fa19f46418c6b0aa632ec7668c749e2b36bc34986e317aa3c5454186689e2b345c62c8e571b7633f478a812504ca2ffc5888ea312e232325eacb9d10be2a041a68c3d1c2a38640038bd49cff2e745514ab592e615747898afd13ba31e457a8195198a3c3c6218b751d1604445788aa114362fe465a88ef0e522bbc28b85d917c23c445428a7f16662ad45ed85eb18de0aac4b58d17176617a405a8e7f18b2395c78a8cfd0cd2001c61c8daf0dc634546f98b7d15652ad64c889731e262bf40ca855d18f22bd421089dd1e1e331455a899112e63c4c57e81950aba31e457a842113ba2dd474582b107952ad65fe8ac107961adc5784bd59a262f22766cb9d15012e366f98ab391be363a78ac2e10cfa2c5c6418e5518d63acc63a4e7f973a396c61e8c1705ae001c6d78cfd1ad2215c5c88e7e988731e457a87bb13ba2ff46888ac118362bc44f286b702223262788c9730aba31e457a82831e1e33144458f1117fa10045bb8afb198a25cc787855d18f2222c7888bfd08022bd41418c4312e63c3c662855d18f22a844458f1117fa286c5fc89dd08022bd45bb8ddd1e2a32d428b8beb15662ccc5ec8cfd150619a2621ccdf1676310c5c689731e1e33142ae8c791542222c7888bfd14362fe44ee840115ea2ddc6ee8f151e2632d428b8afd1dde044457888ef0bb22fac5598a7f1796345c766866919fa2f54575850718de0b846898cf31cae316442f8a81069a305c70a8e19156a1a4c5e44bd59116277466289731e1e157463c8f1117fa100457a8b771bba3c545598aa114362fe465a851717d63b343348cfd0c1e310c5c88bd508422a1465d8c531cae36ec67982e118de2a741ee83cb131e298452f8e7d12da0b646464afb933226546da4ecd96662a0e5308a5f16f5310e4b98f0f198a157463c8aa111163c445fe8a1b17f227742008af516ee377478a8f13196a145c57e8eef02222bc447785d917d62acc1418d171666310c5ec899b19be266459d8a83173a2e7c62c8e5719e52a0e6b48669000e06647168a82988725cc7878cc50aba31e4550888b1e222ff450d8bf913ba100457a8b771bba3c547898cb50a2e2bf4777811115e223bc60d85d917d62acc210890314fe345c6218b9d173e316467e8e570cd236ec61c8daf17a20f2c4c2898f13222c6c63a8f090a0e31bc3718ea312de34546018df319ea3b32621c9730aba277463c8af511163c4c57e8eef02222bc46628f0f1e222ff42008b771bba3c545f58aa114362fe455982831666359c3348007033238b467488ef1506170c66f4cf39be633ca540c85f15452a0e5418a8114fe2cfc5a38b9314b23a6c62186250c622bea789caa519693c5666289731e1e157463c8f1117fa3c545778abf1e253c5666289dd12e62bf42ae8cb516f231e45558af515de1ca47454f138c722bc2559c9730aba31e457a89dd17c22acc7778afc9e2325cc2ae8c7915ea27745618ac115fa2bc40888eee9e1f2aac65a4ab5902625cc2ae8c7915ea331453f89dd16b22b1456f8ab51b9a3a0c57e81951d162f843948daf0e122bba786c3811cd13c2e6d78af09e132bac65d4ed994fe2e6c3b48a8512d22f041258ed89e0f359c61d8c2a9e0b2dcc6ab4d39951a166469c4f038f06070c6874c85992e34ac5318b0097df29745f74b05960a06c432e8c849e03397c654899c9dff315c63d4ee196ee3b8277ecc0f192d3bee2d78d589df332a46ba4ef7941a375277ac96b12de3962597ca63165d3bce4028e8a9de3240c50885eb093e37745a78e6c9ddf2de47454eed9a663bae1d78d849dd30dc46ee4cd989763362773c9f91dcb39346274ee3996a392a770cdb519be106c5e94edf9846313276ecdbd18a93b6e48184bb1c4e2fd4676802516de378276cc013166219847098c9596fa29744ce8eaf1d91370663d8ea79d4e28945118a1f1b82315c5678ad319293b5e4d28ece9dab37cc52e8e529da727dc4f88ead1c9d3b464f889f31aba19c46ad4ecf962e3b3652e8c869d97269452e8bee98ab077c656855318aa3aaa764cb7d1ae93b1e6448aa11d773aec5fe4ec59d6a26947298b171be6321c5838ec398a631ac7594ec194ba2e845ce8b8316fa26746ba88d105ea39e43b18dec9d7f288c50f8ebd99da32e475dcacd17f13ae6222870d15de322275bcaeb1976314c4d28c03148b29746434d159a2a29142fc861302a52916522896c9d6b345c6734eb38aa632ea758ce531be53abe4688e789d5b05644eb883e9d57269458c4ea99352269c5ff8bed84062fb2753ca23143e)))) (q (q (ReplayFast.packedGroup 6 0x268c5d98713190a35e42048b3710ba33047c98b8c9b5732cc1ca8daa9f3f21740bf8eb918153e7658c89a31342395c5838f931be52f3e54b8a991f1e2bc47718599183e2f3c7cdc80f16113e667818e6c9f2f2e446b34f959352269c7c9c73d0cf2080a7c8c9a3134229240f782db1b713e3e5fb8ad716013e3668b8ce69f172c046954f898a5e17a41014f878a163e02795c73d1e553e162cc8da69f0712fc1b887e71d793e0654b8a95192635f27bfc6831aa53df65a38dbf15ea3a9c63c8cbb197e154c0ef8dbd1a562c045688ad519b13dee5068c449ef310047bbcb771bb93dd64f08c1a9b2f11646c54f73942237727b0c81511c6080a7afce6d13ce32ec63a4f5b99020ddc7b4498d95aa2b447aecaa11e9b3d345fe4cb9997233b47a6ca1b17f133de4ef8cf69d7327843f78e6a947f2fe45fa4f4b968e36fc5578a6314ba29cc7a583fb05b23dc46298f091c0e225c51f8c531ea6278460d4a3f997e3b9c6608c57147e2ccc1d38c6517b22d1c6df8aaf152e2a6c54a8dbd1a562c044f989f117f63b146a680f3116202143868aed18c23afc6448c5b082e0ddc75c87fe947f077c2a98cba9e97298c59983a718ca341c5838f4b11be28fc68b8ce714ba395c6298f091ca626947a88c1a947f36ec60c8a3f17763d3452e8a6317ee3d7463c8af512062fdc4f58a63168e29245568aa913f232d46258b1d160234ac6de81df0aa632ec6298b191342268c7ac898f131a302c6dc87ef02323d6c7354f5d9eba2abc63c8aa115ea240c34a89eb1ebe263c6a28f611632271473585070646343a7aecee3160234ac6de81df0aa632ec6298b191ec6263c59b4f4d997e3b9c6608f4d131e275c7ae8c1a9e9b2eec5318c0b1c7a3d7251fccef1e123adc0ef8c531b7a2c646958b01197e31e457a8695147e3d3408c8c1a9e9b35144c78e4e9e97298c59983a718ca29747a08c1b1e963cb46dd8e5718a63c247a289031e853ae66408d729ea7298c5fb8cbb0aa6077c6de8d2b16023b8c7a78e071206345c6738a5d160e39b45b08df31ca63d447a94f719a0e2c1c7558e57163237cc7b88eab16660e9c6328bd91a0e03cc45880851d723dbc6428c61197e077c63c8cef15ea2d844f08f4f1206225c6058f4d1cdd3ae64d189a1168e36fc6838c27155e2a6c54a8eb91a0e31e457a89031ee631e457a8903027a268c4d08b33074e31946138a9715362a546de8c611a56303c5808c5b0ffe32046cb84690c2235cc5f08cf718ea3c2467a8f529b2f36f463c8af50f76319454b8a9519d635f420b83b317c2306c6cb8e4e9ee7077c6778cf518353ae665f8ee716022bb46428c571a56316c6de87ff03be32042a98cef19762d847b38f6917c233dc63a87e90a1633b475c84bb120639b27b8ccc11dc631e45808af51a56240c6de81df19de33d460d4f6d998231e457a8903168e2ab455489ed160639b40e18d11196a2c727b7cb33074e341c5578a9b152a3dbc65f8c791ed62bbc7b68f6905ca302462d8c0f1b7a077c67789e118353dbe7558d07160234ac6de81df19de278460d4f6d984e1fa41bb8f1b15e13dae5568aa91e693da654b8a951afa11a46b94f67827a30fc7b2874d1cd9365e5788cbd141a1a0c6224a3f93c6306a4ebc9eb18a6381c34a8d4512fa314c4eb8c531c0e10845318b33074e31946de8d2b16022c8c4bc8ed293af077c2a98cba9927324c72d4e3d98a62ccc1d38c651a0e38f46958b011c9e315271ecdbd03be154c65d4e07968e36fc7538f449ebb2abc5a38dbf18ae27ac7558b191342268c7ae81190fde3d94735813505e2120c3a68e071a1a38f479489d7139a263410189810a5e25fc0e08d43147e078c15f8ccf1c022ddc5b78d969ecb12ec283832319153d8e63c8af50d2a3ca460d4f61955e31e45508af512062fdc4f58c531976154c0ef8dbd1a562c047a78e6b1de22c345fc80ff18353d7e63c8af516660e9c6328b071806302c7ae8c8718a632ec2a98e4f03bd3d76481869513d629244d089a31e521fbc08c898d1cd636e47adc73312fe374a7accc7915ea1a547948c1a9eaf2ff457786ad1756071474a8f5589d2359a7a6cf4f197e2ab4554844b138e35342f58f4c9ea73d3c65f88971206302c5568aa91cd6112c4e38d4d0bd6344465a8c4a9e9f32fc5568aa91e9d3d467a2890313c2298c5568aa90fde32ec735855303be36f46958b01197e3b8c7a7c50706463d366888cb518953cb67a58c1b14ba298c59983a718ca3d046838c191e9233bc78481df18a636f458c8d2b1e5a2c0434a8cbf15ea31e27a5ca5d14c62ccc1d38c651e823d2c5838df31bea395c60c8c531e923c227a5c94b1a2e339a7a1ca5d19ea394c68b8ce69e932c1c7a48e5718a63d1434a8f470aa632ea7a4cdbb1be6306c5318f4916c2306c4f08a6316660e9c632869512063cb47338f3f10ca154c6a28f4303bd3d2657a8c79197e2c046958dbd03be154c79f8cf519ca3cb27a3cc1b14c62ccc1d38c6514ba077c7278d17131e339c7948e529e8b298c57a8c79197632fc2a98c41960231040ef4f43931e393a7a0cb471b7e2c1c4d28eb51d6e3b147538e530d2a36ec60c89eb1e82263433c8b229e83351439e897d16453cfe52e8b071806321c65d8c529833292460c8ea3991a25ac4b789711d453cf65248c191cae2c646dd89a11346) (q (ReplayFast.packedGroup 6 0x2cda672ca5d1e7a3ea460c8ce5049205bc42e8bd11f3a3eac6608f8d160e298c46f8f431ca63cfc6f9855303be36f46958f9516013e767d48c531d5632146298b19184e3e7446f8bb31f22330463a8fa715e13d0e5318f429f4f2e6c5488fa69f5f27cc4f88d5c99cb3cf47d48c19131e3d2c75b8ce51f5e2d1c6df8aaf1f1e3b9c62b8fa518a63df444b8ed114c62c027d7cd2b1b7a077c2a98faf1a5636f40ef85531976314c7ac8b189f5f3b9c7d68cbb18a5339679e8fa91832263c79e8ce518a63eac6608faf1e7a17d41d38c6511be3d045318b009f5f34ac6de81df0aa632ea672cf3d1f522c646728f631831339666088df1e593eb65578b471b7e315c4c78b191f5a3d9460d8f2919ca3ae27d6c98f0d2a3ca460d4fa59d56298c5804eb79a0e2c1c6778eb703be36f46958a6316013eae7c78f6919753ea67c68dbb1cae298c52e8c531ca63d0e4d28cb69e7b3cf47718f43197e2b5c59983a71f523eac42e8fa49f573d0c60c8dbb1cae3c246294fa99e863ea46dd8e571e12314a7d4cf43197e3ea460c8f43197e3eac7848c529f572c6463c8af50d2a263c7948c1a9f532b5c59983a718ca341c6778e4f03bd3e9e2858c939926332a7d2cc651a0e33bc72781de96a72d4c6af4f5b9a5632fc63c8af5112e2abc7b58aa115ae2ccc7ad85af08662fe47288b0d0c3a17ac577893d1a9d3d6e65f8c7915ea225c56b8b33074e2abc7b58aa11aba35842f58471161a303c5fc853310ce2bba795ca491e553cf67a18b0711be3c246298e571e7a37ca5e7c1c514c9342e2398c0f1ca22bbc59d87a916d2357a7a1ca5d1e863b8c7a78cbf18f22bd44818f4b1f1a342c5e78bd11e9e32fc63c8af512063dac68b8aaf154227ac42e862f171a39b47358c0b15e22bbc5ab8b5b16be3ae407f8a8d16322fe46298c590e1209bc68c81c51eb52f3e60c8dbb1ca63ae460d4f5b9b5e30845324d0b9dc63d3c65f8c7915ea225c5578f6b15422fdc7c68d4f1ac2342c60c8dbb1cae394c6298f510b5e302c6e7cbf90bd62c32685cbdd1e9e32fc63c8af50f76240c7b58d17155e2a847c68b0713d62e347368e6b15de2d6c5af8b61178a290c4e38bf91ca62c645868df318a631647788d191816092c08381771512342c5788bb30e1209bc58a8ca71b9d3d0e65f8c7915ea240c46f8f9318a632ec2a981df1e863d6c65f8ad716660e9c6328c7915ea240c5578f6b154227ac5c68aef179e393a7adcc191eb6306a7a1ccbf18f22bd44818f8d12963cb46dd8df51e86306a5e7cbd11b7a34ac5ef8ad716660e9c6328a97152a05bc124810515e2318465e837708e635cc060874518be30445e74fa39a5632fc63c8af51206084456b8b33074e2abc7b58aa11f1a252c23984a9073a2bbc7288c0f16c62e344f58c191b7637d47298fa18f522cec6af4b8d96c62c0c7368bf9004a2c327adcf8d129636ec7a18df49f27395c7ce8f92996f2c047baccbb1ed334ac7b485529d8b17d41d38c651b7a34ac7c78cc110ba393a7b4cdbd03bd3e4e6dd8c189883317c6d94f6f952e2a545d98d789f3f31840ef4f87813234d27a5cf4b168e341c5568aa914c629cc7c38a2513f23b9c7b58cb5160231e46958af51b7a240c0ef85531976314c72b8dbb1f3e0fec16c8b1d19de21240bf8f6f19093e1e5318d07160e3e1c65f8c411f0e32fc5578b471b7e315c5398a5d14c63d2c7c983fb05b23304424817f1ed22ccc1d38c65168e36fc7538ec512062d847ba8e6c9ed32c046428d2b1b7a077c2a98f691976314a620ccef1d6e31026d5cb611be53da60bf8dbd03be154c7b48af5120632ec6298f6e9ed32f645a38dbf160e2a6c54a8e571ede37cc48180f3010a12ec5768ced18b61ffc6408b371ed215b41bb8c889f0f298c59983a718ca29cc7a58bd91a0e2c1c5578a9b152a2fdc63c8f8718f22bd44818a5d14c63d2c5838f9307f60b646d581df0aa632ec6298e57163237cc67a8c1a9f0f3e1c7cf83fb05b233bc78481df18a636f472b8d2b1be62c04771884901e602146308cb7181e2bbc2b68c5b15e23d6c3ff4dab97ee36f46958b011dc605fc63c8af512063e345838dab15ea240c5b08e6d13c2306a6d5cdf31ca63ae460d4f6f97b22c1c72b8df316c203cc0428f6f1cd93e1e6dd8e571e12314a7cfcf4b1f263e7c60c4f2f9dce3dac7c78d2b1e5d3e7e6838f9f1f0e3dac7c78d2b1b7a077c6774f879a0e3e1c63c8bf714c62ccc1d38c651b7a34ac5808e4f1b7a34ac5318b33074e31945398bd117b22c1c5578a9b152a092442e810518c23b8c65e88df1e623c243ff854318a6316c72b8c0f1be60aa43c08aef1b5639427c3c1df19dd3e7e6838f9f197e298c5838dbd1a563adc5804f9f83be33ba7c9cf931f1a36ec52e8e53134a395c6298f9f1ea2306a658c91719613e7e7c68dbb1cae314c70389031296237c6fa8f4318353e4e60c8f4b17a22f646838b07152e2a545318a7314de29c47c98a6316660e9c6328a5d18323d2c5e88bd91b7a34ac5d9871318c233ac060874518be3044727816f10ba041465e8bcf198232fc46f8b011f2a3b127c9c1df18aa154c7c98f4b197e31e465d8af518a6240c58c8f9d11be3e7c7714f93960234ac7c98c271976314c58c8f9d166e05bc1248af1190a2ecc7c88c7517362a447c34f939976314c72b8b191342) (ReplayFast.packedGroup 6 0x11747994faf98b20ffc2378db69f67297463c8af50d2a2c1c6018e57190e36ec60c898f1f66263c5838e571be629746018c871b7a2b5c59983a718ca31e457a86951eea3ebc60d8f29020a09245d98cbd18c216643a08ceb08121d1462e8e1f18223b246918d21172e0e5473c4fb395e205bc7948c1a9e57314c72b8dbb183232fc7958fb5181631e457a8903160e300c52e8c871d723eca7dacfb51836263c6298b07180629746438c7915ea240c34a8eb91e5205bc6198af096a7210c4598b089e57314c5838c0314ba321c4d189a11cae36ec60c8f2b18a6395c6dd8c19197e31e45578f6b15422d4c7db8c531cae36ec60c8b53160e37cc6298e571b76306460589e317d632fc56b8b33074e31946838e4f03be154c6778a8d18a62c1c6018a5d190e32fc63c8af512062abc7b58aa1184e31343f78b8d1cce2bbc5ab8b5b16be3b127dbcaf11e063eca7dacc53160e300c52e8c871342395c6dd89a31e553ece56b8b33074e31946838e4f03be33ba7d8cd851afe203c14d8b089f373e6c6904ec585c230d463a8fa7849607145518c3d000e359c67e8bab020e2c225a9cb0718a6395c6f98c0314ba321c65f8c7915ea1a544c78b5318a62c1c6018a5d190e395c6dd8cbf18f22bd44818aaf1ed62a847ba8c2713d63c0c5c68af117663e445778c75173a0b840e28a9118263b225a9cc3315e205bc7948c1a98672c1c6298e571be6300c52e8c871b76309c7c88c751736309c6298e571b762c1c6018a5d190e306c4c78c7915ea1a547c88c7517663ca41248a8d15ae2ccc1d38c651a0e270463081df19dd270628587411f0139be61e8c5d1c3e2c54764899d04963aba7d7cbd11e52306a609cca91cb52b5672885e51a092b4665d855303be36f46958b0115a22b5451f4f418172282c6ee4ec78e1a3b1c5788ee699a712fc1b88d0e9f332d847cc4a7194c63b727a5cb6f1b2536ae4d189a11ec138f64d189a1024a02d41014ec7968e36fc55783230e1a141c763498d931a32da79ec9a31342049405a82029eeb3dd45318f3d1c7a3dd479e8fa51a562cda7c7cb0718f23e3c57a8d2b120636f40ef855319763cfc6298cf514df395c6f94f3d9eea3cf475b82d914c62d1c6df8aaf14de36ac7a5856d07ba2f445388c5319a6381c60d4cd399122fec65b4a719e962f4453785150ada2d1c6df8f751e7a3adc16c8a71160e395c58c8fa51be6334c7a08f3d1766304a7a0cc8915ea240c67a8c1a9dbb17d41d38d0719a632f476e4e0795262c1c7c68a5d18a63d0c7298df316c2381c4818aaf168e36fc7738c571a2e298c2fa83a718ca27847508e6d16063cfc22285070aa63af40ef8d191b7a31845cc8d2b06ee2c044d389a91ec231643088c929e9729bc7ba8a631e963d046298e07112e3ebc5808d2b1b7a077c2a98cba9e832abc5a38dbf1b563b9c62b8a6f1eea3cf475b82d91e962c647d28d2b1b7a077c2a98f531e823d927a9cb071cae37cc5b08b191d5633947a98e6d1cde35844e8844b138203ec2e58719199e38e42f58b531865339609a8e230b9635846a785af0bd6333a6d5cf7518f23e3c57a8d2b1b7a077c2a98cbb18a62c647a0cf3d19762c1c16c8c531cae37cc4818eb719ea306a537cf751e7a3adc16c83fb160e330463c8f8f15ea34ac4818dbd03be154c65d8c531cae2c646f98cf518353dd67ba8cbf18f22bd44818bf71e7a3e345838a5d07f63b8c5378c0b1e823c247a789e11ea239b47298daa9e8329bc6058f75197e2b5c59983a718ca31e457a89031a0e2c1c6298e57163237cc67a8cef1c9e077a7c2ca97153202647c24a6f9e7a0fec7718a7114ba29bc5e88f75197e2b5c59983a718ca31e457a88971206345c7a58f8d160e15b428a876f07ba2bc47a08cbb1e12154c7a781df1ab236f46308cbd1ea633947298df316c239b44f38c590c22304a7a0ccbf14de3cf41fd8ee30ada2bc43b7851517a23dd456b8b33074e31e457a889712063d2c6838b0718a6395c58c8df31e823cf45388bb318253d0665e8dbd03be33bc7a78b611e8133965fb8f5118353d4e5838e57163237cc4e38b611cdd3d066ac89c71cdd304e5498a97153202642cc8d351826369a537ca6f18163dd465f8f3d07f63d046298f0913c23d4a7a0ca6f18163dd465f8ad716660e9c6328c7915ea240c6838b071cae2c646f98cf519de393c0ef4a7393c22d847364a6f9eea32fc79e83fb14de3c247a989e1183529be79e83fb1dc629bc5398f75197e31e457a889715ae2ccc1d38aaf1ed62a847a58d07160e309c6298e57163237cc4d089a31b9e2fac7a78cef03be36f47a08d5d194a0a645fc8cbd161a2ecc7b08371127a31d45788aef151e2e740e286d90a8e396c6108dae9e832fac65f8ad716660e9c5578f6b18f22a842f58471161a2ff46078bf91762364425f810d15e22b0463b4f7585b23cf26e7cd611a9e16bc6e74c419882216a79eca5d1e7a3ea460c8f8d160e298c7ba8f411e7a33947d48c1911be3e9c65d85531d8a077a7d3cc531f4a34ac59b4f759f3a314c7a18e531e7e37cc2a981df1b7a34ac7ca8b009f3b2c1c72b8b191be626844d18f2a9e83297479e8eb70bea0e9c6328a631e82298c6728f3d1e96237c7ce8e071f56225c6608ed116023dd27a0cf41160234ac6de81df0aa63cfc7a18c531f253e766298fa51a56))) (q (q (ReplayFast.packedGroup 6 0x20145b88e8b1aa235243d083a31bba34427dcc6b71f713ac631c8ddc9f3332fc63c8af512062abc7b58aa11f1a2c1c7cc8f0b1d612f765ec8dbd197e2b5c59983a718ca31e457a828312062abc7b58aa113c229cc5b08b8d16062bbc5fc867d08e62c346078c6114622cec7ddc88b19bd2bee60a8d7f1722081c63389b29a173b8c79586e31e62294c52e8f8d160e306c6858cbf1ed632ec2a981df1b7a2b5c59983a71eea294c77186e31f3632f46958c6518f22bd40688aaf155a2aa47a48c61039e2bec5ec82e1062207d45778e51181e087c4458fba95f732fc7b58cbb0aa6077c6de8ad716660e9c7ba8a531dc61b8c7cd8cbd18ca3d2463081cf16fa306c63c8af5050610845578c1517b60a6c0738fa716122ff46078a2d04de28444458afb1d5a0f2c4c589cf1322080c46988331e1232fc7b58cbb0aa6077c6de8d2b18f22bd414186e712062abc5508ad716663dd45c68aef17ba2d345ad8cc31a3205cc31281071ca2079c7764bdd9cce3a845e281771a3235540838bdd1dd9342e6f98e571ca63c245498cbf18f22bd44818f6b1a2e2abc5508f7513c21fbc5c68e6715de2d5c5ad8b5f1a3231640e28a65187a305c16b80131b5e3f061538da29e6332fc7b58c7915ea240c7988af1155e2a845838c531cae3cac7e08df31f323b8c6838a8b1a16306c4f28cbf1ed631e457a8903155e2a845838c531cae37cc7cc8d0717a2082c0668d6b03be33ba685cd0b03be33ba7e0cee3197e2bc47e08a5d160e300c6298c8718f22bd44818aaf1ed62a847ba8d0718363c2c7e181df19dd2b9e5738d849f872a2c5298cbf15ae2ccc1d38c651e8e31843a08ccb860e346a7a3ccbf15e2306c4f28a0d18f22bd43dd8aad15521adc7dc8cb5189604440ca8c991d1628b46884fc194ba2c1c6018c53190e32fc63c8af512062abc7b58aa11a0e2f447e086e315e2279460d4fc18416033460d8d6b03be33bc785cf031d7135ae60d8cbf15ae2ccc1d38c6518f22bd43dd8aad155236f46308cbd0d0632d47d88c4a9e633cc47718f2b0dc62a4c52e8b071806314c6438cbf18f22bd44818d07183633d468581df19dd3cc67718f2b0dc6314c72b8a53197e2b5c59983a718ca3dd45838df318363efc7a48f3103be36f46308cbf15ae2ccc1d38a531dc61b8c7cd8cbd1a5631e457a80d11ed62abc5568aa9039e35ac5ec82e1062207d45778e51181e087c4458fb31a9535ae65f8ad716660e9c5298ee30dc63e6c65e81cf183629745838c0318a6321c0548d2b16fa268c4d08c7915ea10840688f6b155e2ab45548c1517b60a6c0738fa716122ff46078a1111160f2c4c88203106635ac2208fba9ad728ac5f28ee3197e35ac11a8e0b111609bc3718a9318f22bd42108ad716663ab463e88331e1630345d989689e17121416b8d851b662f740f38f0b02e63942785cbeb14fe31e457a80d10dce352c6aa8be117c622147854d0b94ba2c1c6018c53190e294c7718cbf15ae2ccc1d38c6518f22bd41088f6b1eea2abc6de8d2b1c7a31845d98cf11a16294c5e584a9019a346a685cbd9073a342a7d1cb8101ce3052798ccef1a0d3d263718a931a471d045ddc30719e13eee6a58fb38e523cca7cdca931f0a02640b68c0d1b453efe5be8a5d160e300c6298c8714a62edc65f8c7915ea240c5578f6b15423dd461389e10fde2e347338aef16be0b8463a8b35966a140467c4f2b9dc63cac7df8ee31f363cac65f8c7915ea240c5578f6b15423ecc5a98af11f323c227d9ccbf1ed63cac63c8af512062abc5508fb31e563eec4c78a5d177632fc65d855303be36f456b8b33074e319463c8af50d2a3dd460d8d2304ca31847a48105197a3cc45ec8fa31e113d265dd8cbf17ee3d247844fb395e23e647844f9b9f3632fc7b58ee31e5632ec2a981df18f22bd44818aaf1542306c7d98fc119662d4c5778af113ca2e347844fc1983632fc63c8af50f761a547e0898f1e8e278c578816f141a332c6a24fc1983632fc63c8a5d15ea240c7c68c191b76394c75c8f089f7f32fc56b8b33074e319465d85531c9e077a7dec7e91f01318e6318d729f6328240888c449e633cc42a18fb09f7732fc7c68a5d183236ec7298c7915ea240c60d8cf51e113e664f68f989a1f15d431c8d0e9f7332fc63c8af50f762ab45548d5102223cca7dbc9ed1719332e25e8d529f4f2bd45ed829b01ce2ff46078a111eed3e6e65f8f6b1dc63cac65d855303be31e45578aa117d63ecc7cd8f4715e23c0c7844f9b997e3dac63c8aaf15423e344a58c191bea3e6c60d8f8d14ba30646dd8e5317d63c244f08a8d197e31e457a89031ed6345c5578aa10fde2e347338aef16ae2d6c5af82e11a323e9c62c4f9b95e23c0c7844c3385c23b227a3c98f14ba32fc65d855303be36f456b8b33074e319463c8af50d2a345c7c6894b160e306c5468d231e8e32fc56b8b33074e31e457a86951976154c0ef8dbd131e306c69189e318ca2a5c54a8c331a8a04141248bb3197a31842cc87411af203043a28c5f1822307c7cd4f479bea37cc7a38e53020a09247c88cbd18c22ecc62c85990a16332c6318dae98672a344f18cbf1976154c0ef8dbd18f22bd44818ad716660e9c54b8a99176a2194392872f197a16646d3885b18be36cc78489dd16d639e67338b4b1ba9348e4f18bd10d2635143978cbc9c3f) (ReplayFast.packedGroup 6 0x3ca44eb8b18976b2a3460d89e116d63f0c54b8a990d2a240c6a28bb510ca1c943978e671dba2d2c34985991baa369c4ee8c409ee73f0c75b8fbd14ba2c1c6018aaf17f63f0c4c68c53190e2bd44818eb71ee63aec75c8c1a9ee73dcc7cc8bdd19813ef65e88a631f862abc5fd8b011a5636f40ef855314ba2c1c601898d18a6321c72b8af512063ea46138c4d183633d44f087ef1be6399c5ab8b6316b62d7c5778c3518ea092c5448fbd1832294c67c4fbd9f8609246428bb30bda3ef27b8cbdf14c63f0c75b8f711ea53aee55083230a0e3aea795cb7d05c230525eeca631f862abc5fd8b011a5636f40ef855314ba2c1c601898d18a6321c72b8af512063dd46138c4d183633d44f087ef1be6399c5ab8b6316b62d7c5778c3518ea0b8412587691d9232a467f4f9995e22e365498a5314c63f0c5578bfb160234ac6de81df0aa629745838c03131a314c6438af512062a845d08f75184e313460d8f8f13c22e343f78b7d15de399c5cf8b5b16be30d463a824b17061da467c8cff1a021b8c335831f181237a47478a8719423e627b9ca5d160e300c5578bfb1f8626346298c8715ea1a547d48c19131e3ca460d4fc3997e2b5c59983a718ca3f0c6058f731c9e077a7e1cfc314a62f747958cbf15ae2ccc1d38aaf1ed631e45508af51eea3bc45e8856d0ede0f7428a8af11f9e2a4c5778f31161a2fe46658f9b19793bc67e18a5314ba2f745f58f2b197e2b5c59983a718ca31e457a8897155e3dac5508f75160e300c60d8f731a163bc40ef8af11e123f3c5498c5315de395c6e78c869f8732fc56b8b33074e31947e18c0b1ee6393c0ef4fc39f86314c7848bf718353f3e356870916113f0e7e18c1a97bb2f7460d4fcd849633e27e0cc2b1b5e2a147e04eed9a12314a7a8cb311d912f765ee8cbf15ae2ccc1d38c651c9e077c7b94fc9960e22c42818fc91be535762a38f849ee73cac65f8c7915ea240c683855319de32ec7a78eb91f97314c58c4afb95823d6e5d58e9499973cac4338a5314ba32fc63c8af5112e3dd45838c031b7a325c0ef85531976314c72b8c871df62f640428cca9f332b0454e4fc99942303a5eecef11a0e33bc0ef8dbd17ba294c65f8f2b1a162bc456b8b33074e3dd47e48bd10a2a3e627e4ca5d160e300c7b58cbf1a0e3bc47848c53190e395c67781df17ba294c7958d0b15e22a4c56b8b33074e319463c8af5112e2abc5508f751f923bc46838cef03be36f45ee8a53197e3cac6858af115ae2ccc1d38c791ed63dd45578f5b17b617ac2388bfd181e2b045d58b8115f53d6e52e8b0718063dac65f8d071de23c246298c871cae33bc0ef8dbd17ba294c7958d0b15e22a4c56b8b33074e319463c8af5112e2abc5508f751eb63f2c65f8f2b1a162bc47788d0719de077c6de8a5d160e300c7848c53190e395c5ee8a5315262b5c59983a718ca31e457a88971eea3dcc6de8d2b1e5632fc56b8b33074e319463c8af5112e2c1c2a38417197a318414c8d5d1162140c1908df3181e39445cf8f51175e1fd4776810c9ee73e6c65e82991aba3dcc6078f510ffe340c5d989689f972c245fc8ca51f962c1c45885031be6303c5be8f5100fa38f27e5cc61082e2ecc68d4fc995de3cc45868bf910ce373a7cccf9b1979373e6e78bd9010a16e46f98c61060e105c68d4afb98ee3a0271ecd8f08b13d6e6de8d2b1e5632fc56b8b33074e319463c8af5112e2c1c5ec8f5b1aba31842198e3d1ca2015c6f94f7394a62c1c28180f318c2332e6658df29ddb38dc4d94ef19e562abc7b58cbf18f22a8457a89e11e9e3bc477680ff169e2fe458685eb1ee52f767e18c5317ee3c22776cf2b197e31e457a890313c23d3c7364d0b997e31e457a87bb155e3dac5508aad155215b466989e5141a354c6a883a3196a2fe46258b0d140217ac6ee4ef19e5632fc63c8af512063d3c7354f318bd6284449e8f309ea32a6c54a8b81175e362a5fbca5d1e562f7c65f8c7915ea240c5578f6b15422fdc7c68f5113c23d3c7298e6b1b7603fc60c8bf91de22c327e1cf2b197e31e457a86951cae36ec60c8b19131e21747944fbf9f7e2a82798cb6f1bb93ac65b78eb09f8b314c5374d0f955e3dac65f8c791542343c7e24b8d93c22e327dfc2ab04623d327e3cfc7154134266848cba983f0b5c0b68cbf15ae2abc2cc8c1f1a42203c6e54f5797fa2b047ab4f2b9e563b8c7df8ee31e6232fc7b58aaf18f232cc5778b5315e22fac7e28c1a9e633cac7718f311f863cc465d855303be3b8c60d8d0b1dda2f747844eed9e56342c7988f091eea3dac65f8ee318361b8c5498cbb0aa6077c6de8d2b14a62b5c59983a718ca31e457a828312062abc55089e114e62d845c68b031cce3a845778bf9178a3464586826f1732041c5188eed03ce394457d80e7181e2cec3c08cdf11162ecc6788c609f8732fc5788cbb0aa6077c52e8ad716660e9c6328f7518363d1c63080cd1f863e647844fbf997e2b5c59983a718ca3efc65d85531c9e077a7dfccbf1ed62abc63c8aa115ea240c6058fbf15e229745838c0318a6321c7858ad716660e9c6328d071c9e077c6774fc7908622cc7a64fbf981632fc56b8b33074e319468386e31c9e077c2a98cbb19de29745838c0318a6321c72b8cbf18f22bd44818cf51f7e37ca7e2ca0d197e31e457a87bb155a2aa44f28cb51896)) (q (ReplayFast.packedGroup 6 0x2abc5a38dbf18ae29745318f75160e300c6138c4d1c123f0c7d48a2718322a2c5298c1b13da28345578b471b7e315c68b8a5d14c63dd47c68b0712061b9c3dd89f30f7610844818fc31f52289c60c8a8b14a6306c4f68a630bea0e9c6328f7516fa32a47e18fa9144e306460d8a5d160e300c5578bfb154226345ee8c5319823c2c6434ca998f233045d98ca91f3a25a42a9895d03be3a3c6de80e71a562bb45808ed3111634c43a08cf093e73e3c7ca8cc118a632a47a18e531be62d845398e6716063a840e180f502ee219468c8ad11d7e31145cc89f3134e26a44fb8be11a7a3d8476e8c5901323012704c4bb15ea3a9c7a28c791602314c6608d2b1cae321c6de81df0aa638246608a5313da28345318fc316fa3e9417884831c8a32a47d1874105c234c467680f516ed38267ca8df3026a0bc43a68e091c8a38e46548dab1f86294c7ba8bd91e7a34c45d98cf09b573cf46d58d3118ea35b43088969178225745c58b9d176e3a3a721c74d1c72357a705cfa11d4e3d146298c8713463ae409a82f11c16390c7228d531aa21a0c1d189fb18fa333c50185eb1d593e8660d89ed12061eec73581771aa52dde4678d509f47298c7e18f751f4630545768bdb05362fd45bb81c31c0130165328c051b4532a65a38aad1552082c0668edd1a621a0c7d88ee49f4b2a2c4f68a5d1f863dd45838c03184e31347d28c871a563d0c3f78eb91b7a399c0e180f50f06077c5ab8b5b16be3af42a98c3518ea0b8412587691d9232a458a4a27983627b45068a5d168e36fc5838c03131e05bc73c8ea71e8a314c6438f290d16388c75c81c30f06289a73ccc1b16d61a544818d4510ca1c9473c4f2d9e86321a7b9cb471b7e3dcc6448c7914ba298c7e18eb71eea2c1c6018c1b151a3cb45298fa117a23e6c76e8515039e33046988f491e023a9c7a28c531cae321c7ca8df30e9a2d8471c8ef09f433cb45298c1b168e36fc7b98c8918f22abc62b8a5d14c63f0c75b8f75160e300c7d08f7114a6306c5578b471b7e315c52e8a631f863dd45838c0316fa3f2425d8ea71e8a3d946298c871d72339471185cb1c7a3e6c76e82991a9a2f6c2f584711b1e2fd457684591b213dc67b889e114ba298c7e18f8d160e240c37388971f2a314c7a18e531be629cc5b083230a0e399c568817710ca27cc4fb8ed11a7a22c476e85471c0d3dc67538f451eca314c7b88f531cae321c7ca8bdb1be6388c45885cb190a353420b8dd29f432a3460d8a5d14c63f0c5a38dbf160e300c66086e31ede3a9c7a28c531cae321c7d08a631f862d1c6df8f6f1d4e2c046958dbd03be154c7a284bb1eea294c3718a8d18362df47a48fcd190a0bc47218ccb14ba2c1c6018c53190e268c4d08a531836298c7e18f75184e0b847958bdb0536039c5fa8aed1422222c1e5899104062cd42378c7499972edc73e8d03176625a27d0cf951be61d345b08e391e7a3bc46424f0193c2345c52e8a631f863e3458389031f2a314c7a18f3f1ca6154c6f981df16c236f47508d2b1a322c044d389a91ec231642858611172a324a698c5f5074e31946838c6118aa32126e9c2991f363b7271ecb7d14a6298c7e18f750a8e105c76e8c85053216e42818d4d19da2bb45ed8e3d19413f265298a8d14ba298c7e185f5074e31947ba8f8d112e3f2437384211836298c7e185f5074e31942a384171dba34c46e94fc99f363b746e9855303be36f46958b01176627cc4d289f11da225a46a68e5317b225742228cf118123afc7e48c609ba72a3460d8dd31976314a6e9c90316fa278452e8f75160e300c6138c4d190e32ec3f780a90532399c6e98b5716b62d7c5dc8c3518ea092c3b48f009de33bc45ec839d09522bb47d08b0a9de3294c7ba8bb319e12ede5ed829b17ea3b6e5088eda966b2df45298bb716693dbe7e18a631eea294c3718f9b1dba306c4f08a5d1f1a2c1c48186e71ede1b9c2108fc314c63dd452986e31f363b7460d85f5074e31947a48d311f393dbe7ca8c531e863cfc72985531be6077c5b08dbd1cce34ac0bb8865160227cc4fb8d3c9f2b2c1c6018e57190e33d46f94d318aa6077c6de8c611a562c044f989a7135227dc7698d3109c6080a7cec903183632ec7e6ca5313c229745838c03184e31346298c870fde399c5ad8b5f186a3f3463a4f2d968e36fc7b98c8918f22abc62b8fc31f52298c75b8c191e5a2f4442e8249020a330476e85991f3a3f0c7d48c1914ba298c7c68b071f2a240c5468c1b13c23f0c2fa83a718ca3dd46838f991632314c7b78c5518c2318c3a08ebf16c63a8468c8b97176633ac58f8ec89edf314c5318fc3160234ac6de81df0aa632ea7cacf9318a63d0c79f8e530aa637cc0ef8dbd1a563e545804f9d9d4e3d146428c531f3a29745838c0318a6321c7e18fa91eea309c5be87411ede10245d98f9118ba3bc463a4f2d9f863ea460c898f168e36fc7b98c8918f22abc62b8eb71e5a332c5468c1b13c229745318fc3168e36fc5838c03184e31345da84bb1d4e3d145808c531a56321c6de87ef1e52077c34585531c46399c5ab8b6316b62d7c7628cec999733044eb8fac9de32e6c6ba4c63952e2a54170837718c636ba4e0c91713813e664818a8d183627847e18fa9184e26947a187ef190a399c5d98f9116ae270463a4fad9d4e3d146298fac93af306c7e18fa90d2a) (ReplayFast.packedGroup 6 0x316c3ff8459181230e47158e2d1b1e1a3c7308a79150a361c6d68ae9083e157a7decb0d17fa2fe414d8fbd043e39441888f5716c605e47344f6f9116271650884010795275e4d189d69ddf263c65f8c7915ea0a0c2108ad716660e9c68b8b071806283c0ca83cb0ab62f6c4c58b7d13ae321c6298cbb0aa6077c6de8bb31f12162c4cc899518b22e6c7b98c0f1dde2de42e18cc69ee73f0c5de8a9b152a07d46ba8f7318b5275e4d08f8897772d1c5568aa91ee93ec65e88fb09c7b1da472d4e23941e3bba772cb47155a2aa42ec8ee497830c1c3a08ceb0812303404c8da0996f298c4d48cb6989f2d1c5568aa902223b92774c8c11a852a7e14d8a9e95a328343dd8b47155a2aa44f28fad15a217ac7748e4d16ea313a58ccb6d1ba93d163f48e5a99ab049466a4a9f9afe2a7c6d44a99952e2a645f1868314e202646d34fb1983627945a38aad155203341058d3114e21a0c7d88ee49f7b02a434f812f1aa93b763b48cff0a02367a7d6c4bf0746354a7d0c5eb142208b2612ca6318492be64f889f704592d265a58b491ba93dde57a8f7717f934063b48d009f17298c7c54d8398ba360a5e7ca8d189a2d5c5b18b5b16be33b461a8bcf18e931065088de09f0b3e6c2cc8f85150a3102587c76915263b645878af91cbd3dd622e8ee494d329a47ba4e0b9166210c66c4f759d5632da7dac8b3108628fa5c3ca97152a2e1a4c6cbfb13193dce62e8458984b269c65b4a9f88862a7a4e0cb9b13812be63f085011b662be46d04b0f951a30f460b82d700262c3c6128db29f873f0c5318f731f15322e25d81c30f06322a7c5c5f5074e31946838e4f166e31547c54f739f863adc7b98beb1f6a3dd4506856d1c163b9c63c8fa115e9382e2b689ed141a29745a38dbf160e300c7058c1a9eeb3ed47e18fa914c63adc7ba8fad17a2217428a8c191dba294c7de8ee71f362bc27decfc31f52217460c8a630a2a3ef476e4fad9ee62fac7e18a5d1d6e2c1c6018fad1dce3cbc63c8c5315ea321c4818eb918353eb67da8f731f863adc7a28fac9f7b294c5e88f75168e36fc7de8f9b19113c5e5088f169e8b294c5578b471b7e315c5f58a5d1f863dd45838c0318362a2c7a28a8b183627845298beb1a2e2e847ba8aa9120639b475c8b5716b62d7c58c8c531766316468c8b8304962f046808e5f063e19ac54384a515ba3a4a7a2c4bb15ea3a9c7a28c8918a63f3c72b8c8719da3ae47118ce50b962f6404285b91be634c471e8bba9f5b2d1c6df8fb51f863ea475b8c19131e275c7d64fb59ee63f0c75b8f75184e3ed44f689c514a63dbc5138bd10d6e34c47b68fc31d6e3dcc7da89c513da3dbc51386b71a62298c3f98edd17a22f947ba8cb314a62a5c5568a99152a2aa454580991b4619840098c11191e38a46d281011a3635cc3088d9a9edb33047b68e7b1f563edc5af83070bda31d45478d1a9edf2fac5a38aad155227e450e8a211dce32d463c8b1d0c922bd465989031ede3af2513cfb5141a2abc5a38dbf18ae27b45f58a5d160e300c60d8fa109762bd47538f4518f2314c6608c8719663ae4676813505e239145134fb7955e31e457a8aa115de240c7db4a279aa220144fd49c59f863adc7b98fb5141a2fac7d48c19131e05bc4e28af518f23b9c5134fb59f6a2e347b18fb51f863ea460c8fbd13d631e473c8cc09ec73ed47e18fa918362e344f08f6318313ed65a38aad155227e47738cb515e22d4c58e4b8d9836278473c8cc118f22e345784f6397d62d1c5568aa9131e3d8c4fc8ee71e5e32d47da8b1c9ec73f0c73c8cc11f563d8c7e54e7997d62d1c6df8aaf19662d4c6448af515de240c7b7cb631cd93dce7e18eb71ee63b9c63c8af51ede2bc45068e790e1a15b47d04e799ee63b9c7b78af11e5e314c5568cb513f23f0c7d48eb7168e2aa458e8e7902de3e9460c4e799ee627e45568cb5168e2aa458e8ee71ede2bc47978c531f863adc7d28fc31d6e3dcc7738f6f15e227b45068c7915ea3ea460c898f1cf13e9663c8af5120619247e18c1b1f4a3e3a7b7ca631f863dcc5128b011a5636f40ef8553155a32d47978ee713f23ea475b8f75168e2aa47b78b1d1eb22f4442e851518323b745298f9a9eb33dcc4fc8aad196a2d1c5548fc31d6e3b9c7978a63144a2c046958dbd03be154c7b78b1d14ba2c1c6018c53190e3ea47ac8c1918f22bd43248fc318363f247c74f59931e3d627b7cc7915ea3f0c7b78bd11f26306c7ce8f8e9f2729745838c0318a6321c63c8af51f863ea460c8f9304923e627b7cfc31f523dbc531898f17693dbe7b78c189ee73f0c75b8e091ee527164f68b6b0d2a240c3dd8d451cda39ac6a9898716962d6c4e28a410ae6375473889cb10a939ee7e18e7b160d2c9e25d89ed1cda2c0c0e18c8a9cf733047b68fab16c23f125c0c61119e12e1e3a08d789c132abc5a38dbf18ae3f0c7d48a5d14c63dd46138c4d160e2a5c54c8c1b144e30645298a8b1c122f442b687f30d6e3ef476e8d3118f202646608da30cc225746068e1319c230442428da71b4a1c1c3d187e1072a2c2414d8e8f1afe2e2c59f8b8717022df45ec847315da39ec5938d2516022c2c6958dbd03be154c79f8f43186a314c5ad81ab1cae3e547218df29c13306c4f68a0d14ba2d1c6df8b07180638243868e0a9c133f0c7d48a2718322a2c5298c1b13da))))) (q (q (q (ReplayFast.packedGroup 6 0x27066298a449c5b298452f8ef512d929165228c0295a3042c5944af995ea31e26bcc6f9025e34f24ebcbf5004a33b25a2c46f07fe36e276fccad1dbe2c5a748cb451d213e266018edf9dbe39527c6cb7f03ea35d26c3c179189130665098a191bad3ce60bc8bf89a032e6c6804d079cce2b5e3388e689deb3bd46164d159dea345276acc291d953ad675a89a51da937d66fa8f8b197e2b5c59983a718ca37d45838c031a0e321c6298cbb0aa6393c0ef4b47968e2ab45548f389e6f2d1c5568aa902223cda683cfc3197e2b5c59983a718ca37d46838e4f03be154c65d8c531cae36ec60c843719dd37d66fa8fc30c9637d46c38c531f863e3460c8dbb1ca61f647844d879f862c1c6018e57190e36ec27d8c189beb3e345838df51b0e306c6fa8fa91832263c7c48b471b7e2c1c6018aaf13ae34c46bc8df513ae34c47d48c191f862be47d58ad1160e300c5468f43190e27047164ad19982127c75b4af99f5230645838c0318a6321c7e184371d6d35e66bc8f2f131a315c7d58c891efa28340b7842115f22b447e184371d6d2b466438ad10e823f0c5de8e2d1736245c7648b1f170d35e67e18b071806314c64384371d6d38b668b8cb7184a31640f78e2c93af37d47d48c19160e275c6014df59f863e345838df51af2306c6fa89e3131e32fc56b8c7915ea3dac5578aa11f122c1c6018f451bea3f0c7b98c531f4e09245568aa91dde32d46254fa79dc6127c7844f459e8a3f0c5838c031f4e32fc56b8b33074e31947c88cbb1e12154c0ef8dbd18c21d045578f6b197e31e47e38fc3177a318c6bf854319022ecc5c34f91951a31947e18b071806341c6138c531cae321c6dd843719de077c63089c11f2231d27d3cee3093e1bfc6438f0918a53d165788d0f141a342c0b78aef1dc60b847a28c8718a63e9c7844d799be6395c7298c53086e3c227d3c7bb1206306c7818d53058605dc5a48e689beb32fc56b8b33074e319463c8af512063dac68b8aaf15423e2460d8fc3177a3e344a58c191b7637d472b8e5318a626f465d855316fa077c6de8fa7197e3dac60c8dbb1cae314c65d855303be36f46958c7915ea0d3c56b8b33074e2abc5508fc3177a3d1c5468d7907ba073c7718cbd1f8e16647848d8f150a29dc6d9852b03da30e46048c110a862a6c6908d7f181e0e544078bd905c239445fc8aef0bca2d8c0bc8f049af330646dd8e5718a63e347298fc31af230646dd8e5718a63c2460c8dbb1cae314c65d855303be3d1c6de8f8d1296394c4d189a11a2e29245d98faf151a2df47e18bbd17363ef47378c1e9af33b8c14f8f089f4f31847d38c191b76395c6298fc31af23b8c14f8f089f4f2bc468789e51a162bbc7718fbf05c22e7c7848f031f4e39a460a8d7f16b62d7c53e85431a323164653824b122e397a5ddc50b122e324a6bcccbf1ed630646dd8e5718a632ec2a981df1b7a31e47e18bbd155e2a5c54a87411f8e3c246318d7f0a8632045d98d7898c72abc7b58cbf18f23f1c5468ad716660e9c14d8fa716122ff4137802518c62bba775c5d91e65363e5578f6b197e31e47e38b7d15ae2ccc1d38fc3177a307c2cc8d8f05363e9c5848bfd101e00946908aef18220b847754f899f1a2c1c7c48fc31f1a252c5838bbb1c5636dc65f8ad716660e9c6328fc31f1a30646dd8e571ca6314c65d855303be318447e8ee3053e2baa5ddcbbb17a23d1c5578f6b197e31e460d8af11a163b8c6878aef13ca283456b8b33074e319457a87bb15422c1c60182e115d23d146438c531976154c0ef8dbd18c224d465e86831aa63c0c7844ae997a23d1c5578f6b197e31e460d8af11a163b8c4f28a0d15ae2ccc1d38c6515ea1eec5508c191b76395c6298cbb0aa6077c6de8c61126a3c2465e8f031efd2eee6fa8df31832395c7298c53086e3c227c4cfa91832361c60d898f17a22d1c6df8b0718062abc7c48d3117763f0c21b8eb69777321c6298f2f131a315c7d58f7d08422eec6298fab1f8623f4660849f1d6d2eee6448a0d15f2345c5688c53155e2d1c6df8f2f18ae3df43dd8fab1836278c5e8881f126a29c43418c4517662f845dd8c5915122e6c7c04d879be6395c7298f4318a52b465688cc09c5b0b6c1014f89960e300c4ebc9d7190e314c65b8c251f113d1659983a718ca2ecc7e18437173e2ef46838c2719de3c240ef8c5318c2395c6dd8ec91f221ddc63a8ca715123d126dbccbf15ae2ccc1d38c651f862c1c6018db7197e2b5c59983a718ca3f0c68386ff086e3b8c7168cee9b6f321c6298cbb1e12154c24f81df1dc623f46304e2d91fa3e7a715cf8d12962c1c7158d1717a23f0c7c6894b149238b472b8e5318a626844d18cbb1e12154c14f843703be3b8c6de86931f7a316423783ff1b6d38b67e18b07180636ec60c89d7190e314c7848e2d17a22ab45548eef196a312a716c49f1dc538ae6fa8df31832275c7294f778e52316e5078e8a95372a6c54a80e703ea316a7b9cb071806395c6438dbb1342268c7c48c189f7b32fc56b8b33074e32f46958fc3053e3b8c60d89e1137a31e457a86e712062abc7b58aa117363ef45cd8b7d197e2b5c59983a7155e3dac63c8fc7151a3f0c5de8a9b152a28a4584826f1ee628445148b9b151a32fc63c8f6b1f862ef455784011eee009457781c505c22ecc77c8e5a9ee7303c07381f51ee6) (q (ReplayFast.packedGroup 6 0x317c63b8c2b0faa2f841bb8b211a52074465a8c4b188e272465f8af9130a39c46ea8c53141e2ed2623cc47140a2de46ea8c0f12ea36f47768972988f2aa45568cbf15f204f465a8c4b1642272469283a718ca29a41018c4707fe283c6554e1b9dc63aec5798c1a945f3e645578f6b197e31e46378ed515dd2c8e4f38b5f13922abc7b58cbf18f22a8457c8b6b17f22c347a88be1164628bc5168e1a9647279c65f8af912062d7c734813d1a52027c60d4e1b988e26264c489851ba9311e65f8af9139229a409e8b21155a2aa410189791d1632d46254f5195263c441378c5f1b5d3b5665f8af9027a2d7c4f38ed51a52240c5568aa91836027c65a8e69189600940bc8d109f332a4c65f8c7918de2ecc5838aaf155a2aa468b8f991e26395c7d28ee31be63d447888c431c6a317c3308013191e2e1c6238c2b1b5e2b041378e1a9ea32e7c1708a931f862ef46218f51002531be6138c6f16462ecc5838eb715d63e2467781df18363f0c5de8a9314a625a40098c8f1dde3dac65f8cbb18a631e469283a718ca2abc59989df1f862ef4529896900262cc465f8cbb18a6395c6dd89cb1ce22be409e8d25074e31946138c4d160e29245ae8cf7186a37cc5cc8ec90bda3c52599caef1666393a637cf0918e93d3655087090d5a3d32777cd25074e319454b8a9517c23bac7774f15968a3182599c9df197e2be409e8aad15522d9c76a8b21196a25cc6258fcb941e3f2a788cfc3177a06d452989689647309c5918a8b1a4a0e9c6328b0714922bac65d8c531f12395c73889cb19de36ec5a281df18c2294c7724b239e1231d27d4cfa91a620ffc2378b2312e62c046298d2b1b7a077c2a98cba98873f0c5de8a5312d13b965d98fc3177a2a5c5568a95155225a46788013191e38a469d84771b352bf669283a718ca309c5568aa915fa2ab45548ee502223ccc7964afd9a6231840ef85531976387c63a4f13984e31d468b8f091ebb3f0c7ce8b069f672ab45548fb2976b32ec2a98bb503bd2b9e4098c3918ce150c5738cfc9e0f2eac5608f069dab2ab455482c91e653bae5568aa91dd525ce73889cb0405298e53189f912e63c3c7ae8ed49633298c4b98ed51e3e2c6457a4cc594c63b52596cb2d1a592ad65318ab512e6157463c8f0f198a3c4c57e89dd15ea06546218b751d161ca45778aa114362fe40888af10e1232d447785170bb22f847888a7f16663c5463785eb1bba141c5598b9d150230f458d8007189a3b346114ab39e122aca576ca6315d93c7653185f518de3c747254dbf94c62bf258ecb1d1a5932266448dbe9d4f3a9c6df4ce799ce394a68bcd1718b12b665318ad89b93298c6e44dcd94c637326e5ca631b95386e5318e1a9be3298c6f84b0b94c62c2a79fca6312e5315e62b8dbe9603298c5804d2594c62cca4e5cb0713422912738cb0713462912772cee507ce2bc2704c4e307952ed65318b33074e31947274f999a2e2c1c7e18c27155e31d462c8f2d1e5e3c247e38ee31f3b0a7c5224fb9941a3ee27c7cdbf155e2be47738cbf18ae3adc7be8c531f4929be7c78a6e9f27298c59983a718ca306c6858e4e9f9328346a44ebd943a288475e4f5994c62ccc1d38c651836343c7274f8f9f862c1c0758a449f4b3f0c58387d9148929a64ca89971bad27065838fc302aa03ac78489c09e5b345c5838c03184e31d462c8a691e593d866738a5d160e3d0c65b8c251ca63d846f94e2392b2388a4b8cca712e13ac65058eb09f972dc4164835d1d1539e64ef8b5c9ec72eb455f8f06971b1c842bc8cfc9f6f25e47794e7b96f228243d68d7382223a2a68dc65d1de536965cd8e5a9b4715d41d18d48956f26cc55b8d669967065462d4f6d89862e7c6b34a7382aa29ca779ca0916e23bca7bfc7f31efd289e4ef82c916b936ce5608db292e319a46b34d1599ae34524b5cc0315d2313472a4ed592e631e42ae4c559c962aac65a4b2f948e30bc4b68ef5195a3e2263dc9f9168e30545354dbf9a5a36fc5358c7b1999339e68b8ce69a5b34b46958dbd165e315476a496f92de25ac4b88e589b1f291c6178d8e9c9339241b24eff93f23bfa7abc9a31d873b0c5224ae9984631ac6774db7900632d2715ce4b182a157422e8af0982b338c7258e6f954a32d260fc6831d353de65088f789eeb272409e8a0d1eea3ef66ea81d11a51361e25d89d719da2b346c34faf99da2dcc5fa89d708023102786cb5b1e192c7e3848cd896072d8c5818e6d004a333a774c5af1dd132c65cd8cb095af2d6c56b4b1398462c4a614cc29162d3b862008ee09a5f26f46974c2998523952535ca6b1a5636f45238c2f12da2c7c77a4f05942228c41e54d21941e375254dc9091a5129de4ef8b5f0fde399a7bfca0d13ca3dfa6c7cef512d93c9e50686b71e4d318e77a896c9bb7376c7c8c5eb188137160098c0d182e30dc0bd8dc49ddf34ec6304e9b941a15b46a94e5d97362e0c61e8c5d172639746c087631d353e9e1918507199d37160158dc49ee721746a249e393c61fbc616c4371ccd2c7e6568f8894db32b47c44a5b95f2240c5fc8f0315e53a8621b8f2896bb2d747504fb59446287c7da4ea190f234a256bc38115ae3a826c4ca5b1b1129ae2fa83a718ca3d145808a6b14da25b477a8b1f18d6154a77acef512e230b27a2cea518a632ec6358552963f298c58089a51976) (ReplayFast.packedGroup 6 0x32ec78485531f723e7a685cd0b1dc534865a18d20986329746188df514a639c46298cb7197e32ec2a981df1a4a0e9c6328e4f1f2639c46298f2f196e32fc65d855303be34941d38c651c9e306c6fa8dbd155e31e45508c571efa1b9c210898b130e26147cd8bd10dc6151c7d08ee29f3739c46298f2f196e32ec2a981df1a4a0e9c6328e4f186237d45298dbd155e315c7be8421131626147e18bbd155a2aa47cd8cbd170231840e78cd29f272bc47a38f9318c23b8c0668b809f4332f47d08b0d1af22fe2669ccb51896283c0ca855a970331bc5478fc3177a2e02618cdf514a631bc5478e7118a63cbc65b8cbf1976154c0ef8c791a4a0e9c6328fc3177a2abc54b8a9518622bbc6698c610c223d6457884170a1634ee4b48c071a75334e7388c531976154c0ef8d25074e31947278e7118a632dc65f8f2f18f22abc6188aef1f66315c7be8aad15522cdc65a8c4a966f2dc46594bbb98de2e6c5478417177530c669283a718ca39c46298cb71976154c0ef8df5186231845298b3719a63d1c7e18bbd0a8e3e6a669ce7118a62c1c65b89a319ce334c6f98d3f1ce2314c65b8cbf1bea30c459b8d25074e3cbc65d855303be36f465e8c6518c2073c6958aaf18f22a8462b8f7d0dce10844c58987130a19f43b98f6e9a7f27047714f6f981e39447b7821f161a34fc4538bf8986331bc5ce8a8f1ce2314c65b8cbf1976154c0ef86110fd211cc6498ee3082e3e4c5784b379ce2314c65d855303be34941d38c651c9d334e6fa8e7118a63cbc65b8cbf1976154c0ef8dbd155e315c7be8c6f1a4a0e9c6328aad15521da42f68b7d025a31846078cd318de2e746fa8a53151e39c46298f2f1976154c0ef8aaf18ae3df4210898b130a34941d38c651f862ef40e28e5b0cd6305c747801317b625a47278bd1111620fa669caf11cf632d46254f699d7e32ec5808f6898df31bc52e8df495fb29746fa4eab94ba37d27dccaaf1ed632fc63c8aa11e063ee2637cd25074e309c5578c6f17a23aac7b58cbf15f231e43dd8aa118362bf4066841707663b8c5788cd31a163e4c59b81df197a154c3418cbb1862387c63a4afd95fa34941d38c65184e29246558e4f03be154c65d8c5318ea395c73889cb16892bf65568aa91d562bf45078cb518952bf67558c6f197e2bf457886e31dc6306c6b589df1e2535ae7558aad155235ac69283a718ca309c5248fa91d5632fc57e8af1160e3e2460f8d25074e31947a78eab18de1b8c7718d111dd63c4a688c19516863aac65f8af9184e292462d8b4f16a22dd44c48d1114b63aac65f8af9032a31bc3718ee30842034460f8bd11f8621cc3c683cb1a9626444c189731e12314a52dca5b1d5631bc3718ee30a8e306c65f8af917a234941d38cbd0df204bc78988970dce04f469481d10d7a37546aa8d3d1282165c6ad4a5b9b7a077c2a98cbb18a631d472b89cb14b53d3e63081df19dd3ea66558e4f03be154c65d8c5318ea395c73889cb168935ae65a8c4a968b36ec5a24afd98362abc7558f6b197e31e45508af90f7631bc5e88d25074e2ab45548be513ca2bf46b58eab155a2aa45048cb5189535ae6228d5119321a0c6698bf9196a3b8c5868c4b041628b465e8c9719662cda52dcdbb16893aae75b8c1f98de309c60f8f5d1d5631d452d8d6b082e3ea26b5cc6f183e3d746138eab18ea279c5af8fc3160e2abc6b58c6f183e3d746138eab18ea296c0668fa89ad733045a38af918f22bc44818aa11e0639a44de8a4494b732fc7718a5b0dc62bc2755cf5d17a23aac65f8ee319761b8c066820b0aa6306c57881df13c235aa60fcc6f1a4a0e9c6328aaf18a6345c7978b5f13ce315c7be813d1206307c65f8a5b19762bc42a986e3082e077c60d8ee318c23d3c7758f98983f2abc7978c571efa1eec4f38fab131a3ea40668417076633046448a7118363e2c3868c1e9f3339a404f8d2898df31bc7cc8f2d1ec2294c7728c6f1f323cb45d98fa91f862ef454989690026323c54b8aad152a2aa47a48cf11a762f6440d892317c22bb47c58f9b14e23b446298f5d19822be47118cb516393d867d28f6118a53e965838e571f4a37ca768cfc3155e2ab47978fab18ae2cb47be867108e2145444b8ed11ab61f445854ee59f3231bc5d98fc3177a2c1c5578ee519122bc4773898d18a6395c7ae8fa51be633046968b870e8210246068e29151633c2714ca7d188534b67d48f2c9d573aac5808d2b1b7a077c2a98cba9dcb3e647968fa9151631bc7cc8f2d13ce2d7c5b58bb3160e2a5c5568a9515523b944c98d2d18a6395c7d28c431be6004c7148c8f19d634ec2f68d9a9a5b3e2c60d8aaf155a2aa47978fab18ae3df47ba8d2c9f3331bc69283a718ca3f0c5de8c27160e2abc7b58cbf15f231e43dd8aa11f322bc44f68f0314b631d468b8f131976395c7d28ee30aa637cc0ef8dbd1836393c5458f7f1f7232f45e08c6094b732fc7b58aaf18f22a8478189ed15f21eec481813d16be39a470f8d2914b62c345058d49119a306a70fcaad1552387a52dc9ed15f2240c7818e690f762fe452d8a411f92302a7ccccbf18f23dac6378aaf1f3228bc7a68ed515dd28be6378f9916be32fc57c890318f23dac5d98aaf145e2c8c70d8f6b197e31e45578b2314362ff45608bab13ce2d7c4e48a9315f204f45b58d25074e2ab45548c1b1e22))) (q (q (ReplayFast.packedGroup 6 0xd346538c1719223a3c7098c111c2e1ddc19c80131e223574764899d1b3e3abc468843f054e0c7c7318d63150e01f41db84a5161237b41818d329b4b32dc5d08c6f16a61da45448c1b17063f0c5de8b151b4a3b742b8895d150e056c76c4e518dc62c3c78888b310862b625a9cb531ca2314c5968b071e1139465a98a6f1ca12c1e7e18b07053e0554797cce71be52d4e5a98f2f1ed62a5a5a9cb530dc631bc5448bb31e22317c7e08b07155a3ad45d98aaf18ae3df41a78283160e3e243718c3118de34941d38c651f86243c1c581d7139632fc63c86e31f1631bc5448d25074e3f0c5de8aaf1e1232ec2a981df1b7a3e142e88da11a0630342a18f8f0a1607146848aef1f6614946d48d8517b600ec6934f858dc63e146378a891f862ef45578cb712d219846818c0d1c2e150c7c78a9f17c207145fe8f4b15dd272e62989cb1f4a310c66a8cef0a163e7a621cc6f15122abc6218f111ea2303462f8dcb158230aa556cdf31cae314c5578eb5197e31e462b8f7d1f1631bc5568aa917c2142c0e28d0915de2cdc65a8c4a9f833e3c6068fc0984b37cc4d08ce794ba339a75acbb30dc631bc5448c311f862ef475b8fa518a63ad465b8c2512d233546068d310a163e3a75acb071d6a2c046958dbd03be154c65d4fc198de2a2460d8fc3177a3f02532ca89172a29927c7cc6f15122abc16b8c2b1b5e2b041378dca9f0b31bc5448fc3177a3e127becb071efa3e3c7e24a9f9f862ef45668a9e9f172bf47c58cbf1a4a0e9c6328e4f03be154c65d8c53160e3e245a38af115aa1b8c7718f5d19dd2b5669283a718ca393c0ef85531976314c5838f8915aa3e946774ad59f1632fc7b58d25074e319472781df0aa632ec6298b071f122d1c5788c79183631bc7e18bbd155e2e6c5878fc719de3d747714d099a4a0e9c6328c611a1139465968ee3152d3eee2008fba965b2ab45964fb39a4a0e9c6328f2f197e32ec2a981df18c231e45578aef1f662d8c6de8d2b18ae3df41a78e5100422b547a58b0c95ab2abc7978c571efa0d3c69283a718ca32fc63c8cbb15422bbc2a98bf903be05e46de8c611a563ecc56a4f4b804a3d2a596cb2d1dc63eaa4c6cf2f168e2abc5788c89197e2632693cd27181d2d1e5a38f471ed63e2a5a3cafd1e8e2d1c52e8d22968f2d1c7978c531ed62a62691cf471ed6348c6988bc1141a3cbc6298ee715f21eec3738b0718063f0c64389bb137e309c1058c1b14e227943418d5500523112613cfc3160e300c7978c53190e26e44de8cb71ed628945808d2b1b7a077c2a98ee715f2180450a8c6f184e31347638cf9177e092c6fa4ec7960e3cbc6298f6b1a4634c44e58e57186233546f94df595fe30d2691cc6f151e3cbc6298f6b1f862ef40668cb71d6e348c7d24bc198de2a3c7a38f2f18a63dac7e18bbd17a215b435b87f318f634c45388bc11f4a3ada54bcc531f4a3ada7a3cf47197e2abc62b8be518363e2c4f28a0d152e37d42b68a9918a63df43dd8d511d8e3ada6faca971e8e32fc7c58a0d183629746fa89ad155e315c5838c031f86330471a8bd11f62082c06687bb0b6622b40408a711a623df47068df91bfe1a0c6298c87137626fc6aa883313f625cc0ca89911d3a0f2c5ba8b791ce538d67a38cc1176638d254ccf5d1d6d38d654b8f47197e3e2c5068c1b13ca31bc52e8df5151e32dc5578c5717ca3f0c5de8aad155225a4788866112ba004c6488e351c2630445988a991d6e327c54b8c6f14ba37d45478cb71e8e32fc5578c571f862ef46918b811f4a2f641ce847318a63da45764c9f9a621adc62287bb1efa314c7d28da519f23b0464f4f699ed23df45b18b7301ea0d3c6c94a9798de29746fa8a8f196e3d1c65f8fc3177a2a5c54a8be1189e34c43088d3b1e8e32fc60d8a5d1bea313c6988eb718de18445f08f8b151e2abc62b89c11eba1c347a18c5317363df464987bb07663dfc5384d3b9982033469d4f4394ba2c1c5378df318a63d0c6734f47983634941d38c651e8e342c7c08a5d1bea3d1c6378b071f1231e469283a718ca3f0c5de8aaf1c9e077c2a98cbb18a63c0c5778b9d18663f0c5838f471a4a0e9c6328e4f03be154c65d8c5314ba37d465b8c6f15123e2457c8903177a340c6538edd1f2a33ba619c77719de3e943b48c329f033b8c7c08e4f03bd3e065838f890aa632ec6298f5d19dd3c0e7e18b071e8e34941d38c651c9e077c2a98cbb18a629144de89e5155e31e45508f891e0633ba537ca6f160d342e7c58f4793ca2abc63c8aa11f862c1c7a38d0b1f56314c7c08aef148a26f475b8f0395f2240c7818f3796c639a27c0cafd1e8e342c7d58c5318de2a247c08d310d6e3d1c6858c6f15123eac6298afd1f0234c450689e51d6e2abc63c8aa115f21eec7818f5d1e6e35427c0cc6f173a1fa43088f810bda3e9475b4f4795fa3d1c65b8c6f151231e47e18bbd155e03345c08d2308e62bbc6878fab18a63e9475b4f4793ca31bc5578c7915422c1c7c48af90f76240c5f28d25074e3f0c5de8f471e063dfc7cd8a0d13ca343c5b18d311cd21adc46789869f372bbc7cd8e711f72314c64b8eab1f4a2cd465e4f9b98de3f0c5de8fab14e2314c7558fa5166b082c1708b34930f05dc6224f479d6e33bc7a381de9f27245c6d24cb794ba294c6fa4f479a4a0e9c6328f4718c139c669283a718ca) (ReplayFast.packedGroup 6 0x19246748c569b7f287c7d38dbe9e6b3cd45354a23955231aa50fc649143e288c5fd8acf15a628fa7d3c649196a3cfc5fd8acf15a63bfa5e6cc8915fa2fec79f4da78ca605b45e68da694572aa46568f891b1d28865108a2b1c832bd466c8e4c9c1f29146f74c3f948a37ba7b3cf671835333e5328c349ecf29ac554813d15ea3d9c25d8ce91c9a333c61f874d155e33b47538cc5074e31946358553197626b47078cf51d8639046458c891bc230944148fa71c962fac5158cd917563894535813d15ea33a47268ccf145633647208c8b19122b0461288291d4e3e9c7258beb097630fc3a68aaf19da2eac274829b1d2938966b382e11f3939067208a6b13c2333c07f8c3f0e9a39ac5798b6116ae04f457a8ce91c9a28ac66c84bb155e33b45d58c250102389414f89bf1c9608c466883a31bc62f9c5818be11a9228246ec4cd199120a6c7aa4e41935a383a581cd690cd237465548a829eab2aa41188bab15ea3a9c66283a718ca31ac2a98cbb1bc23e7457d82e11ea9333e5548a6b027a2bd46748ea7198a0e9c6328c6b0aa632ec6128e4d187e1d344148c49199e374460d8b031c8228c47868cd1027a2bd46748ea71052333c7208a351462306c4f08e4d187e1d3409d8b6b164e2aa45358c1b187e1d3409e8af519d23a9c4148ccf1c8228c47868a3514663d9c6e88cc5074e3194635855319762c0c4f08e4d1892314c72b8c25010238943f78c1d1c962b4455482ab18d6154c67482e1179e2f846a88c791bb221b47468b130f42393c6564ad19be637ba593ce0f136a26dc7358b2716962b42668cc890e1237844d68e0f1d720a7c7ce8e4b05c22f3e6f7898d9552300c72a8c4d186a041c67e8a830cd1390660d89e1027a2bd46748ea71052333c7268c3f0e9a39044d68e0f0fde26c44c68aa914d626b4707813d15ea33a47538cc5074e3194635855319763d9c6e88b031d8639346248c250e1237845e7829f086e392c7ce82e119a209bc63c851719fa19a46538c39150236bc63a86e3197d2f3e4d68aa914d604f457a8c25105233a47538e0f187e1d3460d8eb91f4e392c4f087ef1cce2c0c7268c491ba233141d38c6518d6154c65d8f2505c231e45548de10e122bd47538cc5074e3194635855319d2393425d851719fa19a46538bcf163526366448c8b1416377a65fce551d27300c68a4f9d98a6395c6f98dee9e4b314c72b8cf29bc32bd41f58c7893a72a346d649b1969e28b47344b039836278409e8af519d23a9c4148ccf1c9a30fc3a684bb1c4a04ec5b58d8719da3c345b18b6f16063a6473489bd1c1e26c44da8b5513a63782707caa9027a2bd47538cc5074e319463585531976314c5a388291ec6383a761cb9f173a2c5c63a8e549ba326b4554813d168e2bd47538cc5074e319461f874d1c82306c67a8dd11d8625ba7b1c9a11ec53d9e6f78aa914d604f457a8ce91d4e33141d38c6518d6154c65d8c5316be279c6128e4d1ece2aa409e8af51d4e33141d38c6518d6154c65d8c531e493d9e7258f9d1ecd3a3e1188bab173e0b8455b4cb795ea2a9463c4f25987e1d3472b8a451e4a2aa409e8af515061ddc5af89e719d2393461f874d177a26f43ec8e6919e6361c5cf82e117663b22792ca7718352d1e5548af51d4e33141d38c651eae335a7b1ca4512dd33a653589f91e4730947918c789d6f23f475b4e4d9c9a315a572cacd159e312462b4e4d955631e24cbca1f1e622bd46624e3d93e227dc2514eff94c6287c5118a3e9f873f0c5558ee11dfe27e45778ebf19893b865358aab154a312c6df8bfb1849362667e8d6708a22e2c6c44b119a2a3bd416d81ef162133964d28ce4961f306c5cd8b0e97e72f945f94a1d943a287c7704c9993ca2f9464c4f7796e206547bb4ad793c22b5a547cb9b151e38f26dccbff1b7138b64d48e2c9d33265c74c4e9194b23a425e6ca5117992f4e4fa8a1717a52bc67e18af11c9931e67e18c791c992bf6578855c984b31e42ae4bcf99762f3a573c2ab15cd3c1e3568f069edb2eb47b64d01951e34027d6c9e51f593d061b88f4095032a245404f0d93c23c3257dc6ad15f533ce6798c2512dd396666b8e589bdf335c7164eb7955217b43848ad31d6e29fc55f826f1b5e14ac4098def18ce2bf275bcaa9173e17b43848ad31d6e2b946748a8d1ec52bf628b8cfc95cb1c240f681991b622b9467e4eb78e1223bc28b8db1187633f25a9c5d91965339e6738dba98df2b9c6d74e6f9e7e39bc6df4f3394d62a9c5558f329e1f3cfc2ae8f0f17fa31e24cecb9b151226742808c1a933b2c543358ca70eee26745548a4d14ae37aa4cecb7d133932c65f28cb09f873334535ca6b15532aa47e18bbd18de2e0c60d8a8916a63adc57e8b471e4a140418f8cff174232dc5be866b1d263a3a792cc6f1d6e2bf43b48b531512306c5c18fc3177a2aa45d08cb716fa367c6808f2512ba15c47494b47968e2d4c5788cbf131a314c54c8cc09d270a6c7498a869d6f2d1c5a98af1197e26346298fa51d6d2d4e5a98afc9ca3142c7c94aaf96c605e45794b5398de2d4c3b48b9b1512306c7e18bbd155e39446378b530ed22a2460d8fc3177a32dc5be8da50cd630f460b8a5d181237a474782d7002607147e78ca11b3e2a741538ac11b5929765a98b7d196e29745d08c6f0ed22eec5cd8a8918362e0c7e18bbd0cd6)) (q (ReplayFast.packedGroup 6 0x3c345dd8401181e19f45e749b19c0226c43f78c3e94d72fd45358b611c4233ca5f7ccd1074e319463585531976314c72b8a3e992332846ed8e2195a238840034edd977628347b589e115ea33a466883a718ca31ac2a98cbb18a6395c6dd8e4d168e12ec76e8c911dba2eec50689e115ea33a466883a718ca31ac2a98cbb1c9a12ec5f78a2101fe0e8c63f8d4919da2f846f48bab1d5e38925f7c9791ed63a9c57a8ce91c0a3b745f784bb15ea33a47268e8d19da376c6f48be11d4e38146248bbb141a33441d38c6518d6154c65d8cb718f2280428b8e01080238945ce8a81194e19a46b48cfd175e11cc77e4c9194562fec6de8c611b7232447128b4b177628347b589e115ea33a47538e8d164e368c65b8e0516ea38043d08bee96972d2c6768b0f98de3b62648cf671eab2d7c6f48b2098df33441d38af519d239345dd84bb16b22ebc5d58c0f17ea10047004eaf99a20e9c6328ed918c228ca76ccb9d1bb611cc6b38e21000d2fbe5dd8a0d1ed632dc5ba8e969ed733441d38c6515ea30944568f6b17de322476e8ed915ea33a47268bef1912322c66883a718ca31ac2a98cbb18a6120c60e8c3e9db3392c6ed8ed91d5e31845154ed989062bd46748e4d17de32246458f6b19a20e9c6328c6b0aa632ec6298e57184a3b6467a8c1d1c9628fc5688dd10cd13b6666883a718ca31ac2a98cbb18a630fa6edcaf519d23934155823119b12b4657a8ad118f12fbe7b58b1f1bc233441d38c6518d6154c65d8c5317de1fbc61f4bef97de2d7c24189e115ea33a46128e4d14de39a47b28e4b1bb633d47488c7915a237443344ddb99a20e9c6328c6b0aa632ec6298c3e9ed733441d38c6518d6154c65d8c530906278453787ef187d2cb657a8ce91c9a3c1c6158ae719b12fbe66883a718ca31ac2a98cbb18a6120c5f78cf5187d2fbe66883a718ca31ac2a98cbb18a62fbc3f78c3e97df2fbc5968af5184a3dac6ed8e4b125e120c4f08cd1074e319463585531976314c7338a6f16ae383c794c2e11776263c57a8ce91c9a3ca45e88ed905c22a3413788df18dd3b6666c8a8d1e0d2fbe66883a718ca31ac2a98cbb18a6395c51f4b2d95ea30947b58ddb1c962cb466883a718ca31ac2a98cbb090627845f787ef1cce29bc5ab8ed91f3926361fd8d149db3237c1708af519d233441d38c6518d6154c7268ed91a2a263466c829b1ea93b661708af519d2393454986e31db232425f7ccd1074e319463585531976314c5228bef1d9e345463a86e30b0e2c3a6edcaf519d233441d38c6518d6154c65d8c53135a3d8c24189e11c9a2eec5a38ea71eca30747368e6b13562d3c07f8dda9ed7120c57a8ce919a20e9c6328c6b0aa632ec6298c251c9a3dac4d68cc115ea14a424189e117be347c3f78a6f160e31e27b5ce4b1eca30747074a6f95ea33a472684bb19da361c79b4b2d95ea120c56b8ce91c9a3c346c38b2d18f22c1e57a8cd1074e31946358553197630947258f9d15a237443344b2d890633441d38c6518d6154c65d8c5319ea383a568c2e115ea33a47268e8f15a233f2731caf519d233441d38c6518d6154c65d8c531c9a33cc7128c791cc633441d38c6518d6154c65d8c5319e60b847128de10a2e33f459686689cc733645608e8f0cd230e47314b2d994e351a76cc2e11bc22bd454986e315ce36bc4778c789dbb278457a8ce91c9a2eec35b8a3519162c9a6a3cb9d150134ce57a8bbb09c612ec6748e4d1a662b945fa8b6f1422385c6a38cb69a67306c584ccb7177606545b88e17141e3a5c2418aaf1f49358e61e82d71cc5368e4f28da29cc70954548840b1b5937165078dc49f4b33441d38c6515d23e92748ccd1074e319463585531976314c6794bb197621f5474a4dc596e2065474b4a6b95ea33a45728bbb141a2fcc66883a718ca2c6c5748c4c9d5f2bd47574bf381fe2fca62acc5514d52aa65548dc49eaf2aa47ab4b2f95522cba60acc1514d538ae7158a6a92d72aa44b54ae995522ba2536caa914d93d165548f449dbf2aa476f4a679552299a78ccaa91e312a0e5548a8299c7338c5354c0195523002725ce4b14d531ae5548c6a9c632aa47184ab195522ac2625cc4b14d52dee5548b7a97e32aa45f84deb955237aa72ecaa913ee27c47568c00995b2aa46564b9397062e4c52c8e5c9f4b31347d24ded9d2237b2757c57918f1357657a86c318f131fe57a8ce91c9a322c5b18e8d1cd231fc6a44f118fc6355a5aacb551ae2236c74c4b1f95ea33a458f8e4c9c2f1ca465b4e1384623d6a648cf0719b12eee66883a718ca393c5194a9d897e3522650caf510da31e2610ca81184236b27e7cc3d1b8d3a364028cb693b327647464de988ba32da52ecaa919a20e9c6328c6b0aa632ec6298e571b762d1c16d81ef1b7136964bc8db89bb32aa46ec4fa59caa2a666018dee99832aa466883a718ca31ac2a98cbb18a610dc7074e219552297c5308e2096972bd40bd8c7895a3145c66c4c1d853e3ae2519caa9148e30bc5368c62964f35445048cb6946b044465b4dd994c2297c7104b1f8d5a2c7a581c2c91e6539be5558af098db31b47374f239e4629aa636ca6b143e3c8a65bca6b15ea32dc6128c4a944b2aa451289f9197639bc6364cd195ea3a9c6624e2598ea39546018dee99e7395c6794a3f9be637ba5fdc9a11c1d31b6636855298af) (ReplayFast.packedGroup 6 0x17ac3b78e0519ca2c245dc4d5d95ea33a47268edd1eca3d8c5378f6b17763a9c6ae8af5145636f466883a71dba33a47268f651ec629bc7138b471ed63a9c4d68e031f5e303c5bf8c6518d6154c65d8c531cae36ec6dc82cf053e024c3a68e3f026a12ec6768b0917723bea774ccf3032202147748ce515ca38143b78eda9abf2bd46748e4d17763a9c6ae4e399c4e024c3a68e3915ea33a45dd8b39010a357c67289c30ede35626aecae51db638125dccb551dd231845ec8e251772357448b8a911736304c6c04faf853e024c25d8af519d239346768f65177611c47d787e31df62b9276ec9ad15ea30947258f6b1ec633a466883a718ca31ac2a98cbb1c9a2d1c7538e031dba2fac6c38c8b19123adc5a38f6319a20e9c6328c6b0aa632ec6298e571b76398c6f08a5d15a237443344a5d99a20e9c6328c6b0aa632ec39e8c531cae28fa731cdb90cf2398c7b18a5c9d6f3adc6a18bef192e02d47ce4bef9a862bd46748e4d1b0e322c6448eb71bc22fac25d8bef1776350c57a8ce91c9a361c6458c891d6e37845f58cd1074e319463585531976314c72b8a29142228c466c8edf11c637cc68a86e307f62b9c1378dae9dbf3adc7b58cd1074e3194635855319763b7c5ce8c6f173a2eec4c88de11bf233441d38c651b7a37ec76c8e9718c22f447044c6f94da34541fd8c6e9dbf31d472a8edf162d2fbe5fa8ac117562fbc4718e9097df2fbc7b38b9d1dbd3d9e6b384e905363d6a76ecb471ec63dac7538e030fde2bd46128e4b13c233441d38c6518d6154c65d8edd1ece322458f8de11bbe324416d84371cd60bc4686873d1d863ca47924c919922377c57a8edd19122d1c7b18f6b1d4e380c6688eb7192e2cb472188e3197e26345ce8a911bc233441d38c6515ea33a47268bbb097636f463088fd161e3c1c5088bf4931b29b44c64b2d99a22d1c7b18f6b1d4e380c6488af51dba322475b8c971bbe0e9c6328c6b0aa632ec6298e57165a2e7476f8a3e965b2bd476e8c891d6e378458f8f6b19a20e9c6328c6b0aa632ec6298e5718de34546018df314da39544718dbd18c231d447e8a911659350e57a8ce91c9a361c6458c891d6e2fac3f78f6319a20e9c6328c6b0aa632ec6298e571b762d1c6dc8cf3059e33d43ec8815032204d47128d43147231246f08cd1074e319463585531976314c72b8dbb14c2297c6ec896d05ae3a8c37189b49bf737ec6fe8cd1074e2bd46748e4d177612ec5d78bab181e2fd40078b3d143932fe66883a718ca31ac2a98cbb18ea0fec65f4e4399a20e9c6328c6b0aa632ec6298e571be6263276fccd1074e319463585531976238c7124c97874e31945ec84730cfa1dcc6308c97181e2c9476f8b3b0f522d8467a87d91c8531be6f08b1f15ea33a47268a930dc63c1c63c8cd911de2b9c6d74b2d961e27745964eb79bc22c7c5688dd10cd132466ef83ff016a2fbe66883a718ca31ac2a98cbb1c4a32445f74ddf95ea3b746448b1f19a20e9c6328a2b1bbe28cc57a8a2b1b7a2d1c7b18ce919a20e9c6328c6b0aa632ec6298e571b7636e476e8c891bc22c7c7b58e4d177612ec23988fd1d6e23f42398a331bc22a347834eb799b22fd475b8a1119e631bc40a8d671c4a19a461c89b49bbf31846ef8ac11756382a6efca3315ea28ac6de8edd1912378458f8f6b1bfa33a47268bbb09762fd45088c6f1bbe359c54186689bbf28ac6de8cd1074e319463585531976314c5dd8bd905c219f46798c0f16763eea74bcde1163e2bd46b38669187236bc4778c7894672d1c7b18cd1074e319463585531976314c72b8dbb1b722e7c5ce8cf3102a3892705ca8305363a127b1ccd1074e319463585531976314c7b14f6797763d9c5078cb69ecf29bc17884bb15ea33a47268ced184a392c76e8c891ed63a9c7b3874d1c7e04d457a8ce91c9a30947258edd1912382c66883a718ca31ac2a98cbb14422c245608b55145638946308a911aba23f46158dd905ad3d9e6248e0516de3d9c6998a3319a20e9c6328c611ed62eec65b835d1d2e0b246ef4f6796c62bd476e8c8913c23d9c66883a718ca31ac2a98cbb18a6395c6dd8b47145636e46d88f6b1776385c6e28cb69b6331846d88af519d239347058d5d11fa26d46ec82d69b63389459082c9196d36be6d78a7f1b61377e47e8d5d15ea33a47268e0b19a20e9c6328c6b0aa632ec71289b51bb20b5a4daca9104de36ba5aacb631ed627847b38b6b15ea33a466883a718ca31ac2a98cbb18a6395c6dd8b47139232dc1648b7116422d54700c9771b7129be25d8af519d239346768b631ed627845dd8b471d4e29bc5578e6d0fde38147018a1116de26d47004edd9ed6278457a8ce919a20e9c6328c6b0aa632ec6298e4d17762d1c75384bb141a3b742ac8e451c4e377c4f08f6719a20e9c6328c6b0aa632ec6298e571b762d1c6508f5519423b742ac8e27177628347b589e116d633441d38c6518d6154c65d8b4113222ca471289e11ece2d7c6f48a9b1cd13d565fd8e251eaa36e26efcced14de2abc3f78e0516de377c2c68f631c0532865198dbd1942376c5dd8a0d1ed62bd46748cd1074e319463585531976314c72684bb161e318451a8a6b19a20e9c6328f6b1776283476e85591c4e278463585531976314c4d88af519d239345148cd9146636f466883a718ca31ac2a98ca11bb6)))) (q (q (ReplayFast.packedGroup 6 0x3cd24b7c255064e3cd254cca9912de2a644ff8c57165e3af45b189db144a314c4fc8cb7120629144de80f5151a312a4b7c96f151227fc62b8b2f1d7a2d8c4ed89f9144a32dc09e8bbb13fe315c5978ebd16c62dac4fc8cb7168225dc60c4bbb9742389459080a1151a312a54cc9f918da0e9c6328ae9189a2a624dec9bd1cd93bd65cf812d1acd2cbe59789771de92a6672a8a98965f3bd45a6899517422cbc4fc8c6d074e31946358553177631344bf8c349adf297c5308dea92ff27e465b8601143228544bf8d6e974328946298e571b7627e463683a718ca3962597cef5132a28946298e571b7627e463683a718ca2cbc7538ba0965f2cbc5128c531dea383c4fc8c6d074e2eec6328c6b0aa63dac7128b4d196e240c5f58cf513ce26f47af4b2f965e2bfc5cc8d6719fa2eb45eb4ba192ee39666dc8f571cb126f64de8e689ed72bfc5cc8ef5169a27fc5128c5313f232dc4818f6b174219ac6538e4516b62fac60a8e0f19ea0a7c73689ed151e312a5d0cf6b14c92a3e35687091be1389e646896c9d4f3bd45a689f9144a32dc09e8be11d4e3dac6258e2513d22c82597ca830cd12f5e3908f3495ff3bd44fc8c6d074e2bfc5eb89f905c2305402b8aff17b23bd44ca8a2518a6395c6dd8c6d074e32dc2d18a15142e2cbc5928c0f167a389c61f4b2f9b7a32b47c48d8e97af2f5c59d8c0f1b7a2cba5ebca2518a633ca57fc12d1dea26545128c5315fe2ce47078bd7165d2d6e4ff82ab04623722663ce55180637ba57fca2518a6395c6f98dee99eb27e463683a718ca25ac6f74d6f930235ba77aca2518a630fc77a8a2518a633cc5dd8c4d13f231b41d38c65196e240c5748cf5183539166538c3d1c892f5e5ec8dbd144a314c72b8dbb13f231b41d38c65196e168c50a8a17134636e4092819118c218744c18bd716493bd677a8dbd144a314c72b8dbb13f231b41d38c65196e168c1418a15142e284c57f8bd900ae0b842f6812d164a30546308c0f198e0d1461f8bfb1c4f268c2198db906b631ca57fcdef16fa297c5308b9f144a314c72b8dbb13f231b41d38c65196e1a546018f57148a39544d08aff180639546268a2518a629145cf89f918da0e9c6328c6b0aa632dc4818b411c4e2ef44b58c7716d63dac60c8b5b186a2a3c6018e55189a27e463683a718ca31ac2a98e2712d62d0465b8b6b18322d6c61a8c771ed6237c60a8bbd144a314c5228b7d17422e7c77a8dbd120628645d98db5181e2ebc60d8b931d72001c5f58f64951f302c5328eb9194e30f45f58e4495ff2fb44b68deb02ce19ac57f896b18ee3dac5478ea303c2263c21b89eb1a8a2ecc42e8f631ae92bfe6268b9f15fe31da7b1c8df18f52bfe60589f918da0e9c6328c6b0aa632dc3008a151ed62a245328aa3186a2efc38e800b15fd39163348f649c4f2df45cf8bb31aea2a0c3bb4c77944a27e463683a718ca313463a8ae9139227e465b8b6b16be3062588cb1103de0b6c5ff4d2f93f232dc3008a19142a26e46974f6593fe359c67e8bab020e372a7b9c98f0dfe3dca76ec517055633f27b5c86d12863cd26dac9f9196e0a0c50b8a13001e11c46da4ef5948e30bc6568f891dea25b2753c4c307d63cd2625c9f915e22bf45528c4a950f2bd44818cf497532e640838d689edb3db42f6812d1751293e5278a4b150d2aae5558c6998da3e9e7d38c7894a329445268c6899a3334463689f91eee3f0c6df8cb51c9a3afc79f4bbb9caa300c6f74e939caa0fec7494ce99e7e327478f8bf89d6731d46008eb29f4b15e431e8dbf18f139e665d8af5027a313463a8e79186930b65ad81cd18592bd657a8fa49ac72b046b14c21881630824eccc391d0926fe5a18a0d13ca35444df836b0f4227624dfc9e5141a0b0c6a44d4f9a9e26fc6ad4af595ea33a47268bbb1d4e27847b58edd1eca31dc1788e271c8a3dac7b18b471d4e26b47138bdf15ea33a47268edd1eca3dac5dd8ea71c0a3b7414f87ef01262f7c6768b1f1bc22bd46748e4d1eca288477d85af15822f646a68bd11bc62d1c7b58df71dba2eec28a8c7d17a233b45108bab17be2c7c6f08df917c636bc65b8813141e319c6b38a3313220d743544de39bc62f9c67e866918722a346154e059c0a31045ba8cb6935b26b47014e459c8a3224506856d1f5a35447028cb714023e4263bcaf519d2393476e8f651ed63d8c5a38ea7183a26b47014bdf99da2c7c6f08af519d2393476e8f6517be3dac7b18bbb168e3a9c25d8bdb0bd61dbc4728bf51c0a380c5608bab18ee2bec07f85af135e307414f8ce508a614ac274813517b2359c67e8b8b173e2f9c6a08be31b5a29f45498d651d0133b657a8ce91c9a3b747b28f6b1ec62eec5a38ea7097633b45378b63026a0bc43a68d0d1c8e38fc4d68e03053e3ba44b389911c72357c2f5876f1c0a34cc7508b551a6d357e76e8af519d239347b284bb19da3d8c5378b63053e38e45dd89671c4e024c3a68e3f05e2391c09a8f6b1abe2c245aa85af19ba34da774cedd168e3d8c7b58ea7135a380c14f8af519d239347b28a6f026a12ec6768cd1074e319463585531976314c72b8dbb177636e41678ee915ea28ac6de8cd1074e3b746748e4d1eca3d8c5378e27168e3dac75389ad1c063ebc6078c6518d6154c65d8c531cae36ec6dc82cf053e1d3471f8135097633b45dd8b7f1aba) (q (ReplayFast.packedGroup 6 0x102c6d68daf14f61b8c3498e6117aa157c28b87211cc92f56546886d17a92b166328c83158a0e9c59d8f211e7d291e5238c2f1bd53cce6418b3d158b32bc6328c83074e2de479f89f119852b1e1a78af4959f1eec57a4e41912e2bd2657c28315e939be3738af4972f108457a4ad392062bd2601c75715e92aae09e8af496f71a5457acaf5183527ae77f8c6c9527306c54989eb16f62aac1d38c6518d6154c65d8c5319e527ae55583a718ca31ac2a98cbb18a62a1c7074c2d93d630b25bdcb7b1caa300c6f74b7b98362dec55583a718ca31346118cad18c231ac2a98ad3172e30d47378caf1c822ba2569cb7b15560e9c6328c4d184632b46308c6b0aa632ec5698acf158e2b1463a8f331cf22f845818cb9173e17b46c68dd10cd139065678ad31c82240c4eb8f0c9cdf2aac1d38c65159e2b4c720890315222ba47378bf51e192e5e5448b7b15560e9c6328c23195a318448b8b9704960d34670866b17362b2c5638d9514ae29846f54b9784962c52657c91717362b1c56285ed0fd236346578e5a96232c4468a4f3393be308c6568acf15a6390409e8f33172e2dec55583a718ca308c6568c61158e2b142f689b3150619a24d9c9b31b1a2fac5f08b1b15d13cce65c8b671e660b245908f3916e20b245bd8aab074e31946308dbd159e2b4c7208ac51592388c7e58c5b181e3c645e38b7f1036365a79ccaab074e31946118e4f19592c6e4ef8acf15a63904481813d16be39a404f8d2897eb2b4c567878317e92dee5bd8aab074e31947278cad16352dee5e58aab074e2b4c5678b7b1e7232e458d8cad13de36f45f08e2e93df2b3c56989ef18aa3ce465c8b7b07ba2f2c55583a718ca31ac6568dbd181e2dfc5d38acf15a63ce465c8b9f179639043dd8ac7158a2dfc0968aa71b1626cc5f5808b1e4d2e9e5538ba7038a39bc7bd8cee96373e246f74d8b950619a25d3caab074e3194635855319763892717cc0f16fe2a9e5cf8ac7158a2b24553812d1b1a19a42748e2f18122e9c6c54f39959e2b4c7208f771e652dee5bd89ef18aa2b3c5698f3919722e7c5d98f3315560e9c6328503159e2b4c720847118d6154c65d8c531e7232e41ee8897158e2b147118e7b17c239bc7078a911636353a5bdcf3315560e9c6328acf15a6390463585531976388c2ec8e249637396c6538beb0cd235a279ccacf15a639047bb8f3293df2b3c5698e4113de0b8465c8f771e6527be5678ad31c8227bc65c8f771e652a4e55583a718ca25ac6f74f0f94be3a8c530896c93df2e7c4f78aab074e31947878a931cde1adc79c8b1b1ef62dea787c587173e3c3c334800718ba2ecc68149ef93de2a0c33449ef95560e9c6328acf15a639043dd8ac7158a36344d98be101162fac7378a0d0d6e3dec6a889ef144634546778f8896f72ba46264d039a0629546ba4f0f973e2b1c5628f0f13653c9e7938e6e9a07340c5bd8a4b149a367a787cacf15a639043dd8beb0ee239bc50686b71e7235444f28c1a9e7304447994f7b959e2b4c72087bb141a27b47bd8d51146e2fd60e18bf493af2b3c5698cb91e72275a5facbf917e9333657a890315422bbc5578bf89c273c7475f8e1314d93936635855297fb2b345698bfc9dff3bfc72649f993f2333478784211c7933362fa8ccd0976370464e4f4d93f23d324ebc9d71c993ed67da8e4c9d7727e475d4cb9997239327dfc9f91f7d3e0e7c18e4c9f8f27e47e34bfd93f22ff25facbf51c992a864fc8aa09d3327e474c4aef93f22bba742cbab05362b047424f1196e63c426b0cb6313d639b277dc5af1df61dbc6b04e498f6a0dd40568e771c9239d24ecc9d91b593afe7268ebf1f8632d479f4a6d93f23c3a726c9f90c923932720c9f91c81318e5238c2f14da318a4fcc9f918da0e9c63289ff12d637ba4ffc9ff18ae2cbc75e8a2518a627e465b890316c637bc6258a1913c2306a50ccdef180639544ff8c57165e3af45b18a1912de3cd463b899512ee2e8250ccdef144a314c72b8a191bde300c72a89f918da0e9c63289ff18ae3d5c5978ebd16c62a645128c531cae36ec65b834f027a28545098d71153237bc7c48cad1806395462689ff18ae2cbc75e8b63144a27e463683a718ca32dc1a78a151426355c54c8def13b631ec4ff8c57165e3af45b189f9196e240c3a088fd177635bc59f8f89195a36f46018e55189a27fc62b8b2f1d7a2d8c4fc8c6d074e31946358553144a314c65b85a31206285450b8bbd148a26f467d8d2f13722fac1238c73186a30ac5928b970082360c16b4d6f9cda2fac6158d6f0a55355e63086bf095631d46ab8b9b183630643148bbf1ade19aa6b8cd711c02300c72a8c4d13fe315c5978ebd16c62e6c60d8c190c522efc6b7866a9c0331d463b8b21132a380250ccdf3143237bc6018e55144a31d463b8995167220545d04c4b989603d44f689bd148928666018e55189a27e463683a718ca31ac2a98a2518a632dc3008a19142a29146b78bc30cd6333a5dfc9f918da0e9c6328c6b0aa632dc3008a19142a2a8c5328bbf165630d260cc9f913fe315c5978ebd16c628946298cb71206399c3f78a44977737bc6018e55153231dc7c98d6f0cd5276e4ff8c57165e3af45b18a2518a627e465b8903088a276c4f08c1a93b726f45224f35944a27e465b813d17c225bc5908c74985730ac6d78abf0816) (ReplayFast.packedGroup 6 0x2b3c6368a03140e3e9c42f8a7b1e3a306c5608bcd13ca2b7c56e8ae114522b3453f89dd1c4632cc2b68fad1aa22fe47c18c9d10da39fc7a28ea50cd6329c6418c531bce30243348cbb1b12154c2998bf0953b30042a98cbb18a63a9454e4d8f9de63afc4368e7f185219aa4f4c9e90ada2b0c7d68a0317f2354464e870d1d4a3c2462949e995262b046368bcd13d230042a98dbc9c5b363c7164ac3959e2e5c60d856d1f5a2fe464e89f113ee3ab254ecf3f14a20e8c54e4a7b95262bd45678ac118da2f3460d8a29159a277453d8ebf100a3bcc6d18bf9193a26947078c531976154c600835d15d62a4c57a8acf15a62b0c60d8ac118da2f344f28adf15ba28a456689dd17e62fe45508c9d18f23d147528c531a2e32ec2a98c011c46320c4b88ebf01ea2d8c6a481771cd129ee5418a931f4e29ec5668f2315422fe45608c6d179a306c56f8add15c2277414587ff0a8619a46638ecb1526331c6268c231f4e19a453d8acd1e462a845fc8a1f158231b45e68c1b15be2b744ee8b8b156e11cc33e8b05156a2fc42a98cef19762a145f94ecb9d96331c2398e6b171a3c245758a851cf13b2e765867d1b122adc7358be117322bac73c4a8588ba3892765ca9318c62bd47d386691d1e29ec7658f23143e2b046368bcd15c22a145828ab517e231842a98c831976388c22e8c751caa2c5c39e8e931cf929ee56f8add14fe217c4368e7f0cd6329c3348a7b1d113b2e7d38adf15ba29fc765885f10da39fc3358ca70cd229ec7444ecb9526331c5618acd1e462a845fc8a1f1f4e2b045e68c1b15ba36f463a855318022ad45f884731d962a0c3344e6b959e2b4c1d189e501fe1e0c6a98e6b17a22ef46bf4ecb95a62e3468c8aeb0f063c32791ca931f4e2b046368bcd15be2b7453f89dd198a3c8c7658ac31a2e3a92765cecb158a3dcc7594ac5972e27dc4f88ac4960b318c57a8e4f160a336a791c85f173a21b473f8ca70cd23c8c2398ab69f4f3e9c636497190da351c5ce867d12e12fce56789e507461e0c6a44ac395262aac60d8ac1179a279451489dd17922b0c5af8b2117e63aa46744ac395863a947848c5295872a4c5678c1b15822b0c5e68bc9145227746628f3f1b7e29446d18ebf1e12314c72b8bfb150636ec3348e8f19e620546dc89a31c1d27a6567845d13d227746058cc7189a308c6078a291802154c65d8c531d4a3cfc52883a31a921e0c6774c0f95562b3c57a8f73181611744f489c917ca27744f58c0f17fe2b3c5558af513ba303c22e8c0b1ee627a46ce84b90c5e20ac6a4824f058634a45a78b491d1626146ee8f410e7e36624c2ca6d1d4a3c246294d9d959e2774607845d13d235441b88a6d1d4a3c246294bff9e3a2ffc4fe89eb16ae2d9c5b28ebf05562ecc7848c531d4a33cc66282e111be36fc6ce8b9097ff34a459081d1049e3aa45ff8b191a9229b44c289d5145a29a45f64b918eee19a46ba8b91156d36666cc8e3b1ced36664c289131b31303e5558acf13d211745af8b211a52302c7b9824f1d5235240e18a6c960b39ec6414bc988ba31b255dcad316c6306c4f089bd18d6154c65d8c53187d3736549826f1b993dce57a8a09181627945a0845d12f23a2c4ba8a05969e2d445024a37959e354451b8c44969b32bc5a78b4d19852c4e6778b129aef2af46bb4ab1952615e431e8ab096f72dec7b94fbd83862942644ca931d761c346444ef795ea2dac4f68ef694a32a4c5288c24940b2bd45558a0514023ef2683cad31a0d363e4d28a449f132a4c7e388fd1b5d3586569849f1ac132b64028c6c94c7298c6364a51954238565fe8bf89853298452f8dea9c7b2e5c71e4f2395263c8c612866918523c8c6128bd90cfa0b8470a8a51195a3e246c74c299dba30a45ce8a671b9130a654986691dba30a41188dc898532a4c61486691dba33f43908abb17922a4c3348c6b1b9231947478b05074d2f262a98dbd179236f43348cfd0e4217646074bc99b92303c747845d19122f245468ac1198a36b41d3852b18ca31845234d1d8e4234726b9caf5141219746b94a67975608c46b34b0597923cfa607ccc71cf2306a6deccc7197631d2614ca930cd23b7461482311b9130a661486691dba36f460783a718ca31845498c6b0aa619a46e48bab1ace02d465d8ec2981f2e5c79f89f113ee3b2c63a8cbb0aa630045078ac593220d743544dbd8cd23b741ff8bf118c2154c63283a71e7e3bfc65d89a51d1e314c4718ece985332b45898a930cd23b744718dc91d1e30a2528ca511b7a0e9c79f8f45190625645624dbd95ea331c6de8c65181e31ac6308e230aa6176465d8c7494a329445828f331c9d29465e48cc5074e31947274c11816a37ca5e4cea51e423aa440a8d169c2b2a4c334887f173a2a043358a7b1d12083c5d58dc9031e0d3470a8773187a217c6e38bc9101e30445288a93173a2a043358a67069a314460b885f15122e0c43f86690b9e39947088b9d1502305c3358a89170621fc5528669159a145c6b48b8f1d06293c52f8dea9ccb37c47328ba3175629346b48deb0e4229546f64a5194a2297c6f54e8995262e745c18d690a2e1c846f88ba31bd929ee52a8a611bd53996549866905de39946f88bab1ad1399654987211576083c732855f14f63a246f84e11973a2a043358a67187a0b5c1a68c511c22217c544887f05de))) (q (q (ReplayFast.packedGroup 6 0x2e2665d8c010aa52b5e4f28b6301ea39a40bb8d489a332b5c68c4d8f9b1e32ec6008552975318c45d48b990c4a2e2468e4d8f998e31b46c78ebf170a2b7c7d3840b151a2d0c6058bcb18a6396472b8dbb17f636245b589e11582331c61e8f191a8e11bc63a4ac185ae001c6d689dd158226244f58db90a2e11bc67e8c751a8e2b4c549885f14f627ac0c78a7f1c5a33145368ebb0386009478e8bcd1d7e39fc6538c3d0cd20b5c76e8f891c212b4e6538e111e3a2b4c60e8c3e9b1331346118c0119dd363e6268c231802154c65d8c5319de302c5b189e117d23a946628f11137a30fa500c78315e539666638c5307fe31d472c8c6317b63e9c4368d47173a31b45008dcb1b1e2f646c44a0197b631b478e8a01189a3c747d3886d1a8e329c3348b9d1816308c5d78c010aa633bc56b8c350e4235a46c68beb170a04b45398ed71f59396666383ff18ea2e745e58e5918023134611855319de32ec7654a019906140c6044d8f8cfa372a765ccc718da0ffc7d38c531d9631d472b8d8f1f06280457a8a911ae62e14636865d1f4e19ac6538c3d15f619a416b89eb0a2e23bc6b48cfd1b5e2ebc5ec8c831e662cf46618f1f195e1cfc78e82e1182227a26b9cbb31571363e6638c6d07fe31d47d38ecb0cba363c6638c6d07fe31d47d38ecb150231b46b98b59194e30f43348b7514f631e47434d8f95ea2e145488d8f0cd62bec4f5851711de3c5a6c7cbb315712dd66368d7316ea2d645048fa713d629b428b8cc91ad22fac6c74e59989a3e9c6368c6b18c2154c65d8ae918a6396453d8bab18f237647434e5993d6396450f8c4d18d6154c65d8c6d1f4e27ac72c83ff15d23b2c5c28e24943f2bd46b98b751c5a29b278bcca7187a19a416b8d691b5a2d644ee8e8a99672b1455a4e25998e31ac2a98cbb18ea2a444778c531c5a318c55a8dad1bb20b5a72ccc4d18d6154c65d8ae91d96314c72b8dbb1d4a2fec6628a6d1cb22dd42378e2518c632cc55a8f171f063c7457a8fbf11de2a446d682d7187a2a02765ccc718a6395c6dd8b6b16862f841f5886d15ea31d44f68a0916be0ffc59089891e472fec6dc4c7998da2fac5c2823115ea3c744f68a091f0612e46a84d899906302659e81b11cbf2de46614ab99cb62ae472f4e4d9c9a395a6f3cc6b0aa632ec6298e569c9b39346294c9d95d63cea626cc4d198d39367268cba99bf003c66f4e4181d6390274fc4bf1d3d2b6671b8edd1d1e2b626eeca0f16ea17ac6ee4e41932e021452888671c812df65be8b9f0bda35d2782ca0d18013eb679f8af51f5a3c7257ecc891c96345457e4b1396ce2d8c5894c9b8c722942713ca6114be389a68dca0913fa3cfc7c18ebf19a2302c4f28fad1b46346c5288319193539d67548ea51642345a7d6cf8309723eb45048c6c9f5b27947d68d511d3f0dc45284d1b998a2a8479f8c0b13ca3e0c5a18d1b141239ec6d18a5117f218e47588d4905862c644db8e9f06ca39d25cbce23190532ce5ba8cb29933283460d89e5193235445288b971e093e0e0888c6c95c32fc42a94cdf967a337a588cb1107fe238c6f98bf11cae2b762a98cbb18a5337e2008cde95bf0fac7d34dcb994e19a461e8a671b963b747d34b858d5a1c244f54f6d934a33147278aaa957f001c0ec8bad09862afc7b68b84940f1b0c7d34c5b86ba316a7ddc2551f4d31a60bd8c6892e32ebc4b849bf950e30fa788cebf199a00945fe4d1583861e0c5284a45948a34526d2cf091e1a34624bdca09181627945a08ef3100a25ec6a482c31ba929a65a189df05922d9c59089891d1629a46d24efb96e2201431c8d92985b2b4c6164ccd95263332720ce411df5353e7208d4e937b2b4c4de4ac7958e3c42567cacf137d3cde5698f369b472b3c6d14f0d95a63c3257aca9317992d4e5a98af494d329a457a4eb19d622bd2557cad3155d2aae5698c1c9a43348457a498993122bd27a6ca931e993de67bc8af498b7316c57a4fcb9f962bd2711ce2315e9346e68d8af49f6f3edc57a4f779eee2bd2779cef315e93a6e5678e9a9cf739ec57a4aa995262aa2513caab144d29ce5698a72995f32bc7dd4cb399662bd27bfcacf1efd2b5e5698ad693c72b4c4f14a7795a629da727ca931d752d265a48af4938b2e5c4e24fad959e3eb27dfca931f7d3d7e5698f5e9e2f3c5c57a4f319e622bd27e3ca931f8d3a2e7458af495e72b4c5794c639c9e318a66dccdb18c52b665498ad89b932a4c6e44dcb9526372a6f8ca931be138c65498e3098c331846314aa195262a8272ecb971cb9375e6eb8af49bbb377457a4dd59baa2bd2577ca9315dd326e5678c9a99332b3c64c4d29955634a2664cb971991337e6578cde994b39046524b2195562c82736cad31cd9364e5638d929cd32b4c7344e6795a6399a756cb971d592a765cb84a29cdf2e5c3544d05958e3412661ccaf1985356e7208d5a933732bc4cd4d559cde35526a9cacf1aa535465678d509a932b3c6a44c45959e3112601cc0303813dce7b98c6c9b1f2b3c5698af5181627845b58b431a9205dc1618e691baa2d3c4bd8e8a93d3318c47e86e319b617a468a4fcf8a2e3f3c73f4a7b95262b3c53d8f1d18362b046368bcd13ca28a456689dd13d22a4c57a8fa7158231b45e68a7f10be363c5498acf14f63c7460d8ac118da2f344f28a2913ba280c54e8a9315ea) (ReplayFast.packedGroup 6 0x31b4295881315f6319c4f585171ad233f45d78bd919063ccc66f8f1e9be731d45408c290cd537466c78bf10aa632ec6298ae11e8a2fb6679881517d930ee1708b9f15be3e9c61d8edd1ba219a2503ca070bda2e7c61d85ed140e3ed47d3851719fa2a0c3344c3b951a3ed47d389eb081629ec5d58dad1876359a797cf2f1be63db464e49f79f4a3c147d389f71f4e102c5468fa51e0a29ec6d6852b1026379457d8c8f18ce33f455e8a0300fa2e92501cbb31af927de4f5851719fa37640034d199a323c22737c9f113ee39ba782cc6d1e0a3c747da8af517d628342b68a031aa2279460d4f059e0a08c415589ea94073ed457a8a0313ca306a501cbeb140637745f58fb515ea15b45068d531d5a3cfc52883a318353ab67da8af50ada27c44fb8eac95c32ff463283a71b1e2b846054bfd981631ac2a94c0b934232ec62949a1934230fa7a2cf570aa6335c63283a71b1e2fc27abc9a31976314a66bcf5719ad3c167828f45189a3c147da8af51d7e32b46628c0b1e7e3afc5fe8c1a9817302c6668ae89e0b306c6268ebf1e0a33147da8af5195a363c6118ccd19de2fc47848fb515ea282c6638c531cae36ec79f8bfd1f6a2bd44f28cc5154232b45f58d511a92368c6368cb517c61a0c1618a5117f22d0c5b88ef315ee2db47588ae3163229a4401897b136e31d47248c691512217c77d8dc716ae2a8a505ca0918d92a8e61e8aa297fb3ed457a8cad17d628346d18c6d14a22dc45b68acf1d6133366668ad714162ff2782cfb515ea3afc60d8f0518a63a92782ccad19763c242a98f0515ad3ed65f58fb51e9a2e1475f89f5132e3c245b18beb183627847368bbd1f6a3c746838a731b4a363c65d855317e2281c7a6809f18da2b6c7528f211a2e2e6c5bf891710363be453249f598da3c744f889f51f8e2dc465d8f090aa62d8c6358c830fc6266c5018d929f8f314c7524adb859234a24cbcf4d18a638b27a6cc4d1f6a3c745f58c231e9a302c4cb8adb180233ba56dcaab187d265e7a68c53197630042a94f4d989a33147a68ebf1e7e3ed478e8beb1b1e308c4cb8a6d14a229ec56d8fc71a72306c5578f0915d233bc6298bf1158e363c5f88fbb17062a3475f8f1d132e29b453d8ba31e7e39045c48f9317362dfc3358ca71b86293c52c8dea958f320c23887e3158e356c5b486f9171232c457b4e419c82383a563c4710fc62b1c51d8d5a9a7333147a68ebf1f6a3c744cb8bfd1a72314c7848ccd183534e66628f4d1d7e3ed478e89971e7e294460d8abb998e2abc7918f0918e93c8e72b8dbb16ce277c6368fcb0592268c5908f229f8f29ec7a68ebf1f6a3c745f58bd10a2a3f1c55d8d39189a331c6c78c2317c23eec5038bf10aa633bc5898cbb1ebe31d426489e71a0a28f46834abb989a3afc57b8abb15d13f1e6ec82d69f6b3ed47e38cc49b1f363c7c18af519ce0f7478e8d1b1f6a38f268dcf8315ea346c56f8f769a37346c65d855318d6363c67381cf15ee2f447c18af51c9e36bc0618fa69c9f376416b4ce79a363c2465d855318d6363c6738f3f1c9e384c5288be9169a339c7bb8e1314da2eac5f48f3f14a2393c7c18af515be38f46c78ab51a3639ec7848ef509d201f474a4ef59dea2bcc60d4b4d9906222c2818471169a266c6528d5b1a9e26641158a4301c639a45e989d1139e139c54e898b13552bce5558a7315e62d7c68b8ece9c27393c6c78e131a3632ec2a98c6b1c9e363c7bc8c8319ce28a45318f8315ea3ddc56f8e3d156a19f47d388ef1dba30ec4e94e139e3a37746364e4f99ce331468d8f091c9e2fa45148a631f062bd47bb8adf1c7a363c55a8f3f196a23bc4e98dd905ad2fa678e8f8315ea339c7bb8adf17d238f46c78ab51e7e39ec68d8cbb0aa631ac6328a6d18da32d40ca840b13a614ac4098e131762319c5ed8c831d1e344c5bc8c7116a605cc68b8cc316762e227bbcd8f1d7e3ddc6364e3d998a3e0c57a8d8f1e9a3afc7bb8c6c99cf363c673899109c638f45078c6c99cf269467389a9134e39ec6dc8ea508de345a7c1ccc71a3639ec7848d8f1f06283435b8f1b146e35440e18a511e7e332473a8ea516be345a73dcd1b1976154c6358d8f18da3e9c5078f091cf6363c7618cd1173a3e9c4368c6d032a346c65d8553170a30847618d8f19a22a445ce8fa7187a2ecc55c4c2185ae2fec6b189eb11de308455a8daf17a2397273dcaf51f061adc73d89ed190635445f28beb191203d478e89711d7d2fee4368d469d8727f46364d1b998e363c6298e571b76346c7618ea513462fec55a8db91836326463a8b9d1dc2049467982e118423eb2770ccc71a36326463a8b9d18a6395c6dd8ec317f6363c4d18db9183614bc7138a8b1d4a2ad47d3885f10da308473f8dcb1f5932667618c531cae36ec5fd89a308de36e2761cd8f1322138c7618af51f06332435b8c991e7d396e6e58e5a9d87331c68d80b507fe3b0c63a8fa71b1e3b846108a0f196530865488fbb1f4e2e146104d1b9b1e3afc7bb8c6c9713395c51f49a3934630fa6c7cc6d1b1e2bd45c48c531a3631345c48c531816363c57a8c6d1f0628246118ea5198a2a8472c8acd17f22fcc6008cee9cb3331c5c48c5318da39647528cc51816363c7d68fbf17f6395c6dd8af513ca39ec5048fa7168629b45b689891b7211bc63a89711906318a68dcea51a35)) (q (ReplayFast.packedGroup 6 0x3a226d1cda31d4a3cfa4e6cc4d198e306c4e682c31766272465d8c751512314c5468af513ca308c6c78ea51e7e368c75f8e9f1e3a396c5f88cef1a2a331c62689c9197631d45ce8c1b0586042c6298a8d15ea27947348f0d1a922d8461a8be119e629941708dca9d3f3a7c74d49cd998e273465d8c531cae36ec4e48c7518163d5c4c08c4d17662a2460d8a8d15ea27946118d8f168225e46ea8ef71cde2db46778f3f16322fc46d18ac31d7e396c78e49819b72260460d8a8d15ea27944e68b491976314c7078c4d1976314c7528f3f130625f45468af51836308c6c78d5515d227945008fbd13792ba66778ae917e22bdc6638a8d15ea272465d8c7518a63a9479f897d1aee33145508bb31cae36ec5448c69155230dc1a68c3d18a210247878cc718a63a9479f897d1766272463a8c1b151a2bd44f2867916f633cc78e8741126a328c65a4f0f9e1e02641d98c1b13ca34d453c8be318062f14460855f0f462fe26d1ca8d15ea306c6568da316de294272dcc69173a11cc72d4be397c636dc6d34d35876634d24e6ccc7189a2ecc65d8c531cae36ec4e48c751512302c7ab8a8d15ea306c6118d8f139a264c4c8898f1d4a36e47878e0f1e7e26044be89831f0e331c6298ea51e7e272463a8c1b1eda2a1c78e8cf30b0e26745e48d009f0f33bc5748bf11aee2aa46aa8af707663e1a6aac9e50fe61a0c6aa89c7180535de42f8cb49793217c65a49c9989a306c5468af513ca308c6c789c9179235dc7a28ae117e2336c2a98a0d1976314c72b8dbb19de2dac5af8d29164207446dc89751ba935de5468af51aee28246364d77989a35dc5af8b4f151a2bd45e48c1b13ca308c6a88c6d189a2fac6bb8b6516be2d5c5a78b671d7e3e9460d8a8d15ea2f244f28e8b1f4e2f1c6228fa71aee2d5c5b38ebf1f4a2a3457a8bd110563c742398bb31af6030471b8edd14ce27aa622cc4517661a0c78c84730bda3c747908f729e333c643348c811afa200c57b8ae89aa335446a482c318da2d247458655180233ba7b9ce9f1e7d3c667d38cfd1ace145c5d589ea9aef2d9c75f8fa5151a2bd45e48c1b13ca35dc5468af51792306c4f28b211a523c640e88c6d1ee625d462d8b511a4135de6948409000e093c5d98c6d14123e9c6228d4917a220ac5f58f1d08e635dc67e4b67951a2bd45e48c1b13ca2d9c6368d29164228247db824f1d52368c6a48c9b1e7d2dbe5468af5195a306c5b68b6f1d6218e45678c6c951b2a344fe8c6c951b2a347d38dbd1d0a217c5cb8c290cd52e5e5d98c369d0b331c7428c751a2e2e5c6798c1b137e3c22742ce851d7e31b45b88b431836277c5b38adb144e2a0404f89a316d6341c7338f371e2233144cf89a51d52238c16d89771a3e375c74c81ea9347268c7848c5293473a1475f8c1b18da2a045cb89a31342395c6dd8db911c62e225cbccc71b7a31b47428ebf172e3c747988c010aa632ec5078c4d1e6230042a98cbb18a63c8c6de8b971e3a3e9c2058e851d7e2a347da8c1b1846394461e82d71b5e105c6778f6d088a35845224a0f98ea313460d8c2313be2d9c56d809f1a0e33ba798cdbd172e3c747d3840b18da3a1475f8a8d18363cc45078d631e462a347288c290cd5358e6b18fcb158a345c79f8abb14a1358e75f8f311f6a358c5368a7b1b5a376416b4d639d523a9468b8a8193be2d9c0c48ada9e47331c6de8b971e3a3e9c7428ebf1f6a306c6c78bf119b6154c7988cbb18a63c8c63a8a811ac63a945364dbd9f4e3a1475f8c1b1b1e09543618bf119b6154c65d8dbd18a63c8a5cbcb971f4e102c7da8f8d11fa36bc61c854311be07d40738d7e9f1b331c5cb8fa71d0a3afc60d8d8f17e2336c2a98cbb18a63c8c63a8a81194e1ddc5cd88df17663e325cbccc718da3e9c7428ebf1f6a363c5cb8eff0e8231845f88cdb1906154c7118cbb059231d45408c3d1ac60b5c4ee89ea9dff363c7d38c6d172e102c7da8eff1f4e363c6f289dc9dff3bfc53d8de513a52e5e5f086c318c22e5c66d4de585ae14ac4098c3d1bca323c5d28a81159a32ec2a98bf111fa2ecc6bd4acd998e3a1475f8c1b1b1e314c63a8f231766336c47e8d7a95032e6c54049dd9f4e102c6368a8d1f6a363c6d68daf13ba2f4447e86e318c22fc466d8c830aa6256465d8c531cae36ec566898f1e1d2b3656689c513f13a1660d8d8f1d0a3c7461f8c3b1f4e102c6368e851e3a2a3460d8a0715be32ec2a98c6b180227dc5ec853319062de45ed89591bde330c59d8f2e95bf331c5038fa715be3ed46298bfb1cbe395c4718a3e9cbf31d46a3834d194e358c72f8ce10cd22ea44f54c3f97e231342a98cbb18a6308c61f8f6d19dd2fee6638c5314be2fec4d089a317d92fee6148c750cd62fea5edcadf1f6a2f6c4f8873f14da29ec5d589d89cbf313460d8a071cbe3a1478e8c1b1eda34646298c3e9cbf30ec6368e851e3a308c68c8cef15d2314c60089f717b214cc6798c83167611c44ac8e5e987727f46364e8595be3ed46ec8a83000e3a146e48fa718763b724fbcd8f17e227dc6004c3b998e30ec52f8d8f08e62fc42a98cbb1e7637cc5ce8c751ba2238c51f4df3998e363c2398bf10aa632ec7d38adf1be6363c2398cdb18da318433e8c8312b2283c5ec8fa7081630ec52f8a8d1f6a37445628c0919be2c445ed8a6d0dc636cc56f8b851f4e) (ReplayFast.packedGroup 5 0xc1b15ba29dc5de8a871712278c4b68b5f18522fac6318a8b14a637bc5778afd173e0b845d98ec915061dda57ecafd18d6338c6ec8abe99c7154c6718c651e7636ea529cadd13c625b45298b5f14ee30a45de89bd1bce392c6dd8cd7164225a41b08a5e92d32ecc4b449bd98362b7453b8bbd137a2e247268dbb13c62ff45af8c2917d631846f78b7d15dd31865458a531c962ecc4b483ff14bd25a64b480cd18c125b6511896c9bdf38546f74c659bde319452f49bd91c6297a5afcdef16be279c4de49e396be278c6f74a7794be29dc6f74a87950e37ba614c6711bdd2c8652f89e716be2c824b4c969185225724b6ca6112d92df652f8b9f17660ffc6308b7d0bda297c3bb8167062a38dc6b38ab107fe31824f3ca5f13ce37ba5afca5f16be37ba52fca5f198e37bc5cd8b8915ba2a1c60d4b9b985219ac54187770af62e6c67f82d90ed2092c64a4a5f998e298452f896d1bce288c6dd8c25147d297e5308a5f1bde31ac2a98a89185219ac4b68de7197636ec6298ea31c1e30b4626824b17662c5256ecc6b15ba383a511ca5f144632342a98f3b1b752bf657e8def92d637ba70ac02502f238545504c6598ca389c5c48c6b0aa632ec62989df08ba2f843f78e0e97c32a2c5f083070bda2e7c4f38b5f1a0e399c5de8e2b1aea1ddc5988c39082e3c1c6e68dae98cb31946304d75973e35d2715cbe1173e38ac5788b9115b20c546814d759a0635d43348f9693bf279c5af8b2113be335a713c8e3102a335a632c3ff08de335a726cc651c99379e6328de697fb2ff47134a2398ca288a4b5cc6512d5318e6328c62991b2ff46464c6b98ca31aa630cc6518c1335e66b8bfd1b71313661a8c4c984b2ff466b873d1849331e6328cc718d6154c65d8c74984b19e46dc4e4b984a392a5c4cc6518d6154c5c48cbb18a5359e6b38cfd17562eb46f885171c61277e4ef89911682281462d4bfd98ca2ff266bccd718cb31941d38a8d15ea308c5048c6c984731346118d8f19b627345758ad71d7e3e9c6c789cd0aa62fc457589c9151a2bd47d28f051912345478e8f3f08e63a9468b8b9d1b96351a782cd8f139a154c5f88fa51f4e31ac7828a8d15ea306c7bf8af71b46136c4018da50e4218c45cc8e191b8e38cc0cc8d691c3a2eac5d48dc899b7336c600855319de32ec6298e2d198e31344e48cbb18ea314c5468af5183634547868c3515ae3afc5468af51a2a306c6348b9d14ca32b478e8aab1c1d38b67168f3e995b11cc6e54ad7951a2bd460d8cad15ad368e66389c918ea31a45448c531e0a3e9c42f880309b6368c75f8e7f1f9e19ac65389eb0cd229ec5d58f5b14ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001001040080042000004000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001001040080042000004000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  exact peel_all [9,34,58,66,102,106,134,157,162,175,186,192,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b81,b87,b93,b96,b102,b117]) rfl
