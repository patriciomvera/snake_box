import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 911196409186092210184164016176)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 69827243728991) (leaf 443777786579)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 66526963769429)) (leaf 4260177)) (.fork (leaf 4211071) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136904298930391)) (leaf 137997233119347)) (.fork (.fork (leaf 4391295) (leaf 1262776220732490710621275799678)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 57285435) (leaf 136903762043093)) (leaf 4571537)) (.fork (leaf 1030033819615609698666218127392) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4555249)) (leaf 5014110)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1158785629363652716749034913876)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4276597) (leaf 4489713)) (leaf 66526426882133)) (.fork (leaf 118208171548823) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 140203773255855)) (leaf 58006419)) (.fork (leaf 140204578660475) (leaf 4440451))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 46734412161093)) (leaf 4260129)) (.fork (leaf 4432411) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 136905775440055)) (leaf 24740152582149)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 140203907735783)) (leaf 56351433))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 76424849481731)) (leaf 122608365592731)) (.fork (leaf 4456905) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 16084238292916330507)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 109410601984131)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 15971647750865510403)) (leaf 4456865)) (.fork (leaf 841863304062539150880236142612) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 137997233135739)) (leaf 53778831)) (.fork (.fork (leaf 4210971) (leaf 51129505521691)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4489723) (leaf 72019286745091)) (leaf 4571547)) (.fork (leaf 931005867408065628105368862776) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4358523)) (leaf 106114751766673)) (.fork (leaf 35737416622125) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4505991)) (leaf 46440415236)) (.fork (leaf 4538821) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 48933703852041)) (leaf 114912858284177)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 53762445)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 35738356146207)) (leaf 87421443301511)) (.fork (leaf 439213826761) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4456951)) (leaf 124808194449539)) (.fork (.fork (leaf 55528894341157) (leaf 4587999)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 445120127705)) (leaf 26939175854089)) (.fork (leaf 48856629288) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4424137)) (leaf 141304358985975)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 66528305913909)) (leaf 4538755))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 123709622460617)) (leaf 111610833232003)) (.fork (leaf 4506031) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 451026428647)) (leaf 639)) (.fork (leaf 53332689936415) (leaf 4358465))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 138005018534011)) (leaf 136903762026697)) (.fork (leaf 35738356211759) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53689057392)) (leaf 39033266823171)) (.fork (.fork (leaf 4489697) (leaf 125909316690019)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 127008828350631)) (leaf 140200686117039)) (.fork (leaf 58384693) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 861672761804897222335639683100)) (leaf 4260193)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4506065)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 53926305) (leaf 577)) (leaf 455590388467)) (.fork (leaf 101716973494325) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 55466589)) (leaf 52229017165851)) (.fork (.fork (leaf 113811198697607) (leaf 70922862534689)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 625)) (leaf 4391251)) (.fork (leaf 70927023611969) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4374837)) (leaf 4440557)) (.fork (leaf 443643552467) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 62125695688749)) (leaf 97318390243373)) (.fork (leaf 713101822022495500225963294736) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 141304358969585)) (leaf 80814775779332)) (.fork (.fork (leaf 55614063) (leaf 4555261)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4506095) (leaf 114912455614661)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4473319) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 140200686117023)) (leaf 98)) (.fork (.fork (leaf 70925010313297) (leaf 106115288703129)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4424089)) (leaf 4210991)) (.fork (leaf 4210975) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 68725987057749)) (leaf 53331750395977)) (.fork (.fork (leaf 453979579121) (leaf 4292877)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4374835)) (leaf 114912858284231)) (.fork (leaf 437334549187) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 881482221023039860632889884708)) (leaf 4407783)) (.fork (leaf 50601672770) (leaf 56711925))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1247920940039705221737177874552)) (leaf 40133315338247)) (.fork (leaf 136905372803273) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 122610110881991)) (leaf 35736342732817)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4571583)) (leaf 4506063))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 48932092846089)) (leaf 4358529)) (.fork (leaf 29138736029701) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 43891023967)) (leaf 4588031)) (.fork (.fork (leaf 99515801968661) (leaf 55531042086981)) (leaf 4506087))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 85221748859011)) (leaf 846815668756404478836625424406)) (.fork (leaf 4555201) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1158785629216065251710269030484)) (leaf 68725718556749)) (.fork (.fork (leaf 106115691372719) (leaf 56515293)) (leaf 172))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4292989)) (leaf 42336097181701)) (.fork (leaf 11545476112387) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 85222151577731)) (leaf 955748349207967563039883952259)) (.fork (leaf 56187573) (leaf 4243789))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 88521357615247)) (leaf 132505178595473)) (.fork (leaf 635) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 96216999387271)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 67626206978075) (leaf 53332555702301)) (leaf 4260225))) (.fork (.fork (.fork (leaf 673) (leaf 1143928535577249675704961974350)) (leaf 436126442177)) (.fork (leaf 99509359501333) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 140204578824415)) (leaf 53332690001951)) (.fork (.fork (leaf 68725718556701) (leaf 473711993635)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 53332287348821)) (leaf 4505997)) (.fork (leaf 935920755438411884356153589818) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4211043)) (leaf 136905372803303)) (.fork (.fork (leaf 105014032031895) (leaf 4571567)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4227393) (leaf 14844950634499)) (leaf 99513654485013)) (.fork (leaf 4538777) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 58384753)) (leaf 439079592649)) (.fork (leaf 57105189) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4292987) (leaf 452905706219)) (leaf 87421577486363)) (.fork (leaf 473846227747) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1084492905179650891422031331382)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 58384665) (leaf 836910939368709853920291733522)) (leaf 55827081))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 5218508)) (leaf 931005867666333555936184696888)) (.fork (leaf 70927023825015) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 78624276406403)) (leaf 443509318355)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 58384767)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4440523) (leaf 4522395)) (leaf 5218380)) (.fork (leaf 138003407855771) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 67627683438643)) (leaf 464718308107)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 931005867666333557036501762104)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 822053844696854088489839919116)) (leaf 95115071070253)) (.fork (leaf 458543538941) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 35736342749209)) (leaf 133605897429091)) (.fork (leaf 58022805) (leaf 56498907))) (.fork (.fork (.fork (leaf 44964896879) (leaf 106115557138605)) (leaf 1119161876109595754168954421316)) (.fork (leaf 106114751783085) (leaf 4972590))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 131404458745903)) (leaf 56531679)) (.fork (.fork (leaf 53017886822) (leaf 58039191)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 1163730740281207899548793618518)) (leaf 130304007577645)) (.fork (leaf 127007083520135) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128107668971721)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 85218258296859)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 53332287299657)) (leaf 911196409186092209084383756336)) (.fork (leaf 583) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 13745036271621)) (leaf 54303183)) (.fork (.fork (leaf 47834058006599) (leaf 135805726941411)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 67626072694811)) (leaf 70927023743073)) (.fork (leaf 631) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 47830836387863)) (leaf 4587989)) (.fork (leaf 4522451) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 55040553)) (leaf 106113677910169)) (.fork (leaf 85214231748619) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4465183)) (leaf 4571527)) (.fork (.fork (leaf 56548065) (leaf 464584073995)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4506029) (leaf 1257824460501553204927940493436)) (leaf 141304224555201)) (.fork (leaf 120406926319643) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 55974555)) (leaf 105015105675311)) (.fork (.fork (leaf 4440475) (leaf 4489665)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4571543) (leaf 4571575)) (leaf 74225826193411)) (.fork (leaf 4243835) (leaf 123709890896033))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 95118829920301)) (leaf 138005018599603)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4309321)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4358445)) (leaf 30238650343447)) (.fork (leaf 100617059360903) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 50064736314)) (leaf 4456961)) (.fork (leaf 68727060930605) (leaf 53401953))) (.fork (.fork (.fork (leaf 4538769) (leaf 35736342732825)) (leaf 4522465)) (.fork (leaf 100615985488007) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 460154348287)) (leaf 4227373)) (.fork (.fork (leaf 88521357598865) (leaf 138005287166179)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4538765)) (leaf 663578176264681548157429039108)) (.fork (leaf 132503030833297) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 7147429601283)) (leaf 55253571)) (.fork (.fork (leaf 106113677861009) (leaf 53975463)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4587983) (leaf 58219437)) (leaf 871577492225609516479488393296)) (.fork (leaf 123709085196433) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 56695539)) (leaf 127008023044231)) (.fork (.fork (leaf 53330676293661) (leaf 1228113899115955198962762645616)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1218209169838954549289179250796)) (leaf 134705544077493)) (.fork (leaf 76425118900227) (leaf 13745036271623)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 51133264076869)) (leaf 140202833862815)) (.fork (leaf 53330676293663) (leaf 54729219))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 125908377215173)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4440461) (leaf 141300197744801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 455858856691)) (leaf 141304358772929)) (.fork (.fork (leaf 123709085573265) (leaf 132506252353737)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 455724622579) (leaf 55630449)) (leaf 985462536780692576485103419406)) (.fork (leaf 4588027) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 762606125262424593148619816980)) (leaf 123710025179297)) (.fork (.fork (leaf 137997233119323) (leaf 841863304062557166928214392852)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4563499)) (leaf 1084509830362490931463398277174)) (.fork (leaf 593) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4440541)) (leaf 132507192058031)) (.fork (.fork (leaf 4489679) (leaf 54499815)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53221707)) (leaf 250)) (.fork (leaf 70926621089897) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 109411541508227)) (leaf 45631544647683)) (.fork (leaf 44535523123217) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 68726792429613)) (leaf 4309293)) (.fork (leaf 4342093) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 85218258280459)) (leaf 4424161)) (.fork (.fork (leaf 140202833862871) (leaf 66524279119897)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 44531361898505)) (leaf 51944013910)) (.fork (leaf 641) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 931005867666333557035696324664)) (leaf 4440531)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 657)) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 4456857) (leaf 673482905652448238364382052364)) (leaf 85218258313243)) (.fork (leaf 4424129) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4407683)) (leaf 58186665)) (.fork (.fork (leaf 4571573) (leaf 4538845)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107212249784323)) (leaf 55958169)) (.fork (leaf 1228113899115946189564484649072) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 133605898084451)) (leaf 43432789811215)) (.fork (leaf 14844279480323) (leaf 4276579))) (.fork (.fork (.fork (leaf 58384741) (leaf 72018481422339)) (leaf 1267728283084220674327277207680)) (.fork (leaf 871577492225609516479488393248) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 118210990497927)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 7194383321030331514884) (leaf 47380054034)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 66528037642341)) (leaf 4473241)) (.fork (leaf 114908697059465) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 926053502751125314043747418166)) (leaf 57730333810761)) (.fork (.fork (leaf 48051224604) (leaf 4456849)) (leaf 55777923))) (.fork (.fork (.fork (leaf 4407775) (leaf 123708011454617)) (leaf 34637770743823)) (.fork (leaf 55530505150469) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 135805324288227)) (leaf 99509627953173)) (.fork (.fork (leaf 42686259806) (leaf 140200551833759)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4588005) (leaf 454113813233)) (leaf 55056939)) (.fork (leaf 53332287348809) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 134702859460661)) (leaf 136904835801289)) (.fork (leaf 45636067449) (leaf 4456863))) (.fork (.fork (.fork (leaf 57056031) (leaf 53332287234073)) (leaf 58384669)) (.fork (leaf 123710025162959) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 1143923699357457876775989264462)) (leaf 4424165)) (.fork (.fork (leaf 123709622493337) (leaf 4465183)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 54139323) (leaf 140204444672215)) (leaf 67627683438675)) (.fork (leaf 4432411) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70927023743041)) (leaf 52822711)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 585)) (leaf 681))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 96211495673871)) (leaf 53331750412365)) (.fork (leaf 58384761) (leaf 119311039013061))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 127008962797667)) (leaf 4456887)) (.fork (.fork (leaf 141304224751841) (leaf 99517815234611)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 54696447) (leaf 4538849)) (leaf 52231030431771)) (.fork (leaf 1188499817268455153417153937504) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 841863304062557166928214507588)) (leaf 4530727)) (.fork (leaf 66526426865689) (leaf 4440517))) (.fork (.fork (.fork (leaf 4391269) (leaf 69825364418639)) (leaf 14844816416771)) (.fork (leaf 139105067245805) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 66524816023605)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 130304812884013)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862863)) (leaf 4407799)) (.fork (leaf 52212482138) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4506059)) (leaf 136905775440087)) (.fork (leaf 44) (leaf 4555265))) (.fork (.fork (.fork (leaf 4538779) (leaf 1109271653573455062323789299776)) (leaf 123710025162911)) (.fork (leaf 1223161534459014884902752075886) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1025081454921766890906921844766)) (leaf 54876693)) (.fork (.fork (leaf 4334095) (leaf 7129)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 141304224686305)) (leaf 4596271)) (.fork (leaf 655) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 57072417)) (leaf 4260161)) (.fork (leaf 53332690018391) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4424097) (leaf 46173003905)) (leaf 4522389)) (.fork (leaf 80823433846787) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 467671458581)) (leaf 69826572574767)) (.fork (.fork (leaf 4587973) (leaf 53331750412305)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 52828443) (leaf 4522495)) (leaf 58384685)) (.fork (leaf 693292364427837485998026178580) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4374811)) (leaf 48934106603603)) (.fork (.fork (leaf 4276505) (leaf 70926889590881)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407727) (leaf 16084304263614980227)) (leaf 452368769771)) (.fork (leaf 99517816021045) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 123708011454623)) (leaf 96217938911367)) (.fork (.fork (leaf 51407077454) (leaf 70927023824991)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4506097) (leaf 123705863954585)) (leaf 96214716899343)) (.fork (leaf 95117218521101) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 466060649233)) (leaf 4440573)) (.fork (leaf 95115071037453) (leaf 4473289))) (.fork (.fork (.fork (leaf 48453926946) (leaf 990414902064898750246649167888)) (leaf 4456945)) (.fork (leaf 70926889525345) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4571553)) (leaf 615)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 120406926254107)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4489645)) (leaf 469282267927)) (.fork (leaf 4342091) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 132506789388489)) (leaf 57088803)) (.fork (.fork (leaf 140203907735727) (leaf 56924943)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 457335431929)) (leaf 473980461859)) (.fork (leaf 140204713140347) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 72019286777859)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4473321) (leaf 1129071441495734758279226654792)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4374829) (leaf 4440571)) (leaf 56892171)) (.fork (leaf 62127843385361) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 124807791796355)) (leaf 53332555767885)) (.fork (leaf 4407767) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4506083) (leaf 53025075)) (leaf 792339655980340863884071403552)) (.fork (leaf 52883652708) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 1208304440340565946931072008296)) (leaf 72019286728707)) (.fork (.fork (leaf 4424177) (leaf 69827109511223)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 123710025179345)) (leaf 454248047345)) (.fork (leaf 4588017) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 478275953455)) (leaf 98416693764227)) (.fork (.fork (leaf 136905641205941) (leaf 980510172086854270676569718796)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 54352341) (leaf 53331750395921)) (leaf 136901614280857)) (.fork (leaf 46734143692805) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4489709)) (leaf 4325759)) (.fork (.fork (leaf 53205321) (leaf 4292941)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4243787) (leaf 4211019)) (leaf 53942691)) (.fork (leaf 141303956250817) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1148880900271092483464258715728)) (leaf 35737953542169)) (.fork (leaf 53008689) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 97318389293101)) (leaf 4227357)) (.fork (leaf 123710025212113) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4456935)) (leaf 66526426767385)) (.fork (.fork (leaf 54663675) (leaf 54843921)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 118209782145159)) (leaf 1188499817268446144018875940960)) (.fork (leaf 130303739076653) (leaf 44535388872717)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 39058595863)) (leaf 45501833335)) (.fork (.fork (leaf 54909465) (leaf 140204577906811)) (leaf 53746059))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 99509359386645)) (leaf 25839664226311)) (.fork (leaf 4325725) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 42280214599)) (leaf 4587977)) (.fork (.fork (leaf 444985893593) (leaf 1188490447982663666200514658400)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1178586625400023222798062420060)) (leaf 4456953)) (.fork (leaf 85214097530891) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 139103322218709)) (leaf 120407194820635)) (.fork (leaf 1143928535577249675705230868558) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4473303)) (leaf 4407803)) (.fork (leaf 68727329169461) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70926084087873)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 643)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 467537224469) (leaf 56154801)) (leaf 4358525)) (.fork (leaf 25840603750407) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1188499817268455151218130681952)) (leaf 140204578857083)) (.fork (.fork (leaf 647) (leaf 871577492225609516479219892256)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 461630923525)) (leaf 70926889394241)) (.fork (leaf 56908557) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 123709622395033)) (leaf 135805189939383)) (.fork (.fork (leaf 42334217707533) (leaf 633)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 119311307448473)) (leaf 136905372803301)) (.fork (leaf 68727597867061) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 55531042054213)) (leaf 55646835)) (.fork (leaf 134706081079523) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4424185) (leaf 58384737)) (leaf 67626341195803)) (.fork (leaf 458812007165) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 945862961526514563876414799934)) (leaf 4309361)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4309347)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4538837) (leaf 127007486189767)) (leaf 4342043)) (.fork (leaf 4325697) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 441898509007)) (leaf 70926620958785)) (.fork (.fork (leaf 64328477483107) (leaf 4407779)) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 43756789853) (leaf 139104664461493)) (leaf 139105067180253)) (.fork (leaf 4358501) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4391293)) (leaf 569)) (.fork (.fork (leaf 124802288099427) (leaf 4260113)) (leaf 4325717))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4555237)) (leaf 990414901474535384244131266576)) (.fork (leaf 96218744217647) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4276489)) (leaf 4325661)) (.fork (leaf 4325729) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 12644987756547)) (leaf 4301323)) (.fork (leaf 35737953558581) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 54155709)) (leaf 4309317)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 99509896421429)) (leaf 4243739))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 62127843434573)) (leaf 53330676293649)) (.fork (leaf 136904298930329) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 135804653068487)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 575) (leaf 44535120011273)) (leaf 4342113))) (.fork (.fork (.fork (leaf 476933612333) (leaf 140204578889967)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4497955) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4292929)) (leaf 457066963705)) (.fork (.fork (leaf 469013799703) (leaf 141303419248833)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4563499) (leaf 46574649350)) (leaf 4596271)) (.fork (leaf 105015642808479) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 26)) (leaf 4342049)) (.fork (leaf 131403384741935) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4571585) (leaf 4440501)) (leaf 463241732871)) (.fork (leaf 1059748007188411278803332268172) (leaf 133606166782051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 42951385169)) (leaf 68726792233005)) (.fork (.fork (leaf 130303739125805) (leaf 58384705)) (leaf 4555191))) (.fork (.fork (.fork (leaf 42817151055) (leaf 66524279136309)) (leaf 62128917192777)) (.fork (leaf 4424133) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 708149458509379421723259224078)) (leaf 1143928535060736335292688089166)) (.fork (leaf 58384725) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 56875785)) (leaf 31339772813337)) (.fork (leaf 51132727140365) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 53332555735117)) (leaf 46732801122309)) (.fork (.fork (leaf 58203051) (leaf 127005338427527)) (leaf 53002939))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 469148033815)) (leaf 4325755)) (.fork (leaf 136901614297269) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 911196409186092210183895384112)) (leaf 46843117578)) (.fork (leaf 4235779) (leaf 4227345))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4366867)) (leaf 4506085)) (.fork (leaf 123709622493385) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 48933972287513)) (leaf 4309265)) (.fork (.fork (leaf 135805190037703) (leaf 4268551)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 70926621089889)) (leaf 4522491)) (.fork (leaf 53823291506) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4522393)) (leaf 58384717)) (.fork (.fork (leaf 4522423) (leaf 458677773053)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4555241)) (leaf 53332287332425)) (.fork (leaf 101716972740661) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 132504104607917)) (leaf 4407759)) (.fork (.fork (leaf 4473317) (leaf 118207768879239)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1267728283084220674327277469824)) (leaf 85214231765019)) (.fork (leaf 110511187435657) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1109252612881106658073752371264)) (leaf 69827243532351)) (.fork (leaf 70926889607261) (leaf 4588013))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 137996964618331)) (leaf 470758843163)) (.fork (leaf 48933703852101) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 96210421899279)) (leaf 434515632827)) (.fork (.fork (leaf 4374801) (leaf 29139004465157)) (leaf 54335955))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4522453)) (leaf 123709622509769)) (.fork (leaf 464449839883) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 101717107974297)) (leaf 66526426865737)) (.fork (.fork (leaf 464852542219) (leaf 4276581)) (leaf 4235779))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 649)) (leaf 4440493)) (.fork (leaf 47830836371463) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4555259)) (leaf 57645927)) (.fork (.fork (leaf 461496689413) (leaf 132507057823917)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4325757) (leaf 121510330671253)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58399683) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 802244385921482852506127581188)) (leaf 136904298930377)) (.fork (leaf 57729796874249) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4260209)) (leaf 54680061)) (.fork (leaf 455456154355) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 679)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 132503030849709) (leaf 57629541)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 460020114175) (leaf 443375084243)) (leaf 629)) (.fork (leaf 53332555767837) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 48934106603545)) (leaf 134702322458677)) (.fork (.fork (leaf 57662313) (leaf 1030033818471898054197563752480)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4366867)) (leaf 671)) (.fork (leaf 55073325) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 29139004497941)) (leaf 54494462076)) (.fork (.fork (leaf 4358513) (leaf 4489631)) (leaf 4489627))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 87421577420827)) (leaf 653673446877058986333161201670)) (.fork (leaf 18143888236565) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4473337)) (leaf 114912455172233)) (.fork (leaf 911196409186092210184164016208) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 134705544192197)) (leaf 44535523156043)) (.fork (leaf 141302345244833) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 43433863553039)) (leaf 4538839)) (.fork (.fork (leaf 4276601) (leaf 137997098901595)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1084509830141125496230477217846)) (leaf 445254361817)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4473305)) (leaf 87420906365063)) (.fork (.fork (leaf 4243795) (leaf 4555257)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4571523) (leaf 4407755)) (leaf 53332690051153)) (.fork (leaf 4276533) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 53385567)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (leaf 5021748))) (.fork (.fork (.fork (leaf 435992208065) (leaf 67627817787491)) (leaf 841863303177095435342177665044)) (.fork (leaf 16079734143533146123) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 52642485)) (leaf 4407743)) (.fork (leaf 136905775308983) (leaf 4571545))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1010224360840251973481320742936)) (leaf 4268551)) (.fork (leaf 1228113899115955198964373258352) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 62129722662957)) (leaf 54532587)) (.fork (.fork (leaf 53565813) (leaf 140202699514015)) (leaf 57269049))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 45099130993)) (leaf 131407277777123)) (.fork (leaf 122609976598687) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53331750363153)) (leaf 70926889607285)) (.fork (.fork (leaf 53795217) (leaf 33538661785629)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 56367819) (leaf 2163392811492445440261135065858036871672676356)) (leaf 56138415)) (.fork (leaf 4227429) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4342045)) (leaf 4301323)) (.fork (.fork (leaf 623) (leaf 437468783299)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 4292893) (leaf 4243741)) (leaf 653)) (.fork (leaf 4407711) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 990405230067978467210733617168)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1079557465668652625655670014100) (leaf 47245819920))) (.fork (.fork (.fork (leaf 122) (leaf 4342101)) (leaf 4358451)) (.fork (leaf 665) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66527500738633)) (leaf 122606352326811)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4374849)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53286355050)) (leaf 461765157637)) (.fork (leaf 137997098901619) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 57809787)) (leaf 56171187)) (.fork (.fork (leaf 127008828317795) (leaf 55089711)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4571571)) (leaf 4473301)) (.fork (leaf 4506001) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 100615985504407)) (leaf 4497955)) (.fork (.fork (leaf 70927023349823) (leaf 1105924)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 55450203) (leaf 42334217674757)) (leaf 1148876064014398190837610709072)) (.fork (leaf 140204578824383) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332690001999)) (leaf 4292939)) (.fork (leaf 69823216672815) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 141304358904033)) (leaf 72018749874179)) (.fork (leaf 437603017411) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 62127843434569)) (leaf 55401045)) (.fork (.fork (leaf 107211712913411) (leaf 4506057)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 57990033)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374813) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 85214097530899)) (leaf 35736342749201)) (.fork (.fork (leaf 4530727) (leaf 138003542139035)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 70927023808609)) (leaf 140204444672231)) (.fork (leaf 130) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 54712833)) (leaf 645)) (.fork (.fork (leaf 4227457) (leaf 119311441666201)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4325753)) (leaf 131407143362735)) (.fork (leaf 445388595929) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 139105067032699)) (leaf 123705863954577)) (.fork (leaf 141304358969569) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 49796268086) (leaf 5021876)) (leaf 125909315919971)) (.fork (leaf 4424149) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 53614971)) (leaf 139100905971885)) (.fork (.fork (leaf 4243837) (leaf 141304224768237)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 53598585) (leaf 438945358537)) (leaf 58383297)) (.fork (leaf 128108608643271) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 51132727140421)) (leaf 4538785)) (.fork (leaf 4276565) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 64328745918563)) (leaf 53582199)) (.fork (leaf 48934106505241) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 141303956250849)) (leaf 132505178546321)) (.fork (.fork (leaf 141304358985951) (leaf 53332287348761)) (leaf 4227441))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 62126769446957)) (leaf 4555235)) (.fork (leaf 53959077) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 131403384938543)) (leaf 4588001)) (.fork (leaf 96214716899371) (leaf 133))) (.fork (.fork (.fork (leaf 4440533) (leaf 69823216607263)) (leaf 55433817)) (.fork (leaf 51129237069845) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c57e8ca516062bf464e82ac994b28b45d982ad0cba1c8c0654ca3942232862df8a4e993f25d42134c9d99160dfc06587bf0e4616fc32e8a4f176a094c64a4c9b900220c264cc60f0b8e119c5a1803907b20a5c1838147180e148c1024c97936219341584c9593c6325455d8abd12b613ec047849c992b315c47b81030ffa023c4ad8ac109f531c662c8a7d04f6066c3878c649927322c6498553019631c457b82ac98e31acc2a98a110b7e032c4558c709927322c2a980cb15f60ab2648c6b31917083c647c87704a6278c6468c8f157a2b046454c8f991e0b4c3c688770692094c516808f172613ea647c103093a23dc62b8abb12b62e345c784fb145a19ec1a4878c991b2afc5618c8b94de315c4ad8c898ffa23da643c2f907b2119a641cc5d04120304452890b0f4229a451285631906101431084af0e361ee409a82c91812302c10283070b460a5c602814707c6321629188029907316453e8c5d18fe11e417c838b04f6066c63a870f028e319414b85a3060d31ee2308bb718f532064978c7f8d92158c63e8039052e051c2e38c7508ce0e2c1ec8479060e30fc19e4c7d91fa183c4bd880318e531ee54a80330c8631e632e8af7055931de21384fa98eb060425186830a4631ce1f18c01040931c632e8c67176a293c27d8253011d31be12a806a98db277c6344c6b8cee31a63d1844098cf319c57b82ac98cf19745d982ad15f228b2632cc371876318e22b8b690f6931865b58b6f18bf115c61a87b498bb281462dc99518b329f41b34c578dfe178262ac36f0ae9314e44c857498a3067c2ba4c4f933615d2626c27f0ae9312e2288574989316ac2ba4c4787ba15d2622c03d0ae9310e51f8574988308f42ba4c3f8aea27440e74c3d8aea0b040e74c3b8aea122c0e74c398aea237c0e74c378aea074c0e74c358aea0e8c0e74c338aea11943f34c318aea03343f34c2f8aea28543f34c2d8aea1adc3f34c2b8ec619a2614c0630cd1309e5338668984b24c43f34c23840e1f9a610c0450fcd307e52287e6983b1b7c3f34c1b867e1f9a60cc86d0fcd305e28787e6982b275c3f34c1385961f9a608c7ef0fcd303e07b87e6981b1cf43f34c0b8fce23342444c098fce0abc2444c078fce1f6c2444c058fce28c42444c038fce1b4c2444c018fce21742444bff8aea07a40784bfd8aea0ee40784bfb8aea00640784bf98aea2a7c0784bf78fce1fac1cf4bf58fce12441cf4bf38fce03d41cf4bf18fce238c1cf4bef93f219a25f6c3150cd12fae423866897d313843344be7842e19a25f2c7570cd12f8e1fc866897c30f6c3344bdf8cd200ec15e4bdd8cd228f415e4bdb8cd20ccc15e4bd98cd2219415e4bd78cd2141415e4bd58cd2057c15e4bd38cd217c415e4bd18cd208ec15e4bcf8cd21ddc15e4bcd8a4203c25e5c17f01e12f2630680f0978f09640784bc5885e03c25e1c09501e12f064f480f0977f1a040784bbd88ee03c25ddc0f11446236a5dcc0f1064a236a5dbc0f109e6236a5dac0f112ae236a5d9c0f10bb2236a5d8c0f10fe20e7a5d7c0f109260e7a5d6c0f101f20e7a5d5c0f111d20e7a5d4c39f0aa203c25d3c39f035e03c25d2c39f135203c25d1c39f0c8203c25d0c8f5073d2e7e0f5839e973b006c1cf4b9b95420e7a5ccc8b9073d2e5e1cf894d00012e561cf821f00012e4e1cf83fd00012e461cf805f00012e3e1cf86f500012e361cf835500012e2e26381ce971304b40e74b878402073a5c2ca43039d2e0e36d81ce97030ce40e74b7f80fe073a5bec2c7039d2dee24781ce96f3073c559857496ef073c3a2857496eb0e640e74b73839e271c2ba4b71839e0ad42ba4b6f839e12042ba4b6d839e28dc2ba4b6b839e0cbc2ba4b69839e21842ba4b67839e21e42444b65839e14742444b63839e05ec2444b61839e25dc2444b5f88760af25aec0a305792d6e4fa82bc96b31a4415e4b5785ca0af25aac80f05792d4e0e0848896a326fc2444b4f8cb612225a6c2ab09112d2e3eb84889693122427c87e6968f12242ef87e6968b08ac2444b43891209ac3f34b41839e052c46d4b3f839e251446d4b3d839e172c46d4b3b839e086446d4b39951e0af259bc18705792cd64bf82bc9667185415e4b3193e20af2597c68b05792cb617082bc96570af403e866896530af44e98668964f19b415e4b25857a0b0c3344b23857a15e43344b21857a07543344b1f857a001c3344b1d857a1d0c3344b1b857a03a43344b198aba236a58bc65311b52c5623888da96271d6c46d4b1187fe236a587ca6111b52c361ab88da9617236c05080f096131a3c46d4b0791b620340784b0591b6044c0784b0391b616340784b0191b60f140784aff91b6009c0784afd91b62a140784afb91b60dcc0784af991b6227c0784af791b6151c0784af591b613d40004af391b605540004af191b625640004aef91b617740004aed857a0d0c3344aeb82e20af2574c96f05792b9e30082bc95cb092c15e4ae38f0a0af2570c42105792b7e000808911b52b76000867311b52b6e00082cd11b52b66218800095af02640004ad593d60002569c68500012b460108000959f1c440004acd86d20002565c89500012b260008921073d2b1e00085a5073d2b160008863073d2b0e0008961073d2b0600085ef073d2afe0008413073d2af6000807b073d2aee00089cd073d) (ReplayFast.packedGroup 6 0x1b6270bcbb71946239417886710a6e0e5c2078e158fba217a709c3911c2328442a984b91322383e03788e502ba1fcc2b6847c9c1b2bdc5db865d11ca35bc705c7f3097215b44c88e0988fa05740374e078782060a702cc3908ae321e4978c59190e171a6d6cdad04e5380e648827314ea179c07389c515fa2bdc07d87f312da15b46b9847d067a05745db806f0cba264425c8d6e9c03301c61f8c71067a0be451280390ac619246f68caa97632ec45fb8bfd1862075a687cd0f1a262f826ffc10b137537f664f82309bf72bdc5db865d11ca35bc07d84b91bf327146fbc7a701ce179c53a4df59006158a6f9c147125d37c61e0838c9bbf2bdc5db865d1bbe23926f7c08514c637666ec877e9bdb171c4974de99bca160c4724deb969231743248b4310aa26ec6f58855137607b45a48c5d0c922d0c12d8de9125d37ae49782051bd230043ca810b07c537a62e3875318fa1f142b18727144a130419e8c39187a37326f3cd65094137963308de3946608cc383844519213786537895a9bbf35bc25c87a714ea179c07389c501f61e0c10485b10bfe12543f983970ada1f7423e885f02ba103c03781930c4e280417880330e461184508813f0b7e319c4ba8c77145a293c1298da3059137760b580811316116c6edc90b1149376641283209baf363c39b4dd588161fb26e9c39b1281374626e81429b9f30241024dcd88ae1ed46b8862e9b9709a46e4c8e503be1fcc4684dbb9b762aec4ad849d192612e43d38a750bce039c4e280fb11c9371e5bb84169b871b242b188fd0f2a1d4c50b8a990982370c3da8d711aee18bc3078457094630e41c584790679371647d8b2305ad370e61a8c3d08ae0cf462c847905f20e2c1ec84a308ce171c3074dc18e82077a6dfc057106136f659c8cbf143208826ddcc5711ee040c64984b90f4e29d42f380e7138a03ec4724db99b0628b26dbca110aa612e46dac7a711ca29d407d85e7138a039a6d9cb8d09f536c62df87bf055936be1398dad94ea179c07389c51b5703ec4724da9828a2ef26d3c3a902b62572646cd6512fa195452a4c77958a31dc6464c6786fe1b941f785bf14221efc3918c669b3f35145f281451b3d369649c8c689b472e445ca8c949b431fb468e8d9f8322231a6cec3c1088d366e2dc8c689b3326d41d44d978ab616026cacb371061364e3fc8c689b230c846c7c82503fd3636361839b0025362e1d784dd001536261cd8aa4993b2e5c5ca8a2d158a2bfc64684fb193a109c63389750e46361c3724ca395ee2be432e8a2d0e46328a6c3ca110b7d361664585530972070a6c1ca4f04a532460e18917036232426c0cc0518120f8c102897b021535fe22b830718b235f617c83d89af735c43da4d79859232166028c09190935de13d82f907b2119c2e3892e9aeb130431784569ae7082406088a512161e845348a250ac6183c65484a3071611e42028621095e1c6c3dc8135059135c653e870e98b331640cd4c5b98b602da6b7c8ab1921322e0658c8a991f24fc6474d6d8dfe263a634c26d18d135ae05789fc9ad31a741764d67902e12ca6b2c119121d358e2cb81f89ac30f3c0174d5f951a1c7a6aec37d1151356e2a781aa9ab3269c31e4d5785161ef26aac45f0191354e50586ae9aa30c3441d4d4f89a204ea6a6c3e90099352e52586e29a930d144394d478a2e05ca6a2c9710c05350e12787869a83108c0454d3f876a005269eca9d0e5534ee1c288b29a7326c43264d3785361f2a69ac46b01ad31b62aa8c6c9a6706cc6364d31935631b2697c64518d934b61498c6c9a571f0c6364d298dfe17e2693c6ff0481349637f84189a4731b421f866897df2fbc6364d218b2631b268fc02b18d934765448c6c9a370dec6364d19914e31b268bc1a718d934561678c6c98d731b43fa8c6a9a2731b424b8c6a9a2331b407f8c6a9a1f31b44768c6a9a1b31b40f38c6a9a1731b41d88c6a9a1331b43948c6a9a0f31b41c18c6a9a0b31b43d786689a071bfc0434d018cde31b267fc6ff152533f637f84e9073d33ee3a78c6a99f30fcc6354cf780a631aa67aca5118d533ce3738c6a99e30d2c6354cef98d600c415e4b39967231aa676cc6b0e420af2675ca0d18d533a641e8c6a99cf134c6354ce5927631aa671c5bb18d533861f58c6a99bf31b43968c6a99bb31b41c38c6a99b722d46354cd998d615646364cd798d626cc6364cd598d61f346364cd398da11b46354cd198d603646364ccf98d6286c6364ccd98d60c646364ccb98d629746364cc998d60a4415e4cc798d61f0415e4cc598d60aa46364cc388f631aa660c0e118d532fe5138c6a997b1b2c6354cbb865231aa65cc85718d532de356854d0b1e1e84133890b02d622944a5845b010132d641a82c89967004c64fc39b0a59317662e8c5914fa00e42d182f9060e09ec0cd870f18c132761bf8b97172a2e4464e87bf145a16fc5628c8d0dca327c27d4caf9922322c2a988ab1422032c2df8a4f18cd32c649786c90ac632a46058c09180a171c2338cb118b229f462e8c0b181209ec0cd8ca70e1e0cf46308479060e0e2c2d184a3052e051c6574cb185f200e41ec8297060e051c5a18c8587c632141024caf8a460812654c8fd181232a2656c28b0f7a2fcc5fb8904995723f4654c97b0409329e62c8a7d16e22db413d819b0e1e317a652cc8b160a)) (q (ReplayFast.packedGroup 6 0x11e42028621131620540b5824313aa195403880851ca636fa71ecc7518fa38cc72e833c9ca7394c3bf4e7f8a5e205271ace471c8a0a9c112818f095e1a643108243080a3a1471a84789c4f389c0604e7d8f6a224c3d84e8f998e2b2c566859103ea399459c8acf1d1e35543e482210ba6053c27582fb089e09f442c82bf0bea2c9c5ae8b451bdf2d845b280029d1b07d44868e8c9d1f3a3c10485ff157e37bc1648b971b4628b40e18253149e16fc70883909bdf16c43c18e8a9ce711e42024e8b9b5a0e425d8cd53176136b66d68c909d1f331c5658acd0b2207d47328e8116722bf435c8d371a6a0304452890b0f4229a47478c730bda140c5938b2b16b224e463487f9106e36f46f98b6f0182229448587a114d237ac4188be7168631d41c58e8b1cba0cf451284791ce6158c39a84050486010c310898b0caa1dc4257816b0e360a140408def07c6200c291820512561edc6df8e2900c13a2e4188be70182229448587a114d221544dd8c7d0ac6230c3648a250086101419e862113162fec5ff84af102a05ac38d8243050a19543b88081023e37bc22383e3063a042c109897b1b7e1edc1024e8f8182229448587a114d221544dd8cc715962b342c881f51cca3a0457e8e8f180a302c1838e8b16ba24bc1f1810b0f2a1d4c50b8a99098239f46de85ed0a7e35dc3178ca908ae158c61c8e7e9cfb390c6638acb159a16440fa8e651d023a3c74580c1114a242c3d08a69180a2d741f1868316b22cac5fb8bf517e62fc457e890d0d7234dc69a893918d21fe441b8e7d1ab638f46548ded1c0a20c419e8cb11ce6289420282430e6a262c32a804302d61dc470c8e8709753a4e1cd86c29cbb2dbc61c8c3d08ae1ed472e892e98e721544dd8b4318e62dbc73c8563144a0cf461c8c3d08ae1ed449788930ea63a463d88a17123e22ba639c1ed0f2a096c0858c729cf33184260872708ce2d0c63e8c818b8e24ba630c53f089a18bc4498c609cff289419e4e3d97ee2fcc5f880c1114a242c3d08a6910aa158c46186c900861014310898b095e20540b5871b0486386414281ff0102287453b8e3c9d17164448689391d1639c2740cb3916be192c59382210bea1e442754e8f9cca2ce40fa85911596331c7478dbd0ba613ac17d827d10b217d45938b5d16893a3e1648e6515fa07d448685910d7234dc69a8e8f106e39c45958b5d16b239f46ad8e8115fa30e461f8e0508ae0c1c4978c5905f20f6473f80c1114a20543108c81080939fe1218e7f0182229448587a114d2215463e88c29cff010c73f87c503861d4c3ca88fd0ac61b242028621095e1c6c3dc81350bfe38341c84e7f90622f9c32a8831187e2ffc5fe8bfb018222944858771023e111c3d4831d143a0f7c10980111b7e39fc2028621131612bc0b5871b1c320a1460880810f6e3032740c33d1d0237b44188e73048639e40218e911c8637cc418877117ce0304452890b0f4229a451285631d0a0f8c34188030716148c23c8405131605ac7498c5905f20f641838c0704093a4e22b8d23191a25f46998e829d23119c2e3892e9d1f1fe449c8c689d1b24e473e8e8b98d220dc3fc4e898982317e226862f1126317a743cd9d07bd3a163b88be718060c1c1ec82f918b2115c6918c8d12fa34c4741c143124a0a7c3524e818182229448587a114d2289463e85629cff2bf46404e7d96722bf45668acf15962af411085d309d60bec13e895300aa25e473dcd4d0ec139e67228e430182229448587a114d2289400f873508f21a0c20283e30c42262c257816b0e360a1404080711bdf27546f74e7792da36ba73ac39b13e5343e3b88be71a4632344be85c3143a0f542d384c3124a343c67fcba319fd39ce7238e451c860a9c11280c1114a2054310840508f20e2c00f8683008639cc1f14e7196722b3c5658cc7164e39c44b28d4d132e0fd43054e73831e030445288150d3214bc38d816b050a02044ea8a351bdd39c659c8afd159e2b2c6638abd164e10544b282fb132e254c1fa87610c15396e6bb8307186e24bc2e38e5b08ad39be3e288309cdb14bc0b54e6b85e21c8a734c16b010214bc14284af0e35381661f8e05060d399e29784ae9ccb209c3fc893918d137be6828c6d114637ba731c8250ed5398638d8e229b5f36bc6484e5f853e287a72ecd710b8e396e317846709821c9a72cc7530f29395e23385c69b5736ac4e24e559a462492729c8250b8536be6d783909bdb31743248dec9ca30f041714dc19b820e42727c2f102ba01bc3134dc191ca19c457b8bb70cba35bc25c8bbb1772385c4c8825300de32540ae83651b8211f2705ce0b11c939360ae806f1321392e6ab81269c9328945344e479546391616c8e43830237ce6f9829718bb00e462e8c7105f1390667085e29c7f2eec5dc884d0ff6126c67e4e3d8642088a71dc621026a12bc71cc71b0f7138de230837f05e2383e70786269c6b007c0214e338182229448587a114d228941c5873508f2010c2028621131612bc0b58e258e363892718c71b1c5f1014716c621095d38ae02b8e299ba61b0a713c8a50ac6242c36487a1080a29a4310898b10aa12bc0b588c30e36010c712c28507f60202711c285010138861ec8c5b0179387e4da88409c3b17fc4b687f30fda15b40c8847d0cba05746b7806f097226441c84e1b8ab61bda70cca4118d6) (ReplayFast.packedGroup 6 0x101431084af150e1df2715c33d1c8e08940c782e90efa2a1c1e584af0d320a14310852f048602042028479071639142518e430c1e37b471580710a9229dc418804316aa0c5c1f1816b1806341463689d5125e0c1c6e185451b8a35840428dd9080138ae251860f1bda3a646f98b2b16aa081471588309db714fc63a84050c4212bc543877c9d3f2b9c6638b390b2239942dc8c690ff2209c59385031d3d3b660e18c9d07213b5e5f78d450b8a231a76acc6508ce171c4974ed38d9211e42b1833d11fa39c43ca4ed19aaa0e82767cb431be60e2c36484790ac60cf472e8c7c9d97355455a4ecd8a7e319442a89bb03da025c3e28ecd187230fc22b8307125e18bc02c84c11d953b3619e8a250ac63a3e47e8e8f0f293b2e54c80ce9d93030476482e907961df2764c285010201c43be82430d322a1a752c6171d4a2a2a763cb4516ea1b342f581d89d8b156c0ed4ec38c42101423c8df307153b0628987ec9d7f2a1c3be4ebd8d32205438d8ebb8c421ee4202813519620b22752c1010a19387657e8e05067a12bc310840508f20e2c2518e991d5e08940c78699048614bc6f68d5b167220c45f386551c3a0c5c0b58c7f040a301c49783071932370c75282f89c3b2bf47578225031e1a641218be71c0a0cf42578621080a11e41c584a31d32390c7228b3915ee010c70e8e351cad38761f18205180e24bc1838c991b860be462c84571a463a0c646897d11ca34346958143017a0a7c0058daf12da36dc6a28e1d0acd31fe57e8e05067a11e46f9838a9d37316417c83d90f4229a442a89bb03da025c02c8d5f1ab2033c3e28a990ea6130435187950c5e23f46b885630f6a1b24202876513163a6c0b54e81950e0f2c25787b90c4204d420282c90d923ae665485629d6f183c25180c1114a242c3d08a6915fa3adc452890b0f4229a442a89bb15fa30e47518457125e17fc62c8eb500863ae45aa8e8105f231fa740c4050c4212bc543877c9d7330fc1838c3908ae316417c83d90bfe24bc57e8eaf044a063c1748b2b03da2ce475c8bff17f62f9c32a811f0efa111c1e5831d0f72084c49a8a550a263a0275cc8310f8a1d4c3ca825b11fa08142b18c090d9238ea75bc33d144a35cc39a85ff0086212c3ec8c8f1c220e4275ac60f09461cd446186c9195238ee71d82c89d0335ac7404eb38c1e128c1c5818f15fa2bdc34c88150e36188429787b9080a1b2423c85630e6a0cf46548bb70592197447281350bfe1fcc2b6847d02ba01bc31382f10e46284464787d91296212c0b5831700853ac630784a307162bf47578225031e0ba4014828513461c6c2578621080a1b2423c8563067a32a416481350bfe38341c84eaf81be391c1c5833d094638143074e8b9ace1eb2638c621102a090a62dcc5b0d4631c474583069caf395c4974ead94b626b42994eab9b4e1962715c55f17ce38aa754c8e50fe615b2753c0bd08ae31643514c818e4e119c6404e7780da0f5c5394e2b92561edc71580609d4b316422b8d231a663a942e18a1d098624943cb8185017a39dc6db4ea59672015c52a84591d493a0e6918be712fa3a0c6464ea5830a0e4405e8dad12da36da751ce0d07213a8631084af01822a1c3be4e9b8c2e174428680bd0202267c5454e9f8a7e09ec17c80c115fa3a7c5b48b6b0efa2a1c2578621080a1b242b188fd0f2a39c419e84791d360e2a74fc53f0182229448587a114d22bf46398c75080a18842578a870ef93a6e2518e9b1c6d39c661e8c3f0f6a0c1c49788930ea611347384e9d89821ed4449844c98cb14fc13d82f90e4e0f642608307089a18bc4498c649c6f128c721860f07c6300c71b4e9b993224ba63ace5b0c1e128c1c586c908f2158c19e88fd1bd21e526f7cd551bdd37962c18de49bc707246f14e459c8a007a62ecc5d0c9132461398c909be737cc63a4e479c8e0a9a721ce430d053a666f985229d2f1b0c1cd823098bf14fc62f4e7d9cfa247a6c0cb431b0132166f98b4319093a5650b8a99060d327610485ff092a0e5c3ee885f081e14dc6d68e1105e21e0c2df85b10592368c6c18c9c9d0f0b24742c5b10f05394e6168c31066d38f61cd85ae9c471c6c2738e22970b357c38e8b8503ed36de3f681a3081539b60c782e900521ee44d1871b010212bc1fd8e6c9c4f111c1e0840c9c6f0c1c745c92f07b2395a6bccd6b0b9937a661c8c3f08ae0c1c497862f0ea639c62608e8d9532285a71dc4051c753a0652d8dd49d1f1d4c4974e659be624342c88e651d1e3a0449c8c691d1a1fe43e488371ce22d746f485631af216c43c18e8a9bbf229422d4de995fa211435c81c31bd2377c20f833d1c9238da6bbcc0b195235dc1834e37841217fc71b8abf1c4e16c41f38783196e36da713c2c917222e5c6d18dbb145a094c3c18a4f0092136465b87d89b6f36dc64787d89bbf2ee45dd8dde9d0337cc7478cc715962b342c881f51cca3a0457e890d0d7224e463487f9106e3a347388a190f922d747138e3d1c8e390c722893918d21fe441b80c1114a242c7478cc715962b342c881f51cca3a0457e890d0d723a347388d5b14322cac5ae8b591ca6389c7028c7c9ca70cf471982a709461a0c112860f07c637b46018d05106224bc1838be70b8e119c1ec82f918b2115c6988e350e360a1404088a31ca63a141fd82431cfe05aa729c043003e))) (q (q (ReplayFast.packedGroup 6 0x128a776cc0b190a0c1a775ce450e6a11e46e78e3a9ce3324c6b7849d0cba256c2e28deb0a220ea44fb89b506b1373e2518e991b9d37ae5f181911dad3ab66038caa9d5726b46a28bef14b63aac7564e018f8a0f64700830716de37aa774cafd067a3adc06088a512161e845348ed9159e2b9c65f8b391dd22bf419e8e47044a063c174802903860e446d68d4517de3adc76c88450d7234d469c8ae7197e2ce457b87750bda140c1ce8ab9044236f406a83170b7231a43fc8b2f17c626345018289018e16dc7388c8111ca3bac2dc8c6917c61fe457e833d1c8e08940c782e90052324453a85e701ce03045738af7198e2aec77685b918d22f8c3fc8afd067a391c1128c9114ea179c07388a512162b9c57b8cc71576252c52f86bf02d614bc4c584af102a10142ed871b048632c4767850d0f720b2462d8c75026a02f46b885ff1b861fcc35a856d11a231fc23e8d4305de05740ef806f132212e46498d6f093a19744ad83e51dae189409783650752126c4da808c9ddb020414289a30e3612bc310852f080a176c0b58cb11d9e34040c4814d0592316c63a850d026a02f46b885ff1b861fcc35a856d11a231fc23e8d4305de05740ef806f132212e46498d6f093a19744ad85c507ca2d2c76b4eeb9dd62f8c7238225031e0ba46a28bef01823bb42028cb105921df454383cb095e1ee4297813502d617fc4b687f30ada11f40ae806f132212e46b7865d0b8a36fc64c8da09ddb030431084af150e1df2775c081050a268c38d84af0c4214bc202816b1962340416481350bfe25b43f9856d08fa05740378991097235bc32e85c51b42326434b4ee99daa183c251838b08f2101431084af150e3ba450c877c9dd30884275827d00aa1df470e8993164610b2773cd4517de14c404e82a30ace2954772cdd100153b8e25c8d6f0cb92d2e1328c99993e2a92738c0c10c1e128c1c58479080a18842578a870ef931ce29f8c731ce22da46f44ed598e63b526f9cb431be538de64c8e369b873b3c3da8c3b060e370c4974c7f96f202f457e8ecf167231fc4158cf305fe01cc5a58b269dc3070c75b80c1114a242c3d08a6915fa158c3648a25080a0cf431084af0e361ee475183909dbf1fb45998d391aa228d44c68831080e227413e832b1ba93b7608d8dd49cbb24bc61f85c71cba119a751c93502de2ee47068e170bfe094c09a8da3059131ce5b58c729c9b11f472683909bb31ee409a4e838782031272ecc3d1cb92d4621a86589b7f34044a586969cbb39745b48b6b0f6a0c1c6b88e0587b209ec17c4e5d9cba3812746c8fd12f61e541028c07125e0c1c74687529cf3320449785c708ce38d415d8e7918c938d66f78ab518b6320e67a80bc9d7f33e455a4e1d9a722b9c4c98dbd131a253c2fb8a6a9d6f070c64e83909d371304226862f1126318a6c0c92f181630240f6872708ce171c6c04ea59286212c4fb4ec38ff224e46344d819b020c1c54c8205142e3b263a9825a9d671e8408b4eb1841225b41248dbb0b622e441644e419c821fb2715cc7d0ac53abe17d800916e93b6e47e85629c830f447204e9f9072077a6c9c5b91b2539960948b269db33b6473285b918d21fe44ce8543106e07d448685911a6e211435c8d3515ce32fc59c8e9f1db62dac5ad8b7f0442174c17d885916893b6e76d80c115fa3b3c2028621095e2a1c3be4edb8386030457e8edb15fa3abc112818f01822b9c65f8b390bda28ec4e5839d044238ac7588eb31bda381419e8ec910622d5476184af150e1df2759cd5915fa3abc11280c10c1e128c1c58eb316aa3a9438d84af0c4210143648c7d0ac53a96142808112a21df454384af0c4214bc20285db0d9231d423c87351ae20cf40218c3d062e1ed40b585451d493ace30784a307162bf47578225018222944858eb31d5e08940c782e907961df2759c28501023acc4a8824300e21df44188a87095e188420286c908f21cd419e892f008630e461e8c3f062e115c74d83069d630304452890b15fa3ac4702833d1902316c75b8afd1c0a0cf46408c5b1d5e08940c782e900522cac14289a30e3612bc310840508f232c41c582c9026a38745aa8df29d6f020475b8b551d7e320c4974ebf8f4229a45128d5915fa37cc1c5873508f210143b2898b1d7e17fc42587d9191e38441c84ebf80860c5c0b586170ba2143405e8907151604047634eb7914a2bf4702833d1902316c6f68d5b1d5e08940c782e9005218e4595883117ce3adc49785c708ce3af412186551d7e12bc310852f080a11e4658838b196a128c74c8e35062e05ac0b4820512561edc3ae8e291b7d38d62578621080a11e41c584a31d32390c7228afd1d5e176c418865517ce35645958e3500860f8c425852709ce2d445a58c990fb2143405e820505f2323c603892b0f6e31641838dbf08ae370c10981431a463a0c4be86b5063a0a7c6868073088e002c0d18919072212d470886591d813ade6408c5b16563874543877c9d632bf4757822501822294485860f09460e2c75880811d66090c75b83171bb22bf47578225031e0ba475185ff1d021df26ecc33d08f235cc20285ff131605ac4a587d9191e38441c84e2b997e2b9c59c85ed0442236459580c115fa38ac0608dd91c0a32a41648e050c1e128c1c580df044a063c174877d07961ee409a85ff1c1a0e426ecc5630d92) (ReplayFast.packedGroup 6 0x23f43ca8ef518e61dd4573893918d21fe4597898d1aa2239472e8ca90592183c251838b01be08940c782e9005218e441a816f0ce2070c57b8bb70cba35bc25c8a3b18fa30f45fd8bf917762ee477488551a6a2ce455d8de91dba35c43da83911c1a3a8c4c88e170bfe144c3dc806f04a63ad474087ed1c821c6c0ae8c9500861df408d8dc10d3211f442581211baa1d041218d6b03be09c4097806d0dc210341e08e3e9c631df4740896c9dbb32fc5738ed915fa3adc06088a512161e845348ee111fa1e546398d390eea26347618e5d187a31f46f48d710f6a32a4164860f09460e2c06f8225031e0ba40148639106a2ce42f6822114763ba40e18289072238342898edd0fd93bd67748eb70182229448587a114d22b9c65f8b3915fa331c19e8e47044a063c1748ef51daa17b4110893918d21fe459783911b5a38c47778eb701823ba457e833d1dea3b8464088a512161e845348ed51db234e43ba8ae7127231a43fc8b2f131a070c1c88dad1d3e354449c8c690ff22cbc65f8ae7167217b41108a3b1bda229448587a114d228946638e450e6a3bac23c8df312da10143f68b7f0c42262c62d8e5b190e12bc40a8d71150e1ed43be8dc3023636dc3e481211062375405e8e7302d6090c5f38d6b079234bc7784e9f8086354465f8b390bda08846ad8a3b098223944228d3515763af42ff896d0fe63a7a75ec93918d21fe45978d5b15fa229448587a114d23b542818ded067a391c112818f05d234e45738b39198e24bc75e8ebb0b8e1df4233801d032e04847768b271062090c6148b1b1a1d37361cd88d69c63192c5bf877d12da3aee54383cb1d7612ba65ac33d1c8e08940c782e9005218e449a8cb50f7232c47184e9f967239043f6884b192229d42f380e715ee15b4468847d03be057403789910972324c6b7849d0cba256c4a184430a220d6c1b289f7131214b418e846f0ff60d3c062853d0462126c43e8e9f0b6a14cc182882d09aa30cc6b38d6b0332375412e811b1b99321e61a8c3b08ae321c1834dc39b861fb277aceef1d6e0304452890b0f4229a457e833d144a3ba40e18ed9108a34d469c8ae7197e2ce457b8abb0c1e35cc25185ff07161cd423c8043080a18842578815150e3bd47708c7d1d1a130475b80c115fa0cf430784a3071611e42028621095e2a1c452881512163bbc3d08a69144a1cd40218d730bfe3ba40e18ed9108a34d469c8ae71672331c55d8d5b12721df4634864b0ff22cbc7668b2f0bfe3ba40e18ed9108a34d469c8ae716722bdc55d8775147626340908243072236b44b68e411d4a1fcc4724ecd8a7e3b3462f862f08ae23947328d51146a26344188a6b16b2281c3bc8b2702523b7c70183909ccb2cbc69c8b390722399470188310fda065c44e811b131a3bcc2054ef58442253c5038a6b09fa24e43be8c690ff22cbc4c6812104860e4447287f31c0639047524da1957a39ea779c4071c171e441954ef18caa03b43758dd39ba6235a6cacb330fda25b46d74dc3823622746ea4ea5992229d42f380e70ada234423e81df02ba01bc4c884b9192635bc24e865d12b6250c1ad84430a2204f4752887d131231fe1e0834e98fb2d0c63e4e6590962bdc4be88e50fe615b423e815d00de264425c8c931ade127432e895b128614442998dfd1d492dfe51d850316fa2dfc7328dd49ddf2bf419e8e47044a063c1748ee91d6e0304452890b0f4229a476c8d3915ce32fc59c8eef1daa1dd42f68a3b044236f406a85b918d21fe4597898d051231fc16483911b5a1df454383cb095e1ee43108135080a25b47678c750fda37546b8811b1b853bbe75b80c11db22b3c5738cbf1672183c251838b08f2101431084af150e3bbc75b80c10c1e128c1c58479080a18842578a8714321df2777c22109d609f402a877d1c3a264c591842c9dd33b8447e879503863adc06088a512161e8453488551db2211435c8d351a722b9c65f8b3915fa0e447748bf917f630e472e8c731c1a3a8c3078e8f0eea17b42ff87b90946088475a871b071612bc06f8225031e14bc17480291d02268c0408eef008626b4425877d0c961f2422b816b18b236fc17c852d1c0211bc1188a731aa228d46ca898c9dd30e440e18eb70182229448587a114d2211435c8d3515ce32fc59c8afd15ee2aec19e8e47044a063c17480291dd23bc47748eb70182229448587a114d22bf419e8a250722070c76c88451a6a34e45738cbf16722bdc55d8e0b1de637b476a88e50eea17b41108d5b0f9239cc49c8c690ff22cbc5f18e71131a12e46a88197132220c40378eab1b420572779cee91d6e0304452890b0f4229a457e833d144a0e440e188451a6a2bdc55d860f1ae6128c2ff87350086212c73884b9132201bc0ae847d0ada1fcc4724ef181020a144d1871b079612bc310852f080a11e4658838b1c8a0b242518043026a183c2ff8ed511ca17b43f982210ada11f40ae806f132212e4738821d02d61f243be4eef95ce36f43be4da1808611f4775856d0bfe1fca739c94b109605ac021898b1c8a39ca705cd35108a3adc06081c307223ba43be8afd067a391c112818f05d22bdc55d8a87079612bc3dc8621080a11e46588e450592010c09a884b0bfe382c7384c7f996210147504eed925e115c62c82f907b23bb416481350f721c6c2578621080a11e4767838b1c6e)) (q (ReplayFast.packedGroup 6 0x20d42898be30fd9375672e860f09460e2c06f8225031e0ba401486391872115c62c82f911ca2bdc5db865d17f62fe45dd8bb9114a242c3d08a6915fa375425786210a5e10142ed86c91d9e31d42b18e8d0a7e3a3c65486a3090e0aec70082c9106a05bc33883970fba217c2078c691d0236bc539840d0462257418e846f136a213429683a919fa0e4470685370a260bc43f6872317de19643778a11017a323c3ec8dbf13ee05ac5238cf50a1a150455a4dd58e361ee47518390982f02044d18ea3072136f676180ab161e3adc06088a512161e845348acf15ce2bf419e8e47044a063c1748dbd1ae63aec6f68ed5090e305c3be842d16b22f9c4184c1795fa32d47618429182e1fb428981c3108a375475b80c1114a242c3d08a6915fa0cf451285631b7a35cc472892f196a3b0c2148c170fda144c3f9856d08fa05740378cbf159e1ae4587878f1c8e08940c782e9005238740408e790b8e119c7768c371daa121c77580431bda3aec0558d3f0386211469a8ae715ee2aec3be842d16562d64418897d146a0e444c884b9192635bc657849d0cba094c4ad8da30a2227dc4c4852d063a11bc555894114aa0d3423a88a3181937563ec8c8f1c220e426d7ca350efa20c471acb59085931a62ff8e0d07213ad672e80c1114a242c3d08a6910aa3ad42ff8e0d0721320e6418ab49b2b081474c8802982f32fc56786b91d6e3b0c587878f15fa0cf46de8e47044a063c17480291c3a020473c80c1114a242c3d08a69144a158c6b9892f0b8e119c7768ed5090e3bac0218ded1d7602ac2148d3f1a6a2b9c5f185251a4630dc32c838d154a002c18e846f053e2aac36181430efa10b45958b59106228d452a834d182e228c6068dcf97e22fcc1114e798182229448587a114d2289477580431ae6158c72382251ab2139c1fd8e791c6738cc7368dcf026a0b2270ec28513461c6c09a84af0592188465884049b7b3b0c2148dbd0bfe21140e18e1d1d861e3c57e833d1d6e1ae46ca8081050a1c6c2578621080a11e472280431c8e089429781c30bfe0304452890b0f4229a455d8d35159e211463488e50fe615b423e815d00de3b5415d8c81161e32fc57b8e350722264425c8e709c3b1f646478e11072136f63f6896d1b5a0e4271acd590636087471a816a9b2b3b0c2148d95108a070c2ff8dbd1d861e3c2ff8eb70182229448587a114d22bf419e8abb1a6a2b3c35c8845038631a447287f30ada11f40ae806f1daa0aec5878cbf15ee387473884b913220e426dec7d91c26323a6cac7ed12da36b41c84ee9863a2aac6064e1d990235644a586bf1c6a39ca634c5ff0182229448587a114d22bf419e878f0852183c251838b08f2101431084af0e360a1404083911b5a25b43f68afd067a289430784a30e6a31a40214ee197de10d444481be96a32fbc7088c8f0fb22bdc47287f30ada11f40ae806f132212e46498d6f093a19744ad851113ee2624296831d08de17cc5528b51188131a67088c8f0fb2212c57b8e7109722644037815d08fa15b43f988e49d873b0c59787f9127231a2761c8451d861f646478a1103862bdc55f8ee1176e2ee472e865d145a2394307872309460bc41c580df044a063c17480290c7238741c84ee19dc2070c4228ec30fb2323c75b80c1114a242c3d08a6915ce32fc59c8afd067a391c112818f05d23ba476a85ed0442192c3be8ebb0bfe38441c84ee99dc23adc0608ed9159e34e45738cbf16722bf455e860f09460e2c23c84050c4212bc543877d0c962d7c11085d3129e13ac17d8a0704fa254c5358055131a1e4c0908e7a9dc3211476187d9191e28440e18af7157e3b845db8bb91cba197451688e50c1e1c8c25182f10716037c112818f05d200a431c8e1d07213af649a813502de0b243388da3072e094c3ee8a4f10be13642078c7b1deb064c5004e1d899621c44ec8aaf05661b543b7835f0a6e28042078c7b10be13643ee8a4f072e094c3388da302de20d41644ee19db2070c4228ec30fb2323c75b80c1114a242c3d08a691a722b9c65f8b3915fa3b8476a87750bda26341108e1d1dea229448587a114d22bf419e8a250ac63bac75e80429deb17fc70883909c3b3b6457e8eb701820cf47238225031e0ba44228ec30fb2323c0e18e1d072238442ff8ebb0ef93b8657e833d108a3b0c3ec8c8f038635cc2ff8e1107213b0e7618eb70d723b8404082850e3612bc31084051dea397465882c915fa0cf47238225031e0ba401489a3026a3ba46ca4ec39dea3adc35c8ee101020a1438d84af0c42101457e8e5d067a11e44728cb10592391c112818f05d200a44d181350bfe1fcc2b6847d02ba01bc1e5852f197e2b9c59c80c1114a242c3d08a691daa17b41108d5b1c8a28ec28187751dd2070c76c88451a6a34e457b8cc715763b0c4c68d510efa36f43e4801d008605ac593821d1a0204a46d7896d1baa35ac1c889910972324c6b7849d0cba256c4a1851104ca37f42994ef59d6e1ae47708081050a1c6c2578621080a070c57e860f09460e2c06f8479044a0cf40c782e90052268c75183909dc33ba477088fd0f2a070c75b80c1114a242c3d08a6915ce32fc59c8afd198e3bd46fd8e5d18e6183c2f684a304420e2c06f8225031e0ba449c8c690ff22cbc63e864b1c622dfa63eced91a722bf475b80c1114a242c3d08a691dc2) (q (ReplayFast.packedGroup 6 0x36a46f44df99bf21e0c47282090b6217fc7428c7b0fe6094c09f856d18ce11f472781c29b13362446b4c7b91ca31ec3f98c811035317e1cd87ba9d4b0f2c1424b5192222cb45a84db38a1a242c3b287a09bc333f41e0884c9583353c08f4e738cf60b4c24e8e7315822af46f04e739b6639ca77ac7dd10be103c77a4ecd8052316e1748c59831e37ce1128e479c8e037c1c58df305f231642518c5b0c1d37966f288e49a1f0e2c23c4df991ca37e46c24ef18df236de0548dc38b1e32d62a68d818d5a315e62b841f1b0132a60b78e9f9d3e32a472d8cb498b7396c19e4e9f9cba32a262bc0490f060f9c62b4dbb9b761e0c2d88b970591324e0e18b8f192536ee0e18b8f1b75315e63482c898cb1c9c63284c09d0b368c1644ac995923a1462b4ac9972a0b226c1c1c3171a324e73984b91925315e0e18b8d1b7532266448c569d9f2dac5b98ece9d7b3bbc75e85be9ddf3bbc6c18ac9157a38fa777cac51b8228b271fca6f192937066e08e3f01e2260c1cf4e3f9c7e236c45080f09c7f00044d0839e9b83370471f80010c6a0e7a71fc8db06ee03c26e0c0f103160e7a720cd69057131de6d18253172e2e543728a4f12ea31dc5164e17972239cc64984b903853b7667a82dd0a7137a66a2865896ff1ffc4c9802c9c632fd45f98d4f0b3538de6aa8bf717e2053469788689be7128c6f98e37125d31f65f68d651a72195405980571dda197a639c671072d396e5b98b7116da396a6fdcd6b0f35322e64582ac974f2e945d386109b2b30146048d9507c531e669e82649adf33b408d8b2d045d383670681c3097235bc32e8af7055936160e18bb7097236146b78c789bfb100c2504caf965a33b444e8403100208bc705ce0b0855378e07d8de29ddb387c0f24e798f3e342c4fb4e1d96ae1c5c49685849b5f2d0459d8b590ad2147a700ca4f0c0d3b561908ed49d1f281c3bc8b269bab250c437843c990721545344e8d8f42242a710ce21060d376e06087a11bb539b66a78bf317ea0bca75ecafb1ae604743d38a750bce039c4e280fb11c932a630784a30716037c112818f05d200a431c8935106a1ee4164871b195212bc2b186210d921012739c103093a23dc4ad8abb18ad39c66b4887f097a3b4a751cb431cb7396c630cc871af531966308c649c231e442034ebb8b6209226d6c2f1190315b4704ce090c4d3b566a58a6317361752748c4570f6a224c7484d7386fe1efc1564e1396ae0f0c0834d7d97de35144634ca796e6329c6be83069dd708242ff4c69972236ec0e14ca197de35140a289bc994726f43f64c6797762ee45db837f18ce328c4ba82ad18ee1efc6508a2c98c701cc66a888c98b330f461c827b18b235c46314df981f637e26c0cde511c9305e26e83ae9d031eac6f34e0d9916154c25c81c298df2ce46a28b2d19d212ac6374ed3890a34344e44b519a8a33b447c8ce70bc537c66f8844695ab34f456a83029cc7398c0ff4dbd8ff23692761cec301562c3c0e18eb70182229448587a114d221544dd8acf15ce2bf46de8b6916d62d4461e8e5d0f6a183c251838b1da6397430784a30716037c112818f05d203042438e0d1d02305a706c5ff1c1a0e42769ced3112610142268621098212bc6c0871b05921ee409a8c6896a336f476180ab161e3adc06088a512161e8453486b9159e2b9c57e833d1c8e08940c782e916a23b0c3c78d35159e1ae44228eb7038634fc2148b0f015636f4775804315fa0cf47238225031e0ba406088a512161e845348ae71576384c1c88d731daa121c6408dad1d76305a6d6cdad12da2f8c3f64c8195fa229448587a114d20cf455d8ae71ae63b543a4848711ca32046f68e47044a063c1748e111d76305a5a8c081050a1c6c1e584af0c42101423c838b0946183c76a8487182d38ce4b687ec9c2336b45b48b3915ee17fc4b68e110fe61fb4647856d17de1f6423e815d00de264425c8c931ade127432e895b0a2227dc296846f154a3ad432c87b51c6635c4756c27b0d4535ce6d688a512161e845348afd067a28942b18d7312da1fb45f18dad15fa0cf46b9896d0fda17fc7568b7716a138ce5bb8d6b0dde296c05e883119e22d5c20b4e139d861e3c69a8acf0d72211475b81c308522c3c6de8eeb00862bf419e8cbf10960fec3ec8c8f1c26356406088a512161e845348e47044a35cc76a82bb1d7e38ca709c5ff1c253bae06088a512161e845348afd067a289465f8e450e6a3bac23c84a3080a183c3108ed5095e0aec38d828501023a8c2ff88e50fe615b423e815d00de2bdc55d83911b5a38444c8896d191e12e43f68e710fb13a8e2ff8ea31ab239cc4a58ebe9d471f646478e110721305e3be8b5f08593ad65f7865902ae231a6decec301561e3c58784291a7e070c75b80c1108a1ae45678d3515ce32fc6de8e5d0c1e128c1c580df044a063c17480291d6a010c60b8e5d0c1e128c1c580df044a063c174802911ca2afc5dc8a2d15ee2edc32e8cbf15fa3a8c6ac8e5d0c1e128c1c580df044a30e422b8c591096139c1fd87d9191e284439182f10c4e01bc0ae847d0ada1fcc2ff8ebd0f7239b438d84af0c4210143648ecf18ea158c746853f0d460aec6414ea38102268c7518390982f305c72e860f09460e2c06f8225031e0ba401486391baa0e447068ea30f721c6c2578621080a1b242b18ca90592) (ReplayFast.packedGroup 6 0x20a828c5eb0505413e2f588ea9883056c4338c40981b056c2bf8c0ca09b056c35e504b82b62ada824c15b130d411e0ad863aa08b13743548132a08713740f18c0c97c313740928be0958f13744f08ac699fb13743e78cfca0831374084503f89ba2ac281ec4dd117940ee26e8040a07313741a8503789ba1db281ac39b061204ca819c39b04c540c61cd88b6a05f038c4788cda964f038c0b18b269613038c4418b089957038c18f8caaa05b038c517502b81c6089a5bac9fb11c22dd26e3c9fb0a16371a814c9fb0a51409e4fd8256a04b27ec3684d158afa093468a4bbd8afa15845de50238afa109456350218afa06dc67e501f8afa28a280ec57d1045406e2be81a4a03315f44d250178afa2962740c3c100463a0280ac3c10be63102809c3c1099204ca808c3c1069e3d8a807c3c10fa62ef2806c3c10ff62b1a805c3c1035940261e089b6a00f0f0427b4ef38d4e0c047794ef78d4e0e2477b50058d4e098458450038d4e00d2800c6a712a53ffe35387e09ffb1a9c2c44ffb8bee0e945ba4ff98bee005c66d4ff78bee186c5844ff58bee08fc6e34ff38bee253c6554ff18bee1fa27f7c5f7056d3fb62fb86e89fd717dc0a94fe98fb20a3c1884fe78fb2118426c4fe58fb228446474e01945a1b3c1f781769ce728b43678e011ce53f8e412896318813f86412801118193f7e41289db1a293f7641285a717c13f6e41282a517793f6641286c119f93f5e41288749fab20942464fd3904a06e27e8c8250db93f3e1408ef29f9b114c7794fcb90d6371a7e4c9691b8d3f1e0b38dc69f8b1dec6e34fc38e92371a7e0c0f316e93efe0ec8b749f7b15ec5ba4fbb8662336a7dcc503164d3ede0a78caa9f6b213c6554fb38ba632aa7d8c5ed19553ebe2958b089f5b12a47404fab92063a027d4c16118813e9e19a8c409f4b141c6204fa3817e04ca7d0c92317c13e7e52b8f629f3b06f45de4f9b93722ef27ccc08d158d3e5e3288cfc9f2b22bc50b4f9383da26ea7c8c8a501813556230813e992329d46484c898a3232225a5c9751913109c6444b7f9abe2dfa640ccf5190137ae69e8c6b1a1a37ac2e28b4a9dbb35a476e4e139aca384a70ecd651c3939de6af8e769b7f34f46df4ebf9aaa3afa6abcd570b513e3e6aa80029f1b359452a4f8b9aca1d427c4cd650dd53e1e6b283f69f0b35ac10d4f839abe01b27c0cd5f06b93dfe6a782f29efb353c25d4f7b9a9e20727bccd5905393dde69f87249eeb34e42b54f739a72270a7b8cd390cbd3dbe69c88ce9edb2cac4aa4f6b9ac21a527b4caed0a293d9e6a880749ecb34fc1f84d419a8204e27b1cb0b10f93d8669f80369ebf350449b4f5d9a82082a7adcd410b693d666b485389eaf2d841084f559aaa14227a9cd690fc53d466aa88689e9f35540b24f4d9aaa0cda7a5cd5f0e053d266af888a9e8f34f421e4f459a7a029a7a1cd5f0a653d066af8a729e7f355c4824f3d9aae043a79dcd5703e13ce66a584009e6f352c5314f359a96088a799cd4b00c13cc669e86969e5f352c2ea4ac7958e126a796cd6914f13cae6b5868c9e5335ac21c4f279ad21992792cd6901d93c8e69f8a969e4334fc1c04f1f9ab2193a78ecd5f15153c6e69e83029e33357c0fb4f179abe165278acd5f07993c4e6aa81d09e2335a41b04f0f9ad21c22786cd4f08c53c2e6b281069e1335942c24f079ad6251a782cd5f0e393c0e6af802c9e0335442b74eff9a96187277ecd6510013bee5a388c89df334e44c64ef7961622ea779cb791055380e6a888d29b2b34140424c9b9a961d726cdcd6500ad37b669a85569d6334e40e34e8196f22a02727cced1c9d36965fc8d5b12e531fe58585111a3a110c0c885c51bd621f463f838c9bd32fbc6f44d6f9a8a35ba650cbe9194132ae59c82209daf347476b4dcf9a96373a75acd451d69394e6aa8e529c33355470c4ed39ad23b4a64ecd3d1cf1340e5d58d029b8f33bc6e34c639ad2318a6f8cd5511ba33642bb4dc59aca37126cfcbef1b3d35c668e8dea98eb3b3c63a4dc19b821022652cd5516762cfc1c98cc30aed36b65f78d1d1bd132166428dad0ac632941214d779aca0d32642cd6511b230d46428d771ae21ed46f88c9d19562d643d582d708063692655cde51b02070c6048cab11b23a040608eb11be230d46428d771ae21ed46f68d65176e32c420286211b361df43fc83791662100c5f2869f102a326c5aa8d949b4b1fe46d24e81976e32c42028621095e2a1c3be8c9d1be235945ac87ab0b0a2cc43fc8da4993b37c461a8c851aee35c43da8bb71962101431084af0d8a36943fc8b31193a0304543877d16b23a0264ec1c3193a0e42651c16b1316242a6f8c1311b2936b63af8b31103e23645db8c09180a2d646f3820502620f8c6ca85631b5a0304452890b0f4229a442a8a2513760cf40858e5b12f536b60e18c9d0721329665a8bb71962101431081c31722045c40a87a1114a29a40608a250412239419e85ff0fe636b46524c9b9062137c6918bf317ea128464d8d51103e35ac44e82430fda04f40c8881d1be2328a76fc4dd0c51399669e865f00260ebc1cd84dd0a5a17944fb8bc9111532066aa89c1094e2ad2727cd4500d609bc2f14c679ac2204a71bcd011c6d35ce63b85bf1ae60bc40e14c7b9a8220e2742cd41099d36a65f68aa50cae2e5c5ca8bef06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea43078e57229235fc8a68e21184e452a8a6cecf16563764687860f1d3233ec72b8c0718ca388441790b2a2971c5c62e4c0f9bb2183c72b8c651656358460791091a1d45266ec860f1cae31945958c2b1852343c62e90ad826244227d4cc071d31304e4a08dd90c1e395c6328ecf17ae2cac66f8c2d188e304c7d490ad1a1e07148598d61105e3e244048e20a28f2bf45818e6b1915451666e8d1d1a3245046548b2d22870f4484e51419d823aa289fcbb7202944f63589010a277385c6c18c931fb144e67928dd31aed44de8398fe513ca322a89acbe70caa366a899cd6b226231745f386551f1944c644e81f318c144be6ef8e8d0d9239242028df9225b38b47304ddd9cd6322a734d073191537ce6f981e10e7639a262bcc57001e15a46ee4cb7996e315a895d075191d44a674a8e58a1f733e487d512790960874892cca31bbd448e33a8f14a24341d46d8511f9c5a3e44833800f194544768368db0a23341d488c511b9dc641cc57b8c8aa233323c8888fe4a22f355454a906d15ee41ba88acabf1586444e5379086a2232bdc7354ef199063bc47468f911bf1443e49690b2a21b28ec5af86bb0a363f0c66a90a0a217192c6e3510999f642ca883c7c9220b2bac216510387863f0a74dc53f1d3544065a190651bfd43fe6ba8b6f1af543f674c9062a1f73e3c75f84831aa543e66d58df6a1ef3e448784e7d947614fc8168d751d5a00946788fcaa1c338e463b90e1152a2bf48384f959cb2435686a8b7316e22db47ca8e95186e30ec73e50f596762cf478c874d1e2d43ce57e9073191543c61048e870bfe43be70790d89fc331dc7f050e7a1ce35fa876cafd19164384581906d1b6231dc71c8e6b21d717fc70750e99c1238e486f50dd96e22db4739cead1d4e439e61a8d7aa1cb43845828b0315fa43948738b0515fa2ecc10a85c51ce63b0486e8db0a1cf0a548368db1172543968708b0315fa438c8708a95160a2bf45d9814520e239ca5c9ce7317261b3c372817697272e3c5c98c94a1c741b464750e198e63bd286fc5ff1d5143767079074a1b705f45928978a1b32bf46b950d7a0ea36c26b6cb07160a37041168d6ca1ab2dc45b6853f1d11434e8698b0516062bf483a8e6b176a2ecc71f8db11b71434e57e8c8aa1a336e471f4e659abe250c7324c8980d213ec4ad8a2d0d9e0a3c41f874b191135b653780691ad93aae5f58d5f1d552d2e03484fb12b628b41f78b4aa19f01a427d895b0d9e01446444dd59a7a34646ea50cd99da35141e885e29dcf35945f38ee6991b30a45f38c8c9df733243c8800d1df5432e56d879100963da2864ccc90bd62a9c77d4e5596ee056c5048e54a18f332c07189490de1431666489fb07563bea861cccb13f6173c37850c1986615f44d780d2a17f332c353805b0de142f666485f70e723bea85dcb77104a130c72a4f6d904a13c47b650b9986620943e380d2a16f33240ee8efaa16b33241c78efaa16733240e68efaa1632ddc05c8e54a15f2ddc3528e54a15b214c7b64d3b8d8e3db273cc2151a7a1e2c2888e789dbb33ac76e4e7188b222047384daf8f562ba46d74ee19a8a210c7704bad975a34ec35550ab985e359c31650a9985e359c13c4e8b985e3a2a853cd4711cd39ee5a08e7aa14b2cec6ad88b0a14733b46a28768a14333b46a2806aa13f33b46a2840aa13b33b46a2822ea13733b46a285e2a13335145f78566a12f35145f789bca12b350c11450939a8a2fbc0df50919ac60ef2847cd5d17f618fa846cd5d17f60a32845cd37174a14d2844cd5b17f2094267fcbf91ab61e226a6cbf51a9a2ffc1504d539aa62bd451c4aed95da13742cc8cfea10f01a427d895b0dca2d2a681ccc5104a1e04681508595da20941ea8cfea10733142fe8d02a1032bb448a8cfe9a53351c5f88d289a4b351c5f88d249a4f351c5f88d269b432d046d04f5799be17ac0a08f569b2b2d1c0ad896b1b2941fe5a384dd0bf6365283ecb470736091c6ca507b968e20943bf8d94a0f32d1c20e8d94a0ef2d1c0b68d94995323940ef8ca90ce21d026f1c8e51bc6077a639c8e5195231ca70ac3911c2a103c29b4c918722324407385e69cd7070c735865c9dc73b8c0e14ef59dea070a83ac1c305e20dfa839c1c30972154a838c2ad0fb2190c26c4c8f855a1f643df8c8ea0df0ab4321813e9c0b38141834e4387c6010c40188c29a1f0f8c19e8e431a1d3aee1f180431c861cd26facdf507c537fe6ff83e29b6f0cf42868db7144a0192722c33d0086391423c4dd9867a128c6874e499c920cf2778cef1064e0cf273fc16b048637cc73f4cb582d6090c65a898b022d370e6e1826702d5399e0b58df31ccd316662c869904853ace1218eb31969316e164877d18b60f2c6ec4ecd8592020476689a30269379616487ed1d76379271cc2c91c7204d2836c0330cb939f673e84569d5b3ab405e4e479c8e176c286506b8eca1432752c77d0102316c75250698efa020462b8a8708b5419e3be8a87018136066c083790ef9377e0408ddf18ad3b264978ec904093176497883118ba171a72cce59125d41964bd82049d333a6410250638086128c39a4e9f808623f44614ec19d3e3b025a2c79114562d12830c7910835417e3c880fca0bb1e44215505b8f22015282cc79114c9336e2f583b719b5415e2f58236a0ab17ac33150538bd6) (ReplayFast.packedGroup 6 0x41b451d8c0b220230f461c90ef1c1245948af8e9516d23cf414a9141232a465c6de4b199af635d458c8ec1052a467c0868a7f0136328c835901b1d592c6651d8c3d1872465458c91970d76364a79ece8d1d721b242028e2d21da39246398ef518722fec605916522be440474a8d5918ee2fdc5f88b91233e043453f809b194641ac753901b9c3213141ef901b1ca23cf465682f7175946be8d482091f223a3475c86c9080a38b48768e4918e63bd48d38c0b22ca457c8808e9518ee46647608295233e32e48cd9066a33328ec61e8c39232a46628d6cc3d187246ae8d08e04a35317fc70b8ea91c9946868d08d7ea1df31dc8d28d86a33b31a48d38e8d1f2243c46fc82151d5246048ce51a7a34e2edc8778e48a34f31dc6c38ea91c1246967358af72241468e7538ead23432da46bd519f952a41c47f38af720d946767248e8d18ee3f9c6d88cb91b02466e5758a191f6146668cc909f21462c845968cd31f6228646c95199a32a28ec8cc9195139628ec5758a191f623c0c66c8cd3171642846bd8b23229a35d28cccd93165a046c8508d7b19aa334c6ba80d51f622c947e15197965a244484f4b19a32a272c51d8f030cea2c646bd909f214635d45918cd51f8546562c58371232735ec6ba519198d243c46fc8d5917ee2fc40868a7f21ee36dc8c7ce19195a39441ef518d981230148bd518b97e62fc479c84d71e5d46265ac875f1bcd36466c88f34a30f14fc2c583711d11461675c8c09180a162c1b88ea31d3237d26edcddb0411460e5729066a303382483a517f95a62d2a8becb971b462e44867ce01157e2b0c56290cea2f72d0c8bcce991be945de60490fca2eb397c69a8dcea2e7395c632877522d236f28b8ce0922df3e448b6ceeb1d5143de658840518d2370c65190f71c9145ae3aa8b4aa2d32cbc8b3c1371df144068b28c09180a440274fd1651812419474f516598d2320c7788e8d21ed458e56a916181a208b28afcf9318123b2279ecbf717e63cf28aecbb517663f628adcc011be945667678c870c1d455e72d860ea2ab2cd48a08e4c992729bc0348dc1204144165889104a29b1aec2c58fc2a2a73c9c8a98d2f0e6e399c8a6913a9b0739346c18c9320e638fc6c38db8a2a73c9c6668d2f1c66399c71c5151800a15cc762913b1c9a450468f8ccc981f29bc6398c0f0b86250489d8dcd1da61d647338e390bfe3aa47264c0f9f121f7c70a91211dde445484385c917252e9e8a78a6f1bb2183c72b8fa91d9e452c6878b2b18ca07147748cf7216620bc7108e0516d235ec0988c5d10123a64510859f1ac245245eb8cb11aa211247c48e450b86250489d8dcd1da61d647338e390bfe3aa4726514f9bb2183c8a58d0f1656395c63281c51d9e3ea47748cf72166121c574914f0c962e9a8a7cdd90c1e452c6878b2b1cae31940e28ecf1f523ba467b90b3026231747028b691af63a64510882f1c42167c6b0914917ae32c48a786bb1c8a0b7c55f8c730d72034470a8c0f1da61d1c6e88f890fbe44845c9514f95d237648a58d0f038a183c72b8c65090e2cac7d48ecf229e2ba46ec914b1a1e07143078e5718ca121c5958cf721660b9c216514f9afe30a421687ab18b9304e4a08dcd1da6303e18d87591fca399c839914d9c72437c7264ee99cae319446c8b2b1afe3a8c6148dbd18ba2cc43d581311bf934567438daaa29337648a58d0f0c1e395c63282bb090e2cac7d48ecf138245246bf846919f2442468a84691382330488384ad1d7d34568608ecf1bb23ea43078e57138245246bf846918ca0aec68a8ee91bb23ea4767860f1cae38144e091491afe2da46bd8b2b08d2319467c8fc3229a452c74c859f1a1e44240988c5d144235ac607848718e635642c384ad1da639142168dcd15ca304c3ef8e1522422e4a68acebf197a3ba46868dd91f523b3c3078e571c0a27048a48d7f16d235ec595846918ca33e47e1914d1d32167c6b58c0f17ae31cc68a800b0e8e3334769914f1d82162c722831b191e385483a514f9d52322c7269072974f0b9c21650c195ea2bbc7c74d159dd234346ec8fa91d9e183c72b8e05138245246bf8b691af62cac2348c6519f23f0c8a6914b1d32167c6879109026231745108d6b181e121c5ef8bd718e6305c6e88f891c2a354483a842d15ca323c6459121172617a43ef8e450b1641cc72691410a620a546668aa5071a37348058e811da6017469a908d0d3e3dba666c53121313ba66ec8fa91d9e183c72b8e05138245246bf8b691af62cac2348c6519f23f0c8a6914b1d32167c6879109026231745108d6b181e0aec6398cb11dd2356475f8cc3198232f45378ccd1a42385483a8c8e999b3c9c3a38005039640e46664ee99bb23ea4767860f1cae38144e091491afe2da46bd8b2b08d2319467c8fc3229a452c74c859f1a1e44240988c5d144235ac607848717ae31cc7748d1f1c2a3b4c83a87470ae635546e88f891aa2441c2168adb15ca2ba4537913b1c9a45042c58e450fbe433c561912117253ba66ec860f1656395c63289c12296343c884813118ba3b3c7d491491afe11a467c8fc3229a35ac7028b691af6303c15d848717ae32c47928747000a072c6e890391dd228847c48d51085a2ba45378ccd0d263afa666cbdd17b62f5c6628ccd1a2a2ebc8608de10dfa1c345d3514b98023a628a6cecf1bb2)) (q (ReplayFast.packedGroup 6 0x31c48c8cf7b04ea3a4c69a8f34975b2eb48c891c521c231cc6aa8e1520e9438657e8c0b22ca457c8708e9518ee45f45998ae322fe1dd437d876714d6319459490251cae382483a90ef16ea3f9c4a18e9f230e428484f8cd31fe6035450c8eaf0236364a5bad02515fa32e46738ff32142393c5be8b74a38f38646ad901b20cd471663991c398ee385489051839cb6397472451739286397465884051c5a41b48c19172a38331cc77a518f8b921ae41165191a32231cc70a516b908a45aa8dfc6551ef9440e2a283c3120e39ca8cec75f1e152ca68b2915f18ca435472b8ea91d7217fc1048f911d1a392461c8c3d1d354646605916522be2eb48708e951ab231a463b90d920ea44848778d55176e2f0c5df8bc522fa2b8c8c88bad20ea35548be8c7722421dd48bf8b2f1b79464629f8c651cae3ae47248e8d1f22082471985c510863f9c74f8cb914fe026c8c88db71d5a356c6568d1f1fe61e645358ec522fe2ca459b909906a639ba870d16518d231dc6048c0516e62d0c880918d1d32397472b8e4918ca3a343ba8f91041217fc7548e0920ea44848778d5522fa45fc5998b2f1c66364c2e28fe71972210c8cd8e42a2ff2b8c57d8af9172e2e4477c8ed922fd2eb68b28c09180a2eb472d8e5d1cae31948708b43231a3a647248e8d1f2208242ff8ea91c1243bc26f919d1c8543865d68e5718e63bd472e8cb1080a38b463288d91cb6356463b8c0b172e2e5470290e1190e35ec8818e091d5217fc1048f911d1a39248df8bad1cb6397472b8c0b21c238146438d7b2206382475485ff04123e447468e4918e63bd463b8b25231e2eb472d8e5d1cae302c8708e05190e35ec8818e091d5217fc1048f911d1a39246328a3b230a46ec6de51bfa28246bc0a28295036a31747cd919f22ee397c4f68e61231636f48338d6108062cc48decb591bcd46ee59691b98236427a592ce57181638146438d7b18ca28ec6738e4f165a36f2881ce5718ca28ec72e8cb1080a31dc89090ef2352137c0a2910319ce393c5968dbca20732e47168c691d8238cc1048f911d1a469c8bb919b20cd43866058bad1cae38146328e5d1cb62da46bd91b721c232c42028e2d18ca31a463b91af1c12448487791a921ee051471990670411438662e90e116ae38246348c771812301489090ef09be05147608e3304123e4474691a722ee03548818cf722f143866398ef5196210146ac8c7718162e5c5ca8ea9228217fc0a28295036a08247ce919f1f22412c7468e4922ee043453f809b194641ac7108d2f123a347c3448e40a35f31cc77a8cb1080a38b46ac8c7718162e5c5ca8ea9228217fc0a28295036a08247cd919f1f22397c7468e4922ee27b404d8e61235e38828dbd1b7165a36f28dbce5718e63bd454a8c65147631dc8db8d5b21c2428484f8cd519a6339c7e18b2516be3ec46c98db120e2244410a906ca36f395c6328a3b1cba396c63b91b7072a46e46398c6514763e447468e4922ee162c8508ce71c2a46a28dcc2090bfe3aa47049121235232e467390a10b162df48bb8fb11c922bac7468d80a36f302c72b8e0516d235ec6398ef518ca28ec72e8cb1080a356463b8b9717ee2e545f891b7237231cc6328a3b0b1642846738e15235146e68bb864709be43bc807919f1c120f7c2068ce71d52386485085ff1ad608247c18f91041a3a34651889720d546de72b8c651476397472d8c771c923a347c882090bfe3aa47049075224243bc10a8fe719ce32e48508b7d1f622bac6c050f78c96406a870ce5718e63bd46328e5d1cb631dc2c590e118e63bd465884051c5a28ec63b90f71c123aa42ff82091f223a34724917709be419c80d8db120da2d446de50f798ee44848778cb909be3ec48bb8aeb1c923a346c050e1a352382475485ff04123e447468e49231f45dc689c64709be467a8d4cc7720ea43bc10a8fe6975b35648b2915f18ee302c5fb8bf11d7244043648e95080a38b45d68eb90d92101471691a917f2344c8d48d5b17f22efc10a8bc5028a463c75c86c9080a38b4605916522be440474a8d5918d2469c72485ff1d822cf465390f121c243544f68a7f0136272c730906b21ba3c0c656880b013e43dc737518f9d1a3e4410485ff231d344e87690ef1c9238247468f91041217fc7544bad9d3e0e5432381b509be43b48778e09175a31cc8a08ef5233e3aa467385ff04123e447468e4917f630e461e8e9b147646cc6bd8d75236242846b580251f063ab42f2876b1cbe363c70c8ca3100e44bc8c583c91a2546d62348cf91f8546ce6738e4f23632cb46de4d13981645948af8d131d292eb626f90ef1c121b242028e2d21da2fe47248e8d1f2208242ff8ea8a03732e45758fb09a2742847278d7b1c0a35d40f98e6e9a232d7c7e14be197ee2fc4005873717c2363c6888d131ea12c666698fb0a31f385c7548e4ca1ef397c8d7c3c9231546a675c86c9080a38b46ac8bf717e246a41048f911d1a46bc5db8bbf042a2f1472490e1021a29fc87b918f20d546be8d482091f223a3475c86c9080a38b4605916522be440474a90ed1c9230e461e8e9b235208247c88e8d1d721b242028e2d21da39246398ef5187a30e45fd91a7181645948af91011d2a356463b8bf717e22e448d78db120da2c648d482091f223a3475c86c9080a38b48768e4918e63bd463b91af1b62) (ReplayFast.packedGroup 6 0x3ae472e8cb1080a38b48e08a9518ee2e5c5ca91211b6241bc7cd900f1c1245f472f81fd1d523d842ff861f041245cc6a88d35153647228b9ceb9238245ca8d9cce91c9e42846bd8025190d473663491cd15fa46cc8c88bad1bb643bc721916f1c11390e72191912366473a721cc0b22ca457c74a90ef1c122ca47218bad0d9210148c891b3239a2bf48e08c771f223a348d38e4923063b045fc8e9f052a3cf48cf90f71d41390e10485ff1d51376e5db81451bb52eb68c891b3239a2bf45d68eb9231a397472b8cb1080a38b48e791771c8638248d78ea918ba17fc31590670411390e5d691cd2366464475c91cf22ee031c72e8cb1080a38b472b8c6518d243bc8d48145203638cc8338208a39f06d426f91411c1243ba8c8d1b3239a2bf48b28c69181230148c88b43220246348b78e991c1243bc8e78b1f1c8546468e68afd175a46446e18bbf1c1246e47048af715f247045cb8da320da355470091d1041217fc7544bbf9b8646448d991cd15fa2eb46a88d5918d231dc83a90ef1aaa2edc5df8bc51c923a347c882091c6617147f38e5b1d3e261453f912f1b6e45d404f8caca3732edc8eece491d52475674691d50bfd474636484051c5a3e4474691831d3e264c8334e5b99722bf47248e8d15f2368c5cb8e0115c6395c6328fb11ab6396c6c04dc3a322302c8b2915f1d2a46cc8e68af715f22bf45d68d511ab247046348c77172e2fdc5f88da3239e43bc8368e091aaa2ca47008ae31b863e448e88e8d1d82469a6e1c2091bf238cc72489ad1d1a467c65c8fb11ab620448979175124e360470c87c91b85473e5db88431bb739246ed8e32a3ab3e441045191a366473457c8bad1aa235648e08a9518162e5c5fb8bf11b463ae472e8e57196231942028e2d23223ae472e91b3239a2bdc5d691c123aa382475491410bfe210c104906d239e47728ead1b3239a2be46348b971b4641d48778d551086380471991d5041146468bb8985018e2c7c7048ea9228217fc1048f911cc23a348c88bbf178a17148ba8927013e32b48358715133229fc7108ca31fd234bc7008f5115c633147d851919cba35445cb8b9522ea3e6a58fcbad018e395c63291b3239a2be463b8e17172e368c83a90ef1aaa38045718fb119723f9c2e291411c9947766aa917ca367473459c8bad22ca302460291b316c22d0c5b3910122de3a6472b8e0918ca43bc51d91dd2352137c65c8ce71c863eec0d48b1f214147768d9916f1c1241d46aa91cd21de44048c691831cba2be457e8bad172e368c7008811225e35446ac91dd2322048475951b3a366473457e91b9164a37e47248e8d1b0146ce59282090bfe473457e91b91bf239245d691b3236e3a7c8eb8d510b3a3acc73a8ea91c1139d66ac8bf317ea43bc8d48bbf178a2f0453f8f7b1b6e09d473a8cac964b473457e91b9175a46cc8db8e9f03521b242028e2d181645948af8e951f223a347248c39187a3a6c51d8b2519a646c48504b25a336419a8dbd1b923ae46dc8c18b251d1a45c48d451b3a3721b242028e2d23ae302c8b2915f1d2a473457e84df1a2643bc7048b291d5228ec2ff82091f223a347248c39187a46cc6bd8d7521ee419a8dcd1d7239a2eb46058eb91cae46dc6328e05190e2c9451d8d7b1a2645dc0d480c72372334c6b78dbca373466c7d88d93164246e2689d1c11a2631da8ebd1cd15fa475c5d691d91bf247748e68afd23ae2eb48ec8df91c9208242ff918123b644bc57c8da3172e38046a88d5902423acc8c890ef1d5238228efce8d1b0147767248e8d1b0146465f98bf517e22f145e09190a3b720445d651819aaa3aa48c051d98d9210146058af715f22bf46ac91c1172e368c7c88e8d1c922edc5fd91ad20da35547008811225e38b48338f911aa245948af8197024239bc6388bf317e2195473682751d2634d479a51c797e62fc469a8f34a3af473475c8e5718ca2eb48eb91770352031c58c917d1aaa41d46398e14963328ec5998ae3163242828ebceb9239a475c75c8e5d196210147168e5718ca473457b8bad1aa235648e08a9517ee2fc47c88e8d238e397465884051c5a473457d8af715f22eb46a88d5923822fcc5cb8b9517e2368c4a1906d1f36355472f8e01231e398469a8f34a38f474c8368bbf178a471c5e08bc5177e3e447468eb91cba32c42028e2d175a35446ac91c1152a2fcc5fa91d9239a2bec57c918ea3b345f47f483bf20d632b404f8edf1ef631c40fd9066a38f39848ba8927013e32b483591d522fa3fa444b91c71945475e10485ff1d52382483a90ef1286474a8eaceb91cba32c42028e2d175a35645ba9066a3a7395c6328a3b1816381457c8c77172e368c6aa8fe71c0232e46738b3315c63ec48508e4f16fa31828b7d101231a460c746916ea3a33e4474686c9080a38b46a8884307ae43b47248bf917f63e0c2f2917520ce09dc89751cf996210147168d511ab22e5c5ca88431f3645d4730827720cd396e72b8e5b1aa235646058bf317ee2fc40cb8277132631748bb9183225e45d449387471c32370c16e88971c4236dc68f835307923cbc7698f25064224746958fe2a39b31dc8908c731c29472e44e81f3232547165e08bc51f223ae436484051c5a35445f98bf517e209dc09091c51cc147266e78e6096eb2f045e28f911c5a35445f98bf517e209dc0908e61238b))) (q (q (ReplayFast.packedGroup 6 0x4c46f3519197c637a28eac4350a4a4682594cc731c2945b626a8f48a3533ae472b8c6511b230246028f09026245e28e6cb2f1aa21dc477c883718e1473e06a8b571f8531862a283c318c143868708afd239e47348d486c9080a38b48b68e8d1c92419c6fc516d9f2245b28d4d0e1235232e48e68c0b22ca457c8b78e951652473c8ea8c7323222bdc63b8d8723363a7c26f8e151cd547367268e16a353473c8c891a91c12473487091cf232246a47048eb3234e302c8b2915f22de3a5468991d51d3e477c5948a3b2336334c8508b2d1b79473636484051c5a3aa42ff90670411477e57e8ea90bfe08247c88e8d1c9230e48ef51cfa1c23ae472e8e57196231942028e2d239e473465c919b238a3aa42ff9067041147168e78eb91cae319487091cd1972466c6c98e5d196210147168a3b232231a470490ef028a47148c890e11c1243bc0a28eb91cae31948e68cb9239e466c72e8cb1080a38b463491851c66419c10451c5a38638cc8338208a39b473c75c8e5d196210147168e5718ca272c51d8c0b231a38148709191239a46a47048ea90bfe08247599141230a46ec78a9067214728ec8cd8cd919a642848518b23171644be8a68c609d67470463b8145052a467a8e7ceb91cba32c42028e2d1cae319451d82391816463470290e115f62bdc57c9191239a31dc6c3917709be344c8e78e6b1972339c7048dbd15aa3aa4596822d0bfe393c57382091af63ec4833864b190d438663b912118e638525e0c5450786464a790c09d030a0d4c8d151df987a46527b0c159204a1a6c78e8f050cea1aec75751bf97e62fd405991bea3872cb467390a0a32346448e18afd1ec2477c57e86c9080a38b47468e4920ce37e28efcf911bf239248ef51c398e6470a8c8cf6118ee464457e8af915f63c845db8e491d1a3e4410485ff23023aa48be8e0920ea2f042e2916b1fcd2f06790919115fa3d845db8e491d1a3e4410485ff1d52382483a918122fa2f045e28afb15f231dc5f98bf5234e43846a88993024209dc759912f1ef609d474991c515d6250c74f8e5718ca471c5d68cb6a38b45ac7f34bad99821f247d84f21a3222bdc63b8d871cd631cc70a51838256412c79251919ec247348b2915f18ee302c8c8917d23062edc8908e0922de3a548ea8b2913963c8463b918322423824605916522be45bc74a8b291ec247545db919122fa1b242028e2d239a470454a8bad132609dc74f894320e2339c75485ff04123e4473091c51d1a0fec7248ca3160a2c1c8e44bad98ee44847048c0b22ca457c8b78e951652272c11c877523aa2edc5729191239a470454a8bad20e2250c74f90f51c923a347c882090bfe3aa2790cf211d3e264c6ed8e491d1a3e4410485ff1d5144062718eca975b2ccc6738bad15e22bbc78d51839ec246448be918304ee04844c98d510d92101471691c1152a31dc5f98b97172a2fc488091d51d3e36c4876906d225e2bfc5808d3522d641c430f8f3508e621446ce8e431f2237e45de51019c1235ca721c6c9080a2fcc5fa8e8d18e239245fd8f7b0e0a3dfa8c1d1831f2208242ff8ea918ee382489051839ec246448be8ae5238245948af8c7718163a348c18e432202382474a8b290eea36c483691691b79376e59e8b3b1e31390e8908c76a34f31a47608e3304123e448d38e8ca3ab460c8ea8ea8a323470454a906e9ec331dc75c8e5d1ec2464457c8afb1c86376c8be8b751e7a17147508cb1080a38b48334ea1841217fc7548e0920ea45ac7f34f3d9d72397465884051c5a31a4719906704112dd6721919115ee3ae472e8cb1080a38b463b8d871cd6382475485ff20ce08226edceb91cba32c42028e2d230217fc83382089c87390c6a891911ec23ae472e8cb1080a395c632918d238231dc6058b97172a376c8be89930242065c8bb8c5d16ea210c4d683d71f363e748cf8dd1203643dc6ad87c91afe32346148e551a6632d25bace431ec246446ed917d132645dc13b8eb91cba32c42028e2d1cae31946348c771c6645041048e091f22398483a90ef16ea250c1fd8fe719461f2480d4ddb95ee3ae472b8c6523822a546aa918120da3b0442185c522ee3fa4569ccb92335390e8c88afb15f23d8475c8e5718ca1dd47218ae315a63ae472b8c650eea470454a8ddb1e7a466c65c8ea10b8a3fa48bf8b2f1b793a86760918122fe2cbc6de4f3d9bb63ae472b8c650eea45dc4218ec1230245fc5978dbc95a7364c5978ef91db22b4c1164e43a3222bdc7b08eb91cba32c42028e2d1cae31948e08a9522fa35548c0906d0bfe3b0410488430b8a45dc7f48cb92336419a6edcaf71d72395c6328775238241b46aa917f165e36f28c8cc77232244825d6cef915ba45aa8c8cc731c2945ae5cb8b9122d5472611c8cbd108a2b541164f2198ee210c89091411c113d8675c8e5718ca28ec605918d1c0a3d848bb91851e4246ec58c917d1aaa45cc83a4f2198ee44846398e14a2e731cc70a51bb81aa28646438d93237635ea7b0cf61128645cc63b8f21224145ce75c918d23a641d46398e149e4331cc70a4f619a8a3ae472e8cb1080a38b48c691c118ee361c5cb8b951ec22be457b8afb20da39ac7cd900f1aaa474c7048e5f03fa43848be8ea91e4235442ff861f0412463c7308d351b9d3d866a28eb91cba2e5c5ca8f61201e07f47904f619a8a) (ReplayFast.packedGroup 6 0x3ae472b8c6523be2eb469d8be51b7a45dc87087df1792395475c8e5718ca477c5d68dbd22ee28ec72e8cb1080a302c8c68e0518ee2cb48d791b3190e38846bd87590636393c6518ce71f2243ac7f34e55a2c6344c5ba831317be3e3440282db212e002c60b8d351ee12f268bb8d3b0fbe3ae472b8c6523be2eb45758be51b7a3974658840521c231dc6058bc922ee34ec3ef91df15d636f475c8e5718ca28ec605918d1c0a438459691af2366321c6bf8e211af630a46958e4f19a63ec46ad8e549793370c6898b7509fe0c4c5ef8f491e863e345e48d5b0546406c7d38fe711e63baa731c03f1a6642c28b1cd5923be2bec57c91771d72397465884051c5a395c6328239231a31a463b8c0b228238cc704820920ea3e446518759043a0fec7108fe71cc233ac65c9162a1d7082487590749dd741d46518e091f223bac7544dc39d72395c63291df175a34ec5f291771cba32c420290e118d231dc5fb8bf1228238cc704820920ea43bc7c8869f1946370c7f3901b1ab63d0c7318e189b873ae472e8c0b17ee2fc46808dc3098a13fc7a88f491a6613547d34dc39b2e34d47b84e559e8639544ae4d3b9b7a477c8bb8eb91cba32c42028e2d1cae31943ba90e118d22fcc5fa8d3b1b86419c6c082090bfe4604754917d177e3824597907521de2c7c75c8e5d196210147168dc320ce08242ff8ea91c1241d48ef918122fa2bec57c917718ee45d48c79069109645aa8bacbe723be3ae472e8cb1080a38b46e19067041217fc7548e0921de46048be8d3b15f62be48708c6922ea463475c8e5d196210147168dc320ce08242ff8ea91c1241d46de91df230245f45978ae31cae31946c08d3b15f62be48bb8a3b1816381487091b323a638845c88ca31c6e249c72f91c7231e41a28bace330322425c8c7800b22ea41a258fcc5d016a31c409e86251ef606546ce840d1e922c7c7198be31a2545ae8b58fe6963f477c8bb8eb91cae319451d8c0b231a38148d98eb323a52e466328cc11f62356c14c8f431afe25746148d2b1ca9370e69d8dbd23be2bdc8bb8eb91cba32c42028e2d1cae31943ba90e123822eb46e18b911b8634ec6de91df22ee3ae48708be7163e45fc6aa8b2920e945fe8be8b2f22fe44cc68990a8a2ff395c6328bad1cba32c42028e2d0eea31a47608e33230208248be917f1f2209dc7128ca2972331745c88d55230241b42ff8ec1032208245f190971f2232dc0058ca31cc20fec8ba4b91a2fa065c5df51339cae31945d687751cba32c4202917d22fe048413b8c71196a0fec6ef50a98626065475c8e5d181619546468e6d127a3e9a58fcdc31b7a2c7c597917d230242a47604b1f97ce370c75c8e5718ca477c5d68aeb1a7645dc3ba8e5d1962101487091c118ee302c58f8d13215213fc8be917f1e9204845e48f431ab6406c8cf84d5027a3e9c4798cb4963f477c8bb8eb91cae31943ba8e5d196210148708c6917e62fd48a08ec11c6638248c0820921de45f48bf8f91024231c432a813d0c4a2c7c7be4bc9a3be45dc75c8e5718ca39748708b97172a34746d68eab0e6e2a946ad8fdb193e3ec45e48cc51e8d2c7e7138f489b873ae472b8c6523be2eb45758d3b1b7a45dc51d8e5d19621014605918d1c0a43845968dc3235e2c7c8d98c871afe45f47108d7b0242065c695811b1c9e317484f8cd318523ec46ad90bb0ed6170c7a191330eb232d269dcdbd23be3ae472e8cb1080a38b472b8c650eea35445df91810bfe082483391df1aa2370c75c8e5718ca1dd46de8bbf23023b045f190e123822bdc6aa906d0322425c0058aed1a2613142ff82091f222fbc59c91771cba32c42028e2d17ee2fc46028aeb175a328c69d91df1d72395c63287751b7a35445df91810bfe08247c88e5d196210145d68ca315d6370c7608afb15f245dc7168239231a470454a8c0b172e2e4451a91cd1cc242a46ac821d0eb23fa47108cb919d6322269dcc5d196e2d645988e6107f638646ad88f31f6234ec66b8be116363ee2644cad501a23222854d1df230217fc1048f911d72397465884051cae31945d68ca317c643848e08af71aaa41b40c89097154a327c68984c522ee2a546058bf717e238646ad88f320363e9c7f48d1d23be2bac03b84ff009e13148bb8eb91cae31948c690e1181230d464382a309aa192c7d68f4b1f6233fc6628e3721512eb65758baca15337547a3834121512efe8be8b2f22fd370e6de91df1d72395c6328775165a45fc58fcd5520ea31cc70a51af95d636f45968b391476192c5af8fb119ae334c7dc8129213545fe8bf917c9d4325f44f791a09e7b35ac75c8e5718ca28ec605918d1c0a2cb48d9909f1c42046c16f8d7a96eb2dd434f81911b163dca5baceb91cba2e5c5ca8f9b1f3a305c6cc8f73094a425a6c5cd8b212d390e3ef8bed1a721a7c7324ea396b23ae472b8c6511b230246028b311d3237d44968cf321663c2477e88bf08063f0c75150f58f5646a28e4c7171f852c166e68e4098a331447a44cb79d7231746de8b3116b2395c63288d9181230143d591a91d3237d409881c51bfa42cc5bd8ea29d3f36f475c8e5d196210147168e5718ca23646048c051f223984638875f1d323a7c6fa51c5905e45e28efcc77224231cc70a51d5a3aa3812689ceb91cba2e5c5ca8ec5177a469e0c890969d670c6c7104e9f96aa)) (q (ReplayFast.packedGroup 6 0x397465884051c5a395c6328c6918ee38cc8a082091c123e4473090752242466c5d6901b198a328c7f3894b1d3e0d1c4938e5f1b9d394672891631b7939468708d6b1a763ae472b8c6513963974658840518d231dc7199141041238247c89075224243bc746919b14322eb46628cb91e0a3c0c6518fe71ab2357417e8e9f20d60f7c1a08e51195947068e08b7504123ae472e8cb1080a38b483351c19a7647044c9917d22e635528e0d0e11ad634ec75c8e5718ca28ec605918d1c0a470454a91851c124504851906f22fa2ccc8d9910d1c4235fc3cb8bc8a30b385c83a9185228239325e4cbc918b943868708dbca2e745cc83a512f8fee35ea5e4cb591d72463469d8c0b1cae38146308c6511b228ec59a8bc921423c2c66a8b89225d2c668588d331945428e4e58a1921463c0a8c2cd3b230a3ae472b8c6518ee35546d8917d14322c627c6d097100a3e325bacd3b1d72395c6328a3b181646347028c6918ee17fc7198ea9230a38245ba91bb22412dd675c8e5718ca31a463b85ff1c663aa48c08e0922fa2c6489050e1a1c23ae472e8cb1080a38b46b99067041135ce2ff8ea91c9a385a870cd3b1d72395c6328c0b231a38148708dc318ba35cc8b18b7523362eb466c8cc519a62e1c6a884490b3a462c75c8e5d196210145f98bf117ea375c68f8c71196a36a46ef8e9307922bc28c5ce211d46321c6bf8d7b133e462c6148bed1d72395c632839d1cba32c42028bf717e2344c0ca84c5062646fc6bb8cb51ac234cc7ac8d591ea1462e70b91411c992e1e5ba8d3b1d72395c632919b1972334c66c8a1922c6370c62e8d7317da0e744e58e5d19621014605918d1c0a43845c38b751a763ae472b8c65233633145d68a1922c6370c62e8d7317da357c72e90e118162e5c5ca8bf51a3e37a46d4800b0e6e0e3471e8c171fae3f6c34f918b1a76357c75c8e5718ca272c605918d1c0a2fdc5f88d2f1eaa3d448448d59186a2efa8c5cda515ba40548c58eb91cba32c42028ca31b86317423f8ddf1d72395c6328487231a30246028c8716be44140e28e991be9462e7b98bdf1dcd2e1e7108ea3190e35fc6bd8c29133e2e147818d590d0e1fdc5c38f2d1ac2462c6898c7ca3172fb42398313231635dc7188dde95e317447974c7d9d72397465884051c5a31a463b8e33228208247048f911cc241d4638847f1fce0d1c63e4e318bd231c256ecc291a6f34ac85d4bf59c2e45047264b7598e631dc70a91209baf2fb468f8de900163b7c8df5055a0aa13ba7f4ccf321652efe5c28d7a9cdb3b7c73651639a76302c8c68eb91cae38146328b2d230a2f248b1811b19aa35ec64386bb1a2135ce75c8d3b1b86317472e8cb1080a395c63290e123822a546b9919b14322eb46628cd31972458c5df91811fd217fc7608d1d04123e446518e9f17d6375a5dfcd3b1d72395c632877516ea2efa6b9ceb9231a35cc7048ea90bfe08247c88e8d1a76397465884051c5a395c63289cb0cce1dd46058e0521c2470454a8c7717e62fd45f38db120de45f45728b2f13263be48b48d3715ba267441b906d18e219545e491411a2606547188f7d1aba283c18780711af641ac730836d231e3c745788af51702392a6ebcdd71bd13a7e69d8eb91cba32c42028e2d1cae31944e58c0b231a38145fb8bf11c6e38847518c871afe35ec6998f511ab2252c5c284491cc12dd64c9917ca2c734ec75c8e5718ca28ec59691852141370e75c8e5718ca2364605918d1c0a3024602862b18c22cc45ac8f0b1e12100c74c8d7b1bea321c5a686bb1f8546be41b8ef8979334ec75c8e5718ca28ec8c2909e9d471aec5af8a831d45477e8ef8e049d4733c47e14f3d96b2192c8e4ccf1239134ee8bb8eb91cba32c42028e2d1816463472b8e0518d236f469d8d6b23aa3cf4719820920ce3a8462e8ea31c42477e16f825d23413a867508e049a773ae472e8cb1080a38b469d9067041217fc7548e4d1c2d34ee69d8be51b7a477c8bb8eb91cae319472e8cb1080a302c8c68e0521c22eb45e48c5d235e370c8b18d1316ea36f45988b591d72395c63291df175a45dc72e8cb1080a463463b8c0b1aa208d40758e9f041217fc7548e0920ea43bc6428b3118ca23646518c710eb21d7c8754c859bbe32148d48d7f21ee1c5c7594b7596ea2f7c7328eb91cae463460587591cc638846bf87171d4539966518f91041217fc7548e0921de1a7c0c890970016305c69a8f709b873ae48c68e5718ca302c70291df179231748d78b59175a2bac69d8be51a7236f48bb8e5d196210148708c771b863ae48c68e5718ca302c70291df179231748d78dbd16622d6469d8be522ee39748708c6918ee354411a80eb1d3e08242ff8e331d52344c70484c5009e13fc83a90ef1cca2cc45ac8eb91cae31948ef8bad22ee236472e8cb1080a463463b8c0b17ee2fc46518c711c321d7c6ad88f31e16406c6bf87171caa3f9a732cddf190a46a46bf8fa70e2e43dc26a8e211fce3d2c71b8cfe9b87370c68984c5009e13fc7a48f431ab6406c7d88cd9198a39946ad8eb91cae31948c68c0b17ee2fc44798f511afe34bc7e187171c4139966518cff1f2208242ff8ea91c1241d48778fe70d3e04f468e8e65190a0d1c6ef4eb39d663f9a875ce211bce0dd47854e559c6e38828d7cdbd166228ec8d79131190e427c08d8d7a9793) (q (ReplayFast.packedGroup 6 0x320c5dd8bb9242e457c30291eb1cba183c76d8c3f187a30e49058d4713aa37d45f28819168644a483291ad060a29ec9068f3308e60c8406d90171b2e40746c78e1f209645c47588bcf17be3e4c5fe8bf9176e34bc8f68d0b1a023c947a98f770faa48427c9d1a3241e3e4c7375217992a44549098e90a42b2d0c715521398e63852748cd87176e4692641cc8322be30fc61e8c391d363a4474a5211983e1842907cb5519e6443a906d15f187e2d0c8d68c3d1872358431b87b7234639bc6798b552165482e8f58edb1cba36441829064a33b246c8ce4e779dea03ac5fd8bf917762ee45db8fd9192a1dac88a8f411cee3e0c6c38d3f0c8e35ac8cf8dbd23863b048a091cd1c124442562ceb117be366a6c8cbfd17f2364470c50879a3e1bbc6f44ccd97c633325c9ceef172543c66c392051bee41ca8c0d18122f946a66ec8e570c1d3bc68318c071d3139668e38e8721f1457e641915f23d6396476d4e8d952a3bd66398ef49907320c7468f911de243c48d44ac395862afc5378ac5210d48265648dbb23cd418683083b2a40f41ec2b95129968644a2874cafb21d2435a902cdab1c7238ca901cebb20c648066008e9895e3365c57851b596be46d28ffcb5f16f642f28e9c53f22663ab461a91d2a3fb42644028f88a25f16744e58d6b1e423a8c78e912f1ae947ee6738a3b165a2d448368db113ca43dc7279192a28733848a151f990123a6a626cda71f01433667090cc9d6b2f8c75a4fe180ce2f9425b8c3b08fe0a8c7b8873f155a07948ba90111c3e3f846268c2711463e2a74fcc9f1f3d332e6d58c909b6b36d47f24e4988d243ea75bc1851cdd47ae8f586c9080a38b471c85ff1d6e3e447468bb71c923aa472690f29daf064476b8d1d1995426e74f909a996703ac73a8cb322e147de0488a191f6d36d66da90729a8330bc6198d40a3eb2d7c5be842c9e1b091478650ed965a2b8a72dd1a319d242847278e5aa3d747ac36484051c5a38e42ff90ed1c9236147548e4ca3e7386c3cc51f1a2d23be47358ed9191546765ac8b31233947be2088f7aa3db17446978f4ca3d73a347c88e87238e43e28f4cff70b8146be5978121235d479e88a8e3e9d932ffc5fd8ec8a3cb34a483d51e3a22a32528f0c6bb1959476e5ac862b1e153bde06182d11ded476640c8eb0a2e320647b851b1825e3dea73ac175109632727cccd191f31475e24c89991e3146de743917e964b2d7c7dc4db7899a3be28e8cd1923a13ad668e8eb4a1ff2dac87f4e5b804a464a8e8c6e118f13b1e24f91689b8b2cbc74d88d90e162f047848dc516ae2d542018ec69b4734046978f4ea0372dc45b6901aa373095416a8ddc9ccb127c2148ddc9bff1ffc3c78ff69d9319545604f9388ea366a748cb6b16de3a447c98b431d9239646ff511d820a024488e51c197c634746e48dcb23822a9464f8c5f1e8e341c63d50cd87a239948664b1b9a0e3d125f0cbb11e9941ae6ac8e8d080a0db42c3906b1946291c6808f4499af14446b88c991939445688a8ac51b7132268698e091d5238e42ff51cd9c1e448265bd147176a2ecc88a8c949bff30046ff4f3f926611542258f3f1eb6411c21b517594f645d2712cc651cad42a614a8f6f182e34740058d7ca26735d40128eac9f331b841b28c7b208e3e628e3caf71d0e471a63dc6e118f5332e64c8c78a173332c85c4b29825e09c480650f9a1f239528bfcd8721f241ca8e3cdb51dc52d2e5378b4a9723340410e8f30a3a7068c74e4ae399c2433263dc36518f545ae63282bb0e4e37bc7658ebf19ea3a9c61b8e20a2eb0c148064b1f96c22d9c7dd4eeb834635ea72ad073191539963a6909ca22b44546dc4eb3842a1e2c73c8cb31edd3af67438ebd1726361c6d58df720e52e4e88a8b92a35336d487950eb809e31ac6808da52161321633e917c98fb31cc70a90ee977f28d47304ad995b23bfa7aac82f237f2d748594d1396be11a42164bf7862e3ec2578c4ff1f0132d61c98ed09baf356c85d4bf59a3a35c464c8dbea3172d748844b87868e212c6e784731b2e02cc7b84cd98d7633c45418ff4a377328c7c84b8999de3ee28e0cd17238145860a4916097932fac6f48eb5030a3a6a886c54508063c2a8d9c687133e3c72851c4350a4a3a6a8c2cd33217533466688ccf1f7145ce71e8e3696eb2bac59690a1213e3354669811b19563ecc7578cad96be3f2a776ceed1aed3a7e8128fb4a217192c5758cd519a6442c7da4c6999ce426a86ccbb721b143863e48cc11fe547764f7897d1d35436686c91dc9a7734ec5db90e118d23a7c63b912118e6385274fcafd23b933164438c9ca03727bc4be91929e6b2fcc5f88f3498d3393470b51659e62386c2624d3ba1de31cc70a4e898a7e07cc44e8e889e6b212c79a4e5196be39f2873ce0506e2162c87350e19d72302c8c68e5721c239446b98c5d1a7635ac8b18e2122ca364c5988e5d196210147168c6511b2381463b8c09180a419c10485ff1d52382489091cf190e35ec2018e991bea2d544968efca39f33c48e74d739c0a061404e91a0a38309a46be51659d72395c605918d21c2394469d916522be3a548e08c65030a35cc79051c198ba370c6de51639c0a1a2430991a09ae73a8c6bf4e519d72397465884051c5a39446b990670411394672891631b79394669d8e51089221ec6a891c11d72) (ReplayFast.packedGroup 6 0x28ec61e8c3917762ee45db91831f12366c6b58bdf1b7a3cbc182892b1fb232546f08321222a0cec7488d251c123cdc75483470bfe467c71c911d1b22399c62c9141021a44ba797cf9317da40745dd8bb91b1a3f646f08321067634947975213a426408c7c98bed187a2edc6118c2517422e7c5cd90171f262fb461e8c39176e2f445ef8eb10e7e004c0f28e831c0e401c64f8e1f209a18447c4910f193a0a547c290951a422c6a80bcd9b0626406470d90171b2e407c7588f71221e2f3c14a8611212a346458d5023a0462f445ef8a7b1af20c4c03b8fa31f12443c40c8bed187a2edc3c58eb10e7e381c803900d0c221b84523909506a642aa811cf9317da30f45db8d9b0626405c6cb901f103229ec887878b21c63ac48118bcf0dc24254308521397762ee464a911524263a427bbccf3216647b45548f769af320646cb8eb10f16443a58dcb1b1ebd363630288191e663634758518397762ee48c14dcba2be3e4c5f68dcb1af206d469f8e5d23d63b6c8328c3f242a3a549088d851b7a482c8a08e4ca3070c4c4a090211d26460a6e5ce5d23d638ac7c98bed1db6419480e8dcb22be2d7461f8e5d23d6485474a8c83187a30e45fd8bf91c723b3473389c1221235844178ae32345372e2ff8ea91b9548465fd8bf908b22b8e43f8f830bca08c46e88dcd1f12307c7694f779cce39828e1ccc3001e470a5adcc83187a30e44cf8ea32325318e0688e60a38733d44809100a15b31cc6c28bb71c9a385475491190bfe034476651838c0a38661828f329f2739748f5860f17ca3e4c8318e191dea47ac72e860f1f26418c5f28dbd203a320c51d8bb7230635e469f81b50c8e42b475491410bfe470c8cb8e3918b641b47338bad191d42b67268d84a307457c72e91eb230630fc90a91ad1cde407485685ff1d5239346c250ad96aa320c71c8c5b1d9a399c4e090ac9f27457c72e91eb230630fc90a91ad1cde2d5480e8d851e7e17fc7548e4c9e7f457c61c8c3d187e39748f592151d2a2f046de8b311906236471c8c5b1cce18ac8da910d2325460e72e8e2b23d535e60758bfb17f22eec5dc8f410bca305c67e860522e138668af8e19187e39748f59215235a39bc74a8d851ad635e48e591411c99472e61e8c39239535e65fd8bf9036a369e8438da71e9538668af8c3f1cba47ac90a8e95187a30e48d18e2b192f457c61f8e5d23d648548d68e6f1b7a2cc474a8c8311b230f461c8cc916aa33cc907892d192e38646de8b31190623645dd8bb919de1c5c7e18efd117e0bfc62d8fb90bfe2c4c56891cd23cd38666ba8d7b17fb18cc90bc4031df9325e4968b551662320c46c8c3d187237f470e919297333dcc5cc8c969833390460c8f24a03b40745a3921717fa2fe45dd8bb91c3247ac72e860f1af2485c6c2918322be2ee472e8bbb1e7e249c67e8f93242e40745a38c63031a30fc8f592151d2a30f461c8b5b2346347c7bb910ea3073b342ff8ea91c9935e68319217203a2d1c63184e50ed606345568be51af2443c3238d210f162e426bcd10f187a30e45fd8bf90c8e39dc3c58f4b17221f7c68e8d789c3333f46f08927067638627bbc2951a021e2c7984f3fa2be3e4c90b901d187e39748f592151d2a30f461c8bfd17f23cfc5ad91a31a5e3d34680910e9e7f485c6c28ecd0bfe3aa47264dcb9c9a3612631cbfd17f23f446c78e199a4e38625add15f19e639748f58edb20ca30fc90a8e9519060e746c28df71bf230f461c8bfd17f62eec5dc882f0d0e47b462d90670bfe38b47548e091d222b0c6dc8c951c7e29ec39d90b316b635d46bd899f1eb2318c66e8ce50d6a37246e58f3f1c8d47b60e291be9f27457c80e9217187e39748f592151d2a320c61e8c391f263b3462d81c523da457c72e8c3f23d6485474a8f93242e3b3476d9065235a30f461c8bfd17f22eec5dc8bb71a5e3ddc6b59195178245047378e0908b23a445618db91c7e034488c8d011a42460c7a64f77a2be34bc72e9217187e47ac90a8e951f263b3462d84491b7a320c51d8bfd17f22eec5dc8f7722822cb46c891ef1a0245147a68927098a33f470d878b1e623d1469f86e115c632a27bbce4d1b0947b68d18cf31ea93e4e6c285ff1d52393280ece5d1c5647aa562d15f187e39748f592151d2a3c846418c3d18723b3462d8687225d443e6398bb71c2a443c88c5135a26a02cc1098d9d1d91438e5f482950f163dc2887cc731b0a2eec5dc8e151c9a3a447548ac31b7217fc8878e3ea333152c6908f24a3df3bd46418a3b176e4464704914123de46648cb90e2a3df3bd45db825523dd443e0688ecc9b2305e48e151ef85aa438a905cc83147630f461c920a9cef1e2c3239170a4172cb472d5217a42e482c72e91eb1db641948af80eb1cba38e48f58edb0c1e30fc61e8c3917fe2fec5fc8c011bea2d0c89491ad1d3628ec46c8e770c0a0c148f7915f1cba47ac76d9065168630fc8d68cf30c0a36446a38c5b17ca20645ae91bf221e35847378f3308ea11cc06d8d971c3e2b128f7d1a31b7a316c31b88191e66214472f8d9d0bca47bc7c18c591ad621fc8ce8e6ea41717fc7548e4d1b09485e8af8c3f1cba47ac90a8e95235a320c46c860f1bf230f461c9063242e3544208847f1b7a39bc5e08b3124162d54784910d1e162d346bd875f1aea31647e186bb20cd482e72e8e2aa42f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472c6798e2aa397457c7c98e911726397471c8e2d1ab230fc8f592151d2a320c1ce82bb0c1e30f461c8bb72396418c8e18ea316b6399c6ba8f0f1af61ad44228e470312446288ace3f222a38547484e2790961ae476651f1965e2b846418775176e47c28e5cf931d222e4c5db86b91d9a212c79fc84522313e5e7268d849f2736147c98e4c9d9306d46f44af1987230f45e08dbd1662331c64188d915d218ac8ed910d05fe35ec7dc8cef1ae93e4e8af8f93187e39748f592151d2a46b43078c3d18723aa42ff8af11cde316c5ac8ec921823b347cb91a309ce174479f4ec9a2be30fc72e91eb242a46b45788e6f1d5217fc62d8b591b7a2cc471c8f931d2a320c46c860f187a30e45ff8bfb17f23b246b58bc12396418c8a081b51c4e457c8f58e5d0c1e30fc90a91ad15e239bc61c8c3d1d2a2f0483191cb228206d46b58be51d5217fc62d8e3917f62fe45dd8bb91aa21eac48d8f811d9a31642f280b3182e33f43028f709c4f379c6b1875f18b208d40598f811c4e2b0279fcf3f20c53e5e72e91eb192e38aa860c1311c553b268af8c3f1cba47ac90a91ad1cde316c5ac8dbd16623a5464188d90c1e30f461c8f090f5618ac7158ecd20c6325c27391a29e1b33ec5aa88cb026242ca7ecc73b241d2bc68af8ef517722eec5788c95222a39747ec87a91d5217fc71c8e2d1f26356461f91eb242a3a5464189cb0c1e30f461c8bb718b63c347648c592182457c77a8f0d1cba3aa42ff8c5b1b7a2ee45dd8af1192a44547ec85c30ed63e5c5f68e391f2630fc8f592151d2a320c51d8c3d18722fec5fc8bb7241647ac76d8c3f10fe40746bb8f89184e11d4606520ba346482c7c08d6b14b6450467491fb1ade467c6bd821d1aea46d473350c1a0c643042ce8fe92346174435f86f31cce467c72384e3223a23bc78c50c1a2be3bd472e8ea90bfe3b3471c8bbb17722bc47ec87a91e1a3b2462c8c5b1b7a325488a85c30e6e37845f68f93187e47ac90a8e951db6320c61e8c39176e112486084491c5a356464189cb187a30e45ad8ea31aea35ec3fb90791d1a3bd42248d591906272c3f28bb702a21fdc78b91b3143244748385079a0f23c5a860d1a3203a43040a6919f223a47ec8a08ac51a3e47f27f4cef50b3a356464189cb187a30e45db8b5b1d4635d46bd87f71e3a3c5c88e84e3233e252c733507989c6399a764c0b31d913c368af8e8d1dea397475485ff18b636f45dc8bbb15e2325488a8e391c5a3e4c6ac8c3f23d6485474a8c8313961f943078c3d18722edc6a887df08fe17a48318ecd18b23c348af8ef51cba3aa42ff8e390bd2316423f8ecd23d6183c3ef90631aa2316c6de8bb917762bc464a91151fb215cc6f08e2d1f26356461f92151d2a3b6c64189cb0cce30f461c8bb7203a43040a689811a5e467c723911d23f623bc1228f1d22823c646b58d1f14323c9c6d88d6720da23146ab4f0da3462d6c7518d751af605443fb8f172366138c50c911d1cce41c66d8907120da06240618f0d1c8d43068f58edb203a0cec72e860f1cce34a48608df5184e34b483c4af1a2be397475485ff1c723e4c61f91eb242a3a543078a6f15e235443ef847f0bd2418c7668c5918b63fa47154af195e236f27f4cae9190603442b48dbd1c5a356415d8487187a30e45ae90ad085a399c50c86bb1aea35ec0a887f71fd23bd464187e5176e05344c08c8f1c8e41b40618f0c9fd3468c4178fe895e33aa42ff8c5b22be31cc53791eb1cba183c57890631d5217fc71c8e2d1f26356461f92151d2a320c1ce82bb187a30e45db8f8d22be29bc57491eb1cba183c5789063198e3aa42ff8e391f26356461f92151d2a3b6c64182bb147635a480e910f1ad63c848a08d91164a3354669913518e62cb46768ae9198e320c51d8bb716ba3ee4094909f1c2a46e289acdf5184e44d462c859d23de0534733800f2201443e8f58edb1cba407440c8bed221e2f7c83284751f120c4c6cb8d790c0a3ac2887d1eb1db6397471c901d14de3e4c89a8c590b3a443c7154f8da346470c5ad8ea31cce35d46bd8f8d1cba47ac76d8c0120c93e366fa8cf3075a46fc4178ecd1296185c7238e150d6a44646758f0ea15b0eb466184e319f63b2a887cae91906121c5ae83ad085a138c73385d1029a443a80ece5d20392bc68af8a6f1cba3aa42ff8f93187e47ac90a8e951b7a316c57884e7063642b2578ca6f15d2331c5f68bfb17f2482c6e5914114b62bc47c08bdf0bca13fc6e88ec51f19372e61e8c39234633a459281a31af644ca592cb2d19da320c51d8c3d187235bc84e8d7b02522c946ba501d88b24192578cbfb17f22bc45cc520b9a7e06d490591409f273e4c62d85ff1d5239346c24f939f26407472e91eb0c1e36146e58d510fbe11fc83190d1180237d46fc90c11cce38e42ff8ea91c9943468f58e5d20ca3b6a860cc73038a2d74641848717762ee4271842d15d238fc88a8e151d2137e65ae8c830576121c6fc8bbb177239847668e670bfe33ec2718aa9218210b48838ae9239a43428f2cfd123c9372e8af8f93203a30fc72e91eb242a3a5476d8c831bf230f461c8e2b20ca2d746e58d610f6e11647bb91a29b9747ac72e8edb20ca3e4c23a8dcb1cba47ac76d90651f262fb4909915f1dea47ac72e860f1b96418c7158b471db641947c98bed203a30fc90a8e951906) (ReplayFast.packedGroup 6 0x2e5c6cc8bed1a7634fc605900f1ee236f4252913f212d2e5e69d8d3f172e2e540f28f710d3e3e7289fc185013a3102807cbed1a7634fc5cb8b950e7e305c807909703223e6a807cc0b172e2e540c2809d227e403a7b5cd35187210147168e1718ee3934639907516b630f475491410bfe2fa410491a903ca3dac8198fe722c239827b5cd991a3a367c87751a99a7634fc8d48f70a06734d45f98b9718122e545f88c050e7e004c0f2900f1d2640cc6cc81911936373c65086d71ed546a634f90ee9bb330e42028e2d1c2e37646048c05026245e486c4dd99cc208242ff8ea91c9943fe70b8e4d18e6450469d90ff18ed47166048c05238931464a08dd11b9a17946288ed2a27334ac61491389907320c5a18dd91f5246ac8d44b89990637648d491591712319288bcc8323513bd677a91169d9f320c6ec8ecf0c1e3ea46588b2b17ae395c6328e05090e452c6878e99229207147748b6919ee35ec8598d61105e04c47108c5d0b3e2884404914f14de2e9c70a8aef220a303c722914d22a6347c8a08d82a2a732446d5915122a538568a78dd90c1e395c7d48ecf2296343c5958c65038a3ba467b90b3105e38847028b691af604c462e88091d3228842cf8d6119de45246648bd7196238546ec860f1cae3ea4767914b1a1e2cac63281c51dd233dc859882f1c4238145b48d7b026231744048e991442167c6b09149090e2f5c6588afb15d6192c7d88fc30f2610b42eb8d51089239ec7c48e450646304c81489e51e5538566078e450d763f0c2c58a6f192236ac8a8915319ba347c7dd914115e6360a8cfcef5233d455e64186c91c8a455c831515f9906343a737ce6f22bd435686a915e9b53320c6d44bbd99062ef27cdcc831f35403e641900ea0db3bd48364c7398e63852620cc8318813e966418fa49f4f320c7d35015990640527f1cc831fc53e766418f9ca0df3a348374fdb99063f6a713cc831bb13a5674a915e9873320c6584c3d98ee2be486b4b5b98ee2bec86b51ad98e631dc69d8e171816393470a90d922de4504750917721ff095486b50f596b243d275bd15f18ca3adc74d4f21a2be3a547908e6f22c638826b9cd73030a027487f4dc3990632c42028e2d1b7a370c8334e7396d62dbc73952159a7631dc04890d6976f34ec63b89e521ad43666398e171c9a385486c90ee990731cc6418bb71c2a43ba8c5caa92315397672e812105ea3a9272ecc591cc209dc8334c3f935a421a641cc7322be320c6a88c3f1cba47ac90a91ad16b639bc61e8c391d2a389c8d18bbb1c2a3a445618bb91b7238fc7c98b931b0a393475485ff222a183c5fd8bf9176e36f462d91f116b22bc469f8e6520c645043778be31b4d320e6398bbb1c2a3a445618bb91b7238fc7c98b931b0a393475485ff19061ae47664c8398e6457c61f8e5d23d648548d68b5b1cde30f461c8e951c4e468c5dd8e151d222b0c5dc8db91c7e36147268ea90bfe38e47c98b93222a3b6c6418acf1c564194906915f1e82457c72e8bb717763a445618bb91b7238fc42291191a423b0c6458e6b159e34d459b8ae1192a30fc90a8e951db6320c3ba860f17fe2fec6358d2d1bea41941828e1908e6214470d8d9d1e623d1469f8b9d1ef6316405a8db69e8339745db8bbb1d222b0c5dc8db91c7e211488c8d211d86322c7358acf166e2b8464a8c3f242a3a5476d8c830eea183c5ff8bfb17f238ac83283051c32036c4288e5f209636742f28f53183e3dfc62c80b5099a3be469f87ff1e82418a5adcc73177638547488ac3177236e471f8d851c9a3aa42ff8f9317262d6c639915f192e30f461c8c3f1cba47ac90a8e951c4e468c6c28e4d1d5217fc5dd8e151d222b0c5dc8db91c7e3e4c5c991150c1e2edc42291191a423b0c6458e6b241639743078bf9176e39943ff91411d56418a905d20b18b6372c80e520b98e62eec70a8e9115862ee46dc8e3f15c2320c3ba91691b792d6e35c8ecc9b97264c43f9062992f31cc8af8c3d187230fc72e91eb242a3a5471391a3177638547488ac3177236e471f8d851c9a3aa42ff8f931726183c5db8d510d7221147669119146a34846de90631d86325a713ce5d23d6389c71551c996ae472264bcc8b23e21ffc7354e2798e62eec70a8e9115862ee46dc8e3f1f262e4c6c28e4d1d5217fc713915f18e639748f58edb20ca35a45dd8e151d222b0c5dc8db91c7e331c7c98b9315c232546c28e4d1d5217fc71c9115187e485474a8c830576183c5fc8bb71b7a325c62d8dcb16ba0eb48a08845223205d468e8b5b1b7a2eec7488ac3177236e471f8ae11906121c72e860f176e354451a842d23e2418c50c87ff1bb92d6e70c8eab08e6418c70d91c31326399c8e591f09c4f1ae476651cb9a7e36fa70ccbbb1d222b0c5dc8db9192a0c1471f8c83176e48344228f3302ea4462903d2071e4940765f391eb1db6407472e90651c3211d47c44e1997762ee4189894120423a4c0ba8e189e7f208431b8ed2a22b457c6398c3d187230fc72e91eb242a3a5488a91a31f2636145dd8bb9176e393470a8ea91d2217fc5618db9172638fc35c8ecd0d7e3cfa7cbd0cf1c7d44566398bbb177244546398f9323d6320c15d8e5d0c1e2edc7cb8ea90bfe38e48e58ceb1c2a44647488b931c4e418c62d91c31cce252c35c8ecca39731cc72e8f971d5217fc8f58e1518b6)) (q (ReplayFast.packedGroup 6 0x18dc72b84ed1ac230dc6a881970c5645cc5bb8c3518ca23646538d611c4e31d46bd8e9924021edc31b8b5d1b5230243198dbd1662485a8b9c40522e543d66fe8dbca2bf329c71e915ea2f745ec8f551739c5a2edc2ff8e5718ca3a648f58f6b1d5238245c98df520c6462c8bf8e871f22328c4799173108646925dbcf6b1c7144c68d28b92a2e734ac7a184ff0ed63b1485d8bd7210d38de7b592051921329e3938b6d16e2329c61b8c3b232538f63938e991c4e329c61b8c3b175d36a67378e2b194e389a707cbb31c1e469290ac731032a2ea47be52099ed63a1c8bf920896f32dbc5bc90ff98ca3a6c5f851c59c9a370c8398bb51766361c8f151ada1ae322c7358d81976a2ecc8f14ddda1ae479c6ee4dd994323ed2643cfe51c9a41ca630d073180b361c5c94dcf984e373a8c7cc6508b2395a642c2df0b3e28845e389411b9a3b4c18d8fe51c9a41ca890cd871c9a41ca5e3cbe71f0d424e66a8b7b213939b68f3911a9b9f152c8cc8dd31f0d34ee6908ee19fca3934839517d84ba34ac690831b183131de6328c011cad30f67b58c6521aa445c2028e2d21d23bba8f3cbb51766479a61cd0d7158531f68f58b4322b743048ad8e5697e32fc474a5181986a30dc74e8e9497e3301c72b4c5d8122466a6a9cb6d1d46319488b4d4d96762d0428f4baf99062bce5b68b71232540d623a8a7b2069476630291d8a25330a40c28beb1aed32de59e8b3b1e2d30266048c07196e44a45a18e2121ba445a5b3c7c919823b2a65bd1eb180e30046fa915f194e43026e0ced31e4a12f46858be0a0db2bf4581906ca1f729ec18290449fc318147f04f6196063d82657cd451aca32ba724cb6b16da3922659c6470f1632ca76bcbe30b8a3b5a6f7cdef16da43ea6fecb311aca37f27aaccf3038a3d52866cb2d219947de5758cb923ed2d2e6e08b4a960f2c1c65b50c796ce431a861cb67218542fe57990bea1732ebc85c4ba99752353259fcb3f16ca354a832cc0918ba419272bcc091cae4192715cc5d0c1d430672b860e9c4b2d643d589c1085a294c8f584871c4a43047158cfb21912d6e7548e4c9b1b2f946c64e6389fe398a628c2df18a144e63cb9138a33334b48cc4cd78b8a335a63dcd1918f53ace25b8eb2a1532fa48544bf58b8a2fd2886cb3122193b265f48ec897ef33045fb51af95ca46ba885cb5f2215473e48391ce991b1dc46465143965a450a6b9cd730e4d438657590e095bb1e5c56e50e59a8a4392889ceef2225302e3c78fb0a34b46946c352019c4e48048af5179a3d6300c60391789f53389c3078fa91afe395a70bcdc31caa3aa47264dc395ee3aa47268ee2a24f3f6490781e1224d302676d91eb9ed647aa8bbcaa51b9a3c928c6cce9034635ba842d0851fb93eb648e86b11f59398e4798e631e853ae61758f16a1b333a484e4f6b9ed63ae486c4f6ba1b23dac8c6917718e630225f9c4e31e2d46368c68bf31c4a236472b8dc31ed6385c6058b5b1ad647547508bf118ba46045ac915522dd2d6e5ad8c0b1cae46347028bf31c4a23646e18f6b18fa30e42028e171c9a31cc7549075187a31dc2ff8d55228208248be8d1d1b7a3e445978ee1109634ec69f8a3517d636b40058e5f1a6a373a770cc5d16b2065c6fe8de71af6358c3af84d51dc231c40058a771cd945be0cb8f0896b72d6c61c84051c5a385c73082090bfe3aa47264bf1a31a395c7b58c0b23aa3b046398c3c97e7358472b8b5b1ed631f461c84051c5a34ec69f8e1718162fcc5f88e4d18e643648b78ea9181230f463b91770bfe3b041048d1d23aa39844258d351e7211cc70d8ec5193a2f1c8494c779a7631dc83a91211aaa32147f34b5b9ed631cc5ad4c3d9a7631dc83a91211aaa10a48be4b5ba0ea2d6c61e8d55231e45f26e1cc39080a38b470b8e4d1d5217fc8338208981334ec63b9075224235543c7917c9ed7385c7b590d91d723024075847f22ee31746e182090bfe3aa47264c09981230e42028e2d1c2e419c10485ff1d523932604cc09180a43646308b5d1d3237d2630d0d9181230146308c39080a38b470b8c8721b23ae46ec8c5d187210147168e171b0243647b587df22ee3ae471284871cae302c8c68d511872101470b8c77038a46b48e28e4d18e643fc7108ea920ea485468f8da90bfe3f9c71e82091c6e3e446519107224146b60e290d91d72389472b918d1c2e302c8c591bf19e638848d690d91ed61f7c8bb8c39080a31dc6518c7321fe41d490a8d1f1b5245cc7f351ad9f2208242ff8ea91c99360673082090bfe3aa47264c87a0ce08242ff8ea91c99318674c8df49bb336f460590d9231a3ae472b8e051c4a23647b58d51187210146048c051aca2cc46ec8c6121b230246028b551d3237d2630cde71e1237f43af8c611af63a648bb8c871bea08d45bd8c711bbe47b46c04f6b9ed64362836d06d1b613dae7b58d45187210147168d3b1a7e385c63b8c0b231a3ae47128e5711b238148d68c5d166a44c47268c7321fe3aa483a8bb722ee17fc7f382091f2236f48338be5233a43d46388b871cc146b65f68eb91cae3dac6a28d3518ee302c6048c0518e646b487f9075176e45dc7f390ef172e46a48248e1f0e7e004c7498f3518ce35dc7c48c2905464052877cd210636390c8774f6b9a6a385c7b58e4d201e45028d0ce0510121e5c8d0500f97da) (ReplayFast.packedGroup 6 0x319c2028d35219e03445c98fe51b420a546d6800b154a3b1460b8c9f22e235443ef85e921d63bfc6388c79048a291c6d94f93a29a1dcc8138c769903330c6404e3f98ca31f48c08e3f18ce10147168f93229a463427e902718ed3e4e9028c909bab10146518db91a0206346ea911a9c7f319463e8bf1195e39bc860868720c64774253843318522fac6d08dd918ce10146f487371b72328c7c88e87199536e669988f32175376663384051c5a38e42ff8ea91c1237626d0cc67080a38b471c85ff1d5234747f28e4d20e532be6328c7d230214fc5f88caf1d5a45345ac84030c663bf44f38c67080a38b471c85ff1d5246a45378df518ed37664d688432231409e67991ab838a42f26faccf3075a42f2795d14d16b2319463e9181080614fc5f88caf1d5a18cc77e89e718ce10147168e390bfe3aa463b8cf3217a0eb453791a8995f319463e9181229a2d64657840318ce10147168e3921823cac6fa8d6b2356097477e92051c6643c4831867f204e37dc6da8ac31cda32ec57490051bb239526facf2b17e6319463e9181229a2d646578f2b1a56319463e918118ce10147168e390bfe3aa47268c9120e636ac9028fe51d0e3e4475c8df4a00b30f486a810520092fce63384051c5a38e42ff8ea9235239346488a6f20e636ac7f28e8701a239828f5cc67080a38b468f92051921401604890049d7345345ac8c67080a31948608d5909ce17443799063194636cc2a2862b221a138c080905d1d7137d668f8e451e4a00147628c67080a38b471c85ff1d5239348398d87235229bc4228b931b3e385a722cc651c893cae6328c7d230245345ac8caf18ce10147168f2b1bea32449028e451a2937d67958c6518fa46048a68b59195e37d46328c7d230245345ac8caf18ce10147168e390bfe3aa435f91a91c9a32440ba91eb240937d6648914d16b2319463e918118ce101471690c11b5648147438f911cc21eac6fe905d05d637d46ac831b00ba05348318db3194615140808bf29a2b319c2028e2d1c7217fc7548e4d1d1a32446d58e8720e6361c8d48a6f157e45345ac8e610f5637f433f89e7012641748008fed209e433c1758b9317d236b45528c9f1a2a453463384051c5a39843d58d3d16b231948608da09a2b39e470b4da18636053483185451b413a362e28e0c9b4341cc6c38e6d18ce10147c88da1194537d66908d2b1e4a00147628c67080a38b471c85ff1ae2385a657c11b195d47ae66b8e0c9773319c2028e2d1c7217fc7548bb923d63dac6a38d211a56453463384051c5a319486083ad0ad237d46158e8d240e1c646488e611a292ee653791a89de33bc48f550e99ed643a272ccf6b1cb1480e90191eaa1e33dac87852059ed648128dbcf6b236d32267b58c88a38f3dac8e34ebd9ed63af28aecf6b22b9324e7b58c929d773aec8f54c5b9ed6316a831d06323d538e67b58e38a0873dac8214e919bea47aa67ecf6b19f93b367b58ecc97773dac5a08b3b21b6316a743cf6b1d0d37967b58de49d1b453463384050d7e053462b4f2b9ed6319463e9181080645345ac8c67080a38b46b591ab1dfa18248168d6f240a32426d0cacf229a2ba455d84e30a3e36843fb8f031e2e403c2c38dec982737dc6c0911aa2a3064442190969b0731fc4898cd6a2a737dc73450a398ca31f48518bf0a29b3dac63384051c5a419c7438ccaa17342e47ef4e458c6e395a607cc650f6e395a705cc6518fa2fc47448ce9206642747058efca20b216c82b8ce91eb233cc63b4f799ed6319c2028e2d1c7217fc7548e4c978b275483d4f2d9ff23cb450990be9f5b3eb47698e811e4e2f1426a8c6b1a5e31e47bc51f998ca31f48fc8bf095df20bc63b4e158fbe137c8b8509ba3d6319c2028c6521820c6c0a690631946095418b909a974f0d6c8e88d0718f5453e12e8d369ceb144473a4ee9a3d610a412a91371726418c2888be51965452689c8e9a9a1f360488d514b8a8a3bf2658c09b133e33cc7ac51ab98ca31f45f886890c263a6a772cbe3054633347728f86a2c33dac8ae87371ae140ce4968c76a16f2c9c85b51e38b3e3a6a867cf6b18ce10147168e390bfe3aa470490751aaa30f42e486b91695383e7b58c67080a38b471c85ff1d52382483a8d55172644c47078bb5219e32526ddc2d5232d2b267b58ac91b7646dc8f14f9d9e122d5463b4b95826231da810cf6b176a2ecc81051f98f2e47e289fcd6518ca31f45f8809d1d6d403e3c78e689ebb144476b4de19ed62ed45d98de11d0630cc617835b06ca0f947ae519b997e09548cd4e3b980e4192900ce3b2401456e8ad91ea9c7747ac653915a98ef47ac6328c77218237d25b9cf6b16e62d0c75492011c75319e63290d5222d3cd68398d871fca21145c950499086222484b51a99c9a471472a4b97827a3d22888d0751fce3f9464791e7222143be57c8aff23592e1e7b58c731b17451c70b91171c7738ec2ff4bcd97d2485c7a48bcb179a362c7b852178bca1dac8b9cc1721f93a563938c7d1d2943f67b5915d0c0a12dc7ba8bd522e138de7b58d6b186e30d431b87191cae45ec7028d7b0a8a227471b90fd22e6347c7649043001545ce7b58e5722be10147169205192143d626f911aa1fb43f48f54e378c6e1c6472b915f080a38b471b86370e32395c61a8c3722f638146bd8c6511b22d646b090f50e32))) (q (q (ReplayFast.packedGroup 6 0x2afc8cb8c3d23a243547fb8cbf198e33b4747867f18ca31f48a190bf0126413c7fc8c3d157e43547fb8b0f13ca45345748abb161a2d647f68c6518fa319c2028e2d1c7217fc7548bf10a7e33547fa8e4d1aea44dc5dc8ded0f5610b27fccd6f1ff23fec67b8c769f3b29bc8d4510b9d5a3ecc8c689111ff633c47e3864b18723fda8cbd1d1187a43548cb910b1fed3a3e59691d1198e45345ac8ced15d23a3c55f8c3d21aa065c7ce8429093e3fda7ced02d20562cb477c85ad213d426e63384051c5a38e42ff8ea921363e748a6919d16b22cb46328c7d18ce10147168e390bfe3aa45f8853f1f56046c2018e0b1e163ab46a88197161a393464890731b56361c7438b931f22398487a8c7109ce446c5cb8f6b18e6485c6c54fab959e474486a8c6518fa3fec7d58c6518fa43547fd914d157e30f45ac8c67080a38b471c85ff18ee2d347fa864b1fee2c2c70b509b94de46a2643cc67080a319463e8bf1229a14fc66f8d2f1a56328c6ba84691fe93a5e5868c67080a38b471c85ff1d52393464891a920e636ac6c38e8717263e44730860521ea31c4273812f127a3ccc74b8f489f5745345ac91d118ee33dc85e51d198ce101471691d11cd238e42ff8ea91c992c366328c7d17e20b7c12e8e9aa3c731948f18e56a293191c8984d438636319463e8bf117da1f7c6a191489f67319463e8bf10a7e3ab48e990d8a3a313f463291d11f6643b472b8b0d0852279469f8ce107a2319463e8bf123a63a2473790c1230e418c6b58b2d1f553ece6328c7d17e247448e98e891cde463c860918720c635ac5968c67080a38b471c85ff1d523ecc69f89e508521c045868a711a76321c74d909b09aa395c6428a210b3e44827d9cc6518fa2fc48e98e891cde43048c390631ad63ecc72b918f19ce337463384051c5a38e42ff8ea91ee6319c2028e2d1c7217fc754831b23c6001480c8e1b1b86471464889430a2237247a3882100f2341c7af4f739fca39348394fb398ca31f45f891d31d12461c6b4914d15d6186427e8ced18ce10147168e390bfe3aa47278dfb0c962dec7d98a6f23513eae8c78c6518fa319c2028e2d1c7217fc7548bf11a76321c74d909b190a28842cf84d522432f5c5ef912100ce36045c98fab08861f7c60b8f72a3c70c6c6328c7d17e245f48f18ed29f6f319c2028e2d1c7217fc7548a6f23513ece6638cbf1f663edc85f8cda9a870c6c8c78c6517da1f7c6a1509ba31e45345758c6518ce10147168e390bfe3aa47049131238e44645f687df1f22426c6a1cc511f12288472b51d193ce13f45968c6518fa319c2028e2d1c7217fc8608bf10a7e450c6ea90632216474484e8d6f1a86460474e8d751b8647445868b0f15f233b46328c7d17e2453429f8eb91d5a33c465690c7205e332463b4da1995a431c8174eb989aa10a463384051c5a38e42ff8eb91bee36846e44eb99a7e41cc89b8d8706362e4c6c08e9f8a223a7a6d0c4d50852319c2028e2d1c7217fc7548e4d1a7e41cc89b8d87063621bc5c98e9f1b013d8e74f902122ba13fc0c68f631e920cb464e4f638dda3d8a74fc4b71d3e39e28e8c4291a7e2bdc63384051c5a38e42ff8c6518fa2fc429f8ce91d5a474429f8c6518fa2fc46748ead19ba10a44f28d3f165a319c2028e2d1c7217fc8a691811a5609746438e6f16b246747ce84031dfa3c2c6b08d511b8636846fb8dab1d0e3e447308c711d7204f47928e631e91474674d91d120e63b8c89b8d8709aa0c6c5c98d81096e39e42888989192240445368dc8a3a3319c2028e2d1c7217fc7548e4c9cc7412c4ae4da18a7e319463e8bf119d23ab466e9073226e361c18d8b931b023c9473c8e1b0009321e12e8d2b18ce10147168e390bfe3aa48c78dc3176a2ecc643831b1e4a1d1c0028cfd1c3639e471fce4d18c1442e5968c6518fa2fc48a6853f2142427c885811b230235d26eacc6518fa453486a8a1916eb09545ba4e838e7e004c7418c9f174d3e765968c6518fa2fc48a687ab172a3a247ce4aef9a3e33325f0cfd51b1e2f82813cc65229a15a429f8c7d17e2409c8c08d7519e22d7c5778efb18ed441653791a8a04f36f475bcaef229a319475b8e6f16b22ff44f3902718ed3ade5bc8c2918ee2de4577914d18ca31f463384051c5a38e42ff8ea921822fc45ae8cf3038a42f427e918d1d6e44146ac86870866129c83191dd1baa39346488e3f20e636ac9028b2f1b0e3a1c6ec8da117263e445e487df1cc6328a75bcc67080a38b471c85ff1d5246a2731cec51cc52ff65988bfc9bab319c2028e2d1c7217fc7548ce51c9a32448398dab1b923f947438dd51f21409e5ae9026a20b319463e918115de29bc8828c67080a38b471c85ff1d52393464892051d6e47444af8f9320b22c8c6c251d198ca31f463384051c5a38e42ff8ea923022bbc7268c91220a481475b8c6518fa46045778b8119e631da75bcc6518fa2fac61a8d6517e23adc8398d8718ce10147168e390bfe33ac6728fe51b923a346d6800b0e6e2a9460b8c9f1fae29bc55f8c291a6a433c8e88b9318d634048b890bb0fbe3692882cd6918ca31f45f8918d23a64412609cc67080a38b490290f118252e067ac8b811e2136166328caf1cde30d463e8c67080a38b471c85ff1d522fc48d48e4d192241cc6d592051d0e3adc7c88beb1b0e45342b48abf1852) (ReplayFast.packedGroup 6 0x28647fb8b0b1cb143e663384051c5a38e42ff8ea91c1244c463384051c5a38e487c8605171e2e3463384051c5a38e42ff8ea91c1241d46478fdb1a3a0a540c68dbea1f338cc87c4ffd9ffa27fc61c8c67080a38b471c85ff1d52382483a8d55229a30f458e8ae916960c2c56b81ee9e07453463384051c5a38e42ff8ea91e062ba453791a89e0730e486a8c3d1e0637fc8a6862b16b2319463e8dd51ff6443433f90051a7e31dc29f8bf11aea2cc48e88c67080a38b471c85ff1d5238248168caf19aa337485e8d47038a0eb45548a6f241244446098f911cc2328c699894b1a02383c5f483471e6206341ac8d8f1b323d3c6228daca05b45343158b5918ee3fb45a7842c9e0731dc8a6862b16b243546328c7d1baa3fec886905d05d6182429f8bf11aea3fb47f58b31187230f478186750fee3fdc73d8aeb0a3e32ac5a78cd3195d37568a68b591fea33dc63b51879c8a39846488e871b552c567828b151e2d39f65f48de898973c946258f52a3a3319463e8bf1229a435459691d11cfa461c6ea832b205a47847d98e7d23a230e48a68c3d21aa3fcc8168fb318ca31f45f88e7d230e47448a690d51ec239f416a80ad1f66319463e8bf1230e19d47818c3d23a23fac73e914d0b3a39ec7d98fed18ee2d7458c8ae9075a1e4a7b0cffb195a33dc63b4ff39fee2bac12a8ff3197e2c628f0d05d1cde2d64315910d1e123fec63b8b4d23c137566328c7d17e239f48c391d1187230f486a8dbb1baa3fda7d9cfb323f2463c6328c7d17e239f48c391d11872319c2028e2d1c7217fc7548e09229a30f486a853f1ab61aec43d8a191aea3fec7fb8c2915ba046c33a8b0b1b760b547b085c30ae605641958d591da6384458c8d6715d23bcc7638d631f0e2fb48984fb398ca31f45f88e7d230e474461c914d187a435429f8ead1f6633a41958e1120be426c7fb82d5162e2aec57490511ca221ec8138ec71bd9394673e8c6518fa2fc48c3853f1d5a30e47d98ce905aa41448a68abb205a02b4195905f23a2394475b867516fe37b258bcc67080a38b471c85ff1d5229bc8d44e5198ca31f45f8914d21aa3942828d02d015a216c8288c6518fa453465d809b1e363d8458b887b1e2939468c08e511ff5426e73e91d118ce10147168e390bfe3aa48a68aeb143209547f98cbf14de46a273ecc3918ca430463e8bf120c639f46328c7d17e23a2484d4e7d9cde39f463290c120c62c348a68b5b15d6474463384051c5a38e42ff8c7d17e214fc8c790251f6e32fc8db89e51fe6356c32590e11aea1dac2e188910ae630d46148d2b1da63c945e38c1f1a3603447458dc3192216f46d58f83177e3a1a8dbcb5b1f6e32fc8c78c652182418c586914d15d647448db8fb723a23194860906316b6409463384051c5a38e42ff8ea91a763e445648cbf231e2c348a68aeb18ce10147168e390bfe3aa470490751e4a00142b990e11fe634fc214913922622e4c7bc8fe6a36f3a1c8db8e591b6a250c69091e31a8615cc5c990e108523fca73ed1d31cf943866328c7d17e2453429f8d5b0c962b746ba4f799c3640844a185111a6a3272812cc67080a38b471c85ff1d5238248a6831b0eb240943ac84e71ef24534633840513ca034487091249ef30c6c7f28f7920e5409690491111f2227948708ca295933fbc7f88c67080a319463e8bf1229a14fc6978d2b194635d4628c00f1986392289cd18f23f2319463e8bf117da1f7c89c8e571d3628846288f889e5b319c2028e2d1c7217fc75491a896b730f461c91d121aa3fdc585911b18ce10147168e390bfe2d6a58ccc67080a38b471c85ff1d5229bc8d44c3998ce10147168e390bfe3aa47048af9187139f68a68e7d16ba31da73ece7d1616319c2028e2d1c7217fc70b4e7d9f6614fc6328c7d17e23ab48609063213639bc8e88fef1fe2453461e90d51fee39f45bc8eb716323cb466f8d311d222b24575832b20be409455d8cbf1f6a27942148dec959329bc5648aa916ce33047e74f2d9632319484d8e6f16f230a475b914d15d6409463e8bf123ba47447f68c67080a38b479688f317ce42fc5888c91110e36ac6e88e871aee303c7304e7d98ca31f45f8914d21aa46047fd864b1cf93b5683d8ed49f133e245eb8f8a9f9f150459f8f8ea17f319c2028e2d229a354451a842d1cc2315c9044f2d9852319463e8bf123ba42c470d8b11a29a2bac63384051c5a38e42ff8ea92352370c7268c9114de36ac65f8e871f6a398469f8e75226d2c6658c8cf318ed2c666328c7d17e2426c73791dd16f230a46ad914d0f923adc5648b8d171e2c645378cc716222c3c08d885b20ae0cac708902d02b233a48e88ced18ce10147168cdb1e5a42fc6b08a131e1e35647e78c67080a34cc6518f911d0e332a7e7d0bb0ed6170c5e38d631f9e35747a58f8309be28d43b88e611bbe31c48d78ebc9633319c20291c7177a2c647c84ac99852319463e8bf123ba319c2028e2d15923e447308ca3181e28d46dc85c317ce35da7d9c53f18ca31f45f88ead19d24744596914d187a43547d9918d214224447fd8ff716be33c45878ff4a13747445968c6518fa319c2028e2d1c7217fc7548e0917e2453461e90d50a7e2d6484d860920ba40b48858c67080a38b471c85ff1d523e7463384051c5a38e42ff8ea91c9a465c8398af71915465e84d8609205a)) (q (ReplayFast.packedGroup 6 0x304c5378ae918ce101471692051bee2cbc4c9900f1df23b6473451e398ca3c0c7378c0f17023e4463e8c67080a38b471c85ff1d522fc48a68e4d1d1a2f240058dd1225211fc0388b9318e2403c8d74cb199d632c463b4b819d0e332a8edd1db1d0e332a8edc77318ca31f48c08eb718ce10147168f911cc2476c6328f031cde31f48c08eb718ce10147168e61146a303c819912906263b145bc51db98ca3c0c7378a35181e474463384051c5a476c66e8c6518fa2fc48ee8c292302319c2028e2d1c7217fc75491291a3a170c7268db920e6328c7f282dd19ea2e028edd20519212de66328c7d17e22f244218b86a067474463384051c5a48146484d1598ca31f45f88dd91791308651a8dd11cbe2f1c6108f329e07319463e8bf1229a14fc5ac8f0313ce34548c0903318ca31f468a918108063c0c4f38b31229a2d6463384051c5a43046958b7923b637f477e862b0f5635ac83191e31cc238dc2738f2523a23ff482e51e398ca43048a68c7d1a2a46045ac8f0313ce476c6fe862b20c6100c5988efd1ad61eac8e891e31bc940ce756903317f9476e68a8b791a56319463e91812182476c2a2906319f2388c7438ccaa3b734545bc8d2b18ca31f48c084031e06279c598914d2182476c8318cf91c463a1c6654cf9a3a23ff482e4d159e06279c598914d16b2319463e90c117e230f429f8d751a2a11a467c8dc70e2e40cc7e54dc79d5a371c74e8c67080a38b45ca8e611c8a139c5868c6518fa2fc474d91d1164e001482e8ec515dd371e831862b1c260f0c3af8fcb1f8a371c63b900107ea2d3c73d90da964f2c346328b271da52e5629f8c6518fa2fc46ba8d1519f245342348b59172a270463b90b51df63ffc3358def198629bc7964d158a7e319463e8bf11aea3a6c78189e7166245345ac90c1187a34546b583c316f62df438b90631d5a47fc6b58c67080a31946b08b95224a42dc8e891eb000a41747628ccca3ff47fc3d58de70ebe31dc0e290c914a613bc73d90daa3ff3c0c4f38b31229a2d648ff8de71aa2065c48d91871d2d345629f8c6518fa2fc46ba8fcb229a3c0c4f3919d0a7e319463e8bf11aea3a6c5ac91d1218230f468a853f18ca31f45f890331d5a47ac82e853f18ca31f45f890331d5a2c3463384051d3a3e446518d2f1c4600147628ccc9a2b418c31586bb18ee33dc5a78fc51b8e40041fa8e7b21b547fe6338405224a31946b1875f1cae167c8ff8747207a3b7c74e8e2d1f223984638893d14ee24ac5d48f7ea3ff461c76950b79da62c9e2cf8e569f9733bc78189e7166245345ac8f091dfa31dc6648cf723563f2c7e490c90e660bfc59351ab99922d645988f0923560eec45f90b69d3b3a1c6654f0398ca31f48608bf10a7e3c0c8318e9d23fe34546b08b9520663ab47fa90a317e53fd674d8ff50a7e319463e8bf120663ab468f90a3229a2d647c88c871c4600147628ccc9feb3a1c6654d159a2a14fc6328c7d17e23fd486a8ffb195e3ab48608f0320c647fc85191e39ffa478a68ad0d518ca31f47fa8ffb0a7e2fc46578ead21823c0c83191ff2146352c68a4ff59fea33dc63b4ff598ca31f45f88b771d3614fc6578ead21823c0c83191ff21463a748a68b5918ce10147fa846918ee42f41d681c5241244947c88aef190e347c8518aa51b9a461c7924caf98ca4304781906323fe2cc463e8c67080a38b471c85ff1d522fc486a853f195e45346788b5918ce10147168e390bfe3aa463b90bd075a29bc8d44caf9aea3fec6578eb719d633946ec91a91c9a32448398dab1b923f9474386e11cc2212c8e051ffa3a2319c2028e2d240a32428d5cb3116b20bfc77e4e23961a319c2028e2d1ac22e547118f2496f347448f54e9d98ca4304781906323a2319c2028e2d18fa2fc429f8d6b1d3a2de43198ead235635845ca8bf3240a32428d5c53f18ca31f45f88e9d0c663ab46b591ab1a9634548ff51ab9d3a14fc6328c7d17e218cc7568d6b21823c0c83191d123c63ff482e4bf3a3a247ac6958c67080a38b47fe8f2509ce39847438cca9a2b34545f951ffa3a2319c2028e2d240a32428f1d18716f22cc46578cdd1a56478c79284e717e53ff663280051d8a2f8c8438843170d3a766b58c6521823c0c83191d118ce10147168c7d17e2453486a853f1d3a3fec38b8ead1ffa31dc8ff8c651cae167c63384051c5a35848d58e6109ce3f3476951ab9d0e332a8ffd1ff075a2aa4537920918263e447308d1f1946391469791aa9f9b001482e8ec515dd417663384051c5a481464851ab98ce10147168a6f2412304c7308aef09ce45da8c3cc67080a38b48c3512589ce1d648924ffd98ca31f486a8ffb229a2e5463b81c523fd3c0e6328c7d21aa3c0c2a283c31ff53c0e8a68b3116b2319463e8bf10a7e3c0c35d8d751ffa2e546578cd5235631da7fecb31229a18ac78190d518ca31f435d8ffb187a30e450c8ff708062d64886867f1ffa19d482e89ff1f9a0bac801853f17e235d47f68feb2056041478e809b14fe24a47958c771ace2d3c2b28ef71cf6182a6b3cb631ace22b2815cb31229a18ac61e8c3921aa3c0c50c8ff716b2319463e86bb1ff64434304902b080619fc7fe8e59187230f486a8dff22cd396658584e323a2319c2028e2d1cb23e447308ca321f2319c2028e2d1c7217fc75491a89cb3453486a8c3d1872) (q (ReplayFast.packedGroup 6 0x47ac74d903518ca3c0c737916d23f231f45f88beb231e002c5e14e9b98ca31f45f88e9b187a40d25e1d09917862f228c7cc651e0639bc5f5916d185247e48c78dd11f0e11d472b5035a3a2319c2028e2d240a324261ecc651e0639bc5f5916d23a247ac8fc918f18ce10147168e390bfe3aa41518aef1dca14c40058aa517a240e472b8c3d235240d453d8b9f0c212f0e5e18c67080a38b471c85ff1c2d30f6632916d0b3e395a8b6d16d187a1ecc3b98eb714de331c29f8c6518fa2fc475691811aea33c48a68b5f19de30e47e38ceb19763c1435d8a8301363f247e28f0f1b42336c80286791e353c1675b8a6f1f8e034461e8c651e0639bc75b853f18fa2fc475691811aea29bc2588fc71e0a43048318c0f19763b544228c6d0a0245345748cf116be3a6c63384051c5a39847b385d71c5247742348ecb0cd6416c3c9516d9d0e332a714cc67080a38b471c85ff1d52181471f4ed598ca3c0c7378eb70a7e31f45f88ead230235d45378c3d09623f1c7828e9b05ba10cc69a91dc98db31947818e6f1d6e14fc63e8bf11d5a46046ba8a6f187a12c47e38f05181e3a6c63682dd086634d48ee4c6d98ca31f45f88f031cde14fc75691811aea3adc5378c3d09623f1c7828e9b229a034469a91dd08d214fc6328c7d17e23ab475b8a6f1f8e32ec8c08d75229a2ba46788b5f1d9619ac82d842c981f3e445378c67080a38b463290c1229a351c2b4800f075a39846518e91181e0fec6138c6d1da9477663384051c5a39846078c6518fa2fc48ee8f9119460fec72b8a21060a3e247148f329e0b319c2028e2d18ca43046a88f0520c628d40688e609e0b33c48a68b5f18721aec541809b1f8a40147824fc7a29a3adc5378ae90a7e319463e8bf11d5a46046ba8cf116be43047e38f9118ca31f45f8853f1d5a460474d8f031cde474463384051c5a38e42ff8ea923ba3934648916d1d6e29bc8a6800f0a7e319463e8bf11d5a46046ba84691e0639bc8ee8cf116be3a6c8e88c67080a38b471c85ff1d5243047268c9120e648146c38fe517d637646d6800b1ba232b46328a211cad32b66568c011d22433c7c48d61181e431473089cf190132b66328e56a2db41cc9028ca31b0e3f945f58dd9043a433c6d68d9912ba45b470b4fc7a0c61aec5418fc720b632b46a88acf085932b663384051c5a38e42ff8ea9195a39348394cad987a29ac6328f031cde361c6568bed17d6304c5c94cad98ca3c0c73791d118ce10147168cad227e48146484cad9fca14fc6328c7d17e23ab475b914d230235d435d8b5f19e22a0c6568fc71d363c0c73791d118ce10147168c51229a29bc5748efb1a7e322c65f8caa9df734745378c65218236b40058dd11df63a446138ee698a348146484efba29a31941d68e571df628846b08f88a19f31947818e6f1872319c2028e2d146a1f7c73090cf172530f663384051c5a38e42ff8ea9187a31448a6853f18ca31f45f88ead230235d475b8a6f1fde3c0c73790c119b2418c8ee8e9b18ce101471680d1192236ac7438f911cc2328c51a83fb181e319472b8a21060a3e244a08d351fe131467f28e4d20e53fc67498f329fdf3fbc7f88c50987b3adc5378c3918ce10147168e390bfe30f486a8e49197e3fdc5858e169c9334f463290c1229a14fc63e8bf11d5a46046ba8cd920c63fbc7f88eb714de3c0c7378c67080a34d45678e491702347468a8dd9154a327c74e8b9123752e068e88c67080a38b49028c9099b32d7c66c4eb798ce10147168e390bfe3aa48d4518198ca31f463384051c5a460475b8b811cc2474463384051c5a2e1c633840523b631948608e5716f229ac6b08f031cde30a463e8e2d1c7217fc7548bf1227e46a47268a6f20e6361c69a9129172621147f28d1d1d1a478c5e490630016212c6104b87a40a3242894cc6518ce10147168e390bfe3aa48d48beb08fe44a41898d9722e205145c34b79a3a2319c2028e2d16f2319472b8c651e0639bc89f8beb2066476c6b08c2918fa319c2028e2d1c7217fc7548bf108ea3e1c1898ec521322f247268bc31c192de69028c90a067319463e9181218240cc831899f1fe23adc63384051c5a38e42ff8ea9229a33745bc8d1d1a2e32448d48e4d1b9236ac537907314263a1c8e18fe51f223984651809b1a0a3a446798f0f20ae47dc72a4b79a3a2319c2028e2d240a3242819d1db1ac2319463e91811d6e3c0c73791d118ce1014716903316f2319c2028e2d1c7217fc7548beb1a3a32448d48e4d1b5629bc8398e871b0e3f947308a35225234d442283131726365c83d4b79a40a3242819cc6518fa3c0c73791db1ac2460475b8c67080a38b45c08e61146a40cc89483131d8a2de283dc1b522e1476e8a691db16ba31da6fac7df1ced476e8ed8a6f18ce10147168e390bfe3aa48d451dba3b645346fa8c769a4737448574d059a6234146328f031cde44fc5f58c291a46303c4ea907b20fa36542e18d771f0e11fc38990811f41476e6328c7d2302474463384051c5a43043b991db20c632c48078ee1240a3242807cc6518fa46043b990c123b6418c6588a6b1d6e403a770cc67080a38b471c85ff1d5234747704d8d860a3632807cc67080a38b45c08e6118ce10147168e390bfe3aa48078d871c9a41ca807d03318ce10147168e390bfe3aa48f18fe51c9a41ca609d14d23a2) (ReplayFast.packedGroup 6 0x36925b4cd81161e095469f8cc715d245b46768b2d090e28ec5bb8b6916be3ee409490931f8635ac01281f31ec6455c8318ef1080a3e041d68ebb218238147158d7b17ca360428882a31fc243047108c57029a373a7c0cb5f23ea33fe2eb87929ec72f943c585111ec638543ef8aad0026305c7eb8c9f0bca39e418d821d234633fc26a8f809ec739bc71d8e051c4235ec18d806709aa3d8a850d0731b0e39b4574916d214239a465f864b1f61428672a90ed20e6361c7368cc715d245b46768b2d158643cc51d8af7233632fc5d68ee31f6242848398d871b02356c6a790f319ba33a46738bcf1fc942868508e4f1f823abc7de8fbf218e097c7dd8dfb19e62d126fdcdfb1eae246c5a69188979f1e2c2888215096e2f945e7878b0a2208547d44bcfa2e23dbc5e78bdf1a0e221c0c68359131240e48209047201632448a784051c5a38e42ff8dc906ca0d6c7ad8d41158e31ec8088611189e226c6118fe31a12423c848897d2175453e8ab90dd229e2c7a683cbe50f16144410a84b71cf231e46838d011bc614441b2835b174e3e64143901918be40e45488f9f0c22244c6298829211d378e6f18e871f22328c2029157063643727d4c0131d06327c63c8d011922399c6e48e390bfd2fc661a8c3b1afd46268b688d923112bce5798bf0975f2ebc5f84edb9faa3b6c7d484871a993b6e3648edb0a7e3e5463a51a19faa4682899d13317e13c867ea8f209cb7396c5f8501ba0362fc26e2cbf11faa3712873cfd521cd468e8d18bf0a3bf3f548ef5103a2062fc28b1cfd522c52d267ea91d4a32b46545f84bc197822fc2750cfd51d4135fe7ea8d7e9d4f3a9c5f84d759aea2fc25a2cfd516893efe7ea8fbe9c0b3f547024fbd9faa3ef27e0cfd51f813abe7ea8eae9c433f547104ad381222b4a604cce916664282891c675224621ec78e4c4d8c9634466788d10a093412426a88431899418646a83c7018e429c83090a49a47348c7c34b759faa45b451d90e716e943765f890dd18123a647134b6b94de41cc6c38b6b1fc92c7e7ea8fa897e33f543938bf0a1ff43fc7eacfd514de2c7c5a48e9516c639cc5a19201080a38b471c85ff16e632447268e1720e6395463b8ceb19ca3f9463e8dc89fab2dcc5a19201080a38b471c85ff23513b4640c8f6e98ef331c5a18ed118ed2c7e5a19201080a38b458f920519212c7e58f8d871faa41ca58fcb1f1cda2dcc7264b1f99da2d2474a8b631ce633a45a18c77198e2b3458f4ed1967232fc58f4b9f9a4205347924e0188ea3e1a874cb4b21d2444a64ace0119292d8e5b18b7314de2d0c90084051c5a38e42ff91a896c72b345b98e4d16c62e7c5378cc71da232d48c9918f168648042028e2d1c7217fc63b90731cd2361c7f28b39163e338c6488dc91ebe2d948c080d11cc12d965cf8a6f15ce2d945a48b4318ee002c39b8aa5071a2f245b78dcd1e263c9c632920310424054048917b1856375c7d84f5f8c4632844228b92996b2d0c90084051c5a3f548398fe5196a48146484b65973e29bc6638b4318ee337458f8fd5167239a25b5c84517252dbe5cf918f1f222d0c900840516923a545b78b6b1a1234bc6958d2d194635d48bd8d7b104201e45b28d591da6001480c8e851ebe31545d0904496cb29bc5a19201080a38b45b28e61037643ea580cd2f0ba23c92768cb731c9a446a5b0d0731b0e343a5e4cd1b154a3b146e68bc8996b2d0c63b8ced19ce2c7a5b2cb4318ee0aec5b28b6119693c4e6ac918f1f222d0c90084051c5a31dc15d8b6516c21d642738ca3196a39825cfcb73168648042028e2d1c7217fc8d44b63a31e3e445b98e0920ea35545a19201080a38b463b866705762d8c5b28b61173e356402e831b0d7e05346d992031cc2328c7898ed1062e0e4c5378ddd21de2c0424c8b4b074e392a5cfcb73173e361c7269072973f2e7c8f38b431faa3954690918f1f2248042028eb723ce463c5a19201080a38b461e90669d6f328c75b82151d862e4a7eacb731c993ade5cf918f1a423adc69a8989031a363c7ea8e1b1d5a479c6638d810a222d0c90084051c5a38e42ff8b4916e631dc6978d01178a398435c8acb172639346658c91096e39547198b39163e33846e48c4b183a45ec6088f4f1ea244f45a18c771ab623cc7d88255240544f65d88fa714da44f260ecc1d18364032625cd2f06b2412c0c68b491e4a3d4c62582f71fc631145f04bc59a5e0d64825818d169246047928f5318963f8c6218c45178a2f8425e917aa3031c6431b917a9d6f36042888eb69d5b360428885c51ae22a9464f8eb79a6a32725cfcb43240210147168e390bfe385a73ec2951cf92f265a48f251da634ac0918fa6987b2d0c63b82bb16ca2d8400787c91f1d2f0e2cf82df1da5463e7438ccaa3272d2474a8b6f16d61a24309919296a345b451d8b5098fb17146b88aa518be327c69a8ba6a3f345b451d8b2d19ce27947d88b7d21413c0e65d80d501222b9c7d84c659a36048c7935199a3321afc0a68d28a06b2ed45d98cfc9d3714c45f190969f372e345c78f9aa3d7301c900915f9c7a395a633cc6724022d0c7aa8c0922be3a645f890dd1c4d2aee55d90731b0e39b27cbca6f176a2ecc7cb4c05a0e643d460250df9c9a316c86f51d18c6e1c648af8e569d173aa47264c1f983e3a2a876d16d147643b28b6d16d23a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d488d8cd71286423a834d069186e30ec5e0913b21fe23645ac862b1e122cc46de5069a3d610147168ccb20ce3a1a6efd07f23d6101471686bf1cc23a1c665513ba1d241cc6c38e6d20fe30dc61d90ff057647ac2029179125a468c89d8d590d7e053418d8ddf1de2328c8569068a27730dc61d9179125a468c6908d6121d230bc6168f53000a15cc70d913b223643a48398d871cda39e472a8ec3172541a683f91eb080a38b435f9068a1d347ac2028e2d1c7217fc7548e4c99cb3394874906116aa45e2830d105166230dc61d90ff073a23648bc8cc9125a33cc9078efd1e123d645fe82ff1af635d467791c91f722c4c5689060a1d3441459891eb080a38b471c85ff1d52382483a8d55186e30ec87f88d916b245e44968cf3237e3c241d68197176d3bfe61b8c3b21fe41cc7348d8704aa39b45738bf6a0ff41fc8f584051c5a419c7438ccaa20b30ec61b86330e2e304283fd07f22cb47ac2028e2d1c7217fc75491a8a0ff30dc61d907f1de245948d18d21220a47ac2028e2d185e30b471c85ff1d523bfc61b8c3b22ca468c8828d4b23d610146b08c911b563a1c8748f909dff3bfc6488e4d1ad646545e08dab240a38ec7438beb1d1a37a47c88aa5194637340a68e409dff3bfc6488dab1d0e3e4469a8d59186e30ec83f8ef122ca468c69091051a9647ac2028c2d1862300c651906b1a02221c7a8818c9dff30dc61d907f1de245948d18a6f0ad23484882844921fe272c07791eb080a3bfc69a8d49192236ac7438f91194634040a68db3185e30c45238f3b23e63d126d9cdb322f22d748598cf71aea35ec0808f1d1e2e34fc6ad8e52a1d3328c6808d21185e30b46188c03029a3d4c3a385731ea340ec6c78d271ea1459661b8c3b21fe3d548bc4e539a0245947295105a0fe3bc48bc91eb080a38b42c38c37187643fc15d8e390bfe3aa48569104a0ff30dc61d90ff20fe0c6c8d18f5522f141fe61b8c3b21fe41fc8d18f5522f143be71c85ff1d52382483a8d5514de43bc8744bb79f2e44c283fd07f14de47ac2028e2d1a422edc83f8a6f23d610147168cfd17d22fb46308e3b0ae61eac71a913b166a2eaa67ec6471a4241fc5378c610e8e001470d8d3519f92ede5db8747000a40d46498e390bfe3aa470485c922612ede8f584051c5a30dc61d90ff11b230bc6168f531c8235840528d6b0dde38ec5ac87ab166a3c2459b8bb7172638cc8bf4baba40a37da67eccfd17563cc2630cd21185e30b46308e4099fb305c67e8ba3174a3dba630cc37187643fc46c8d6b10fe38ec5ac87ab1c6a3c245988dbc960b30bc6168b04a0ff41fc8f584051c5a38e42ff8ea91c9a39525e9cbd317b246a47268ed118c145264a19148a0ff15a465f907f1cae08748f58405180e1f246514e579f223a1c665507f986e30ec83f8d350ad2395c71d87ab1c6a45e45ac8c37187643fc46c90b319ee35d46bd8dfd1b7941fe8d18c37187643fc7aa9178960b421c3778b05154938d609891789caf34848f584051c5a38e42ff8c2f185a21fc7208e172267001470d8747128640d42888c9c966b30dc61d90ff11b22d6459a91bd1e122e0c0f98c109dd730dc61d91a31dd644ca847c511193a26246f0cde114de47ac2028e2d1c7217fc6de916d090e28ec8478e5723d610147168e390bfe3a2a72bcbe51caa32fc5738c91199637249028e8721da43347c890671a7e44dc5878ef10a221e2c72b8569180e32744438c1722e238546a88e351c75395e8f584051c5a45b451d8dab240a3a1c8668e6119663bc2603d1eb080a301c72b8d59063608748b58ca2a087195490a508fa3d610147168e390bfe3a2c8f584051c5a38e42ff8dbd1caa41cc6c38b9319223724902842921d92ca68398d871fca21145c94f1fa016305c2218f1f22ea2ca48478c3b208641fc3ce811521fa40348424b299b7a04bc594900d11fe3f7490a841115d93b5e71c85ff1d1545868b08dbd22da272c2218d710016305c63f8aa5193e39e487189131aa2356469c8a6f157e2af46ae8b0b1a7a35148ab8cb722c235c45528c9f1cf2437435f8c7f0886002c60b90e31226455c3c58dbd22da272c5f185c51ede2f7c6a88d590a223b5c69c8dcd206240fc762838d1616347469e8d451ad643ac60e8afd16da2dc46ed8af31eca283c26d8e03205235947944c1d9ad606447138443183932de78e8cb720ca47a47b24c1da4023a645d781bb0b3e30747d650659e3a2c3c78b4c15a2ae35ac54190eb163d33d67c88e2d1946447c8338cf516cd30466bd8d74a01b36f41b586312019481e5f28d810f16144469f8ae922da121c6b58acf240e33fc5958b5d182245b424392071ad62f943c58a3b182a30d461b9065063636548ad506597ca1e2c8b684871cf2221c60b8e771c2a35442168b591c563a446009064982b35d48ad8d7f185a30bc61d8e3b1af638548c680131d4e3734690831b1c8130468318ef11d7634c46088c15218238ac6bf8c351b2a3484776847f183e348460a8c111fa242ec8f2919912ce31e260fc18d08ba170c44885731cf22e9c7c38f2700ba307a63cc0051c3631e2776ceed22e133fe67f842ca40f2d6448d842c9b2b45b451d8e051c4246346bd4d319ad645b451d90631de23aec8608e051afe30d46158d311af6463444e8e211c5634842a58d9520fe481c52690af029a) (ReplayFast.packedGroup 6 0x31a43ac8dc11e9a30647b48d611762347c7608b831d1635447c18b9907da3972615cc2f124e311c6248c2b1fa23d3c8af874722fa311c6218d0b18321d646814f4f9a4e31a43ac8f4e985f45948af874722fa179461a8c6b1c0a35ec6148da91b7a311c6218c4917be2cac8e884e718323da468f8ec11b1a3a2c5b54d8d81d63632634d16521fe457c3a3917d0016334c61a8c6b1c0a35ec6538dbd185248046d48b3117ae39ec7678ecd0bfe3aa46658e4d20e63f944228c051de238cc72a811b13ca31a2669d16514de2d8461a8c6b1c0a35ec653915f185236a46de8c47188631245eb8b2b22f231cc72685ff18b63b3c76684e7214e1d1c002904b206a3b14649895d234a414c7b49141187e3b24888875517253da65e990ff08062cc408d889d1e16427c6a88d3f1e85414e87f8d1b20a5429e87f8c191e7e414e68f8ca91d8222748a14c6ba4022cac88b90df18e6434a86fd0f321be343e8a98b411676343a73dce8723d6419c73d8ea4a2bf457c9004f31910e1d1c7988c6b18312b6e56d9053214d2b6e56d8a491ed141568f586bf029a3b3473dcf0d1ccd31368b291eb1ad236545f88025189944b68f58e8720c6455c9018fdf080a3d548964b8397a63c245c18de69f1f43a48a98cc315d22af467d8aa916ba138c85687931f1e33fc4cc8e7b20aa2cfa66ad0e919aa334c7654f1f9c66332a7c8cf911d0d37ae5e991651ad63c2c7378e2b1692418a743ce8719953b5e76b9207161e39a256cd16515b243025face2d18b2101411a9156a1531e2c8544bef97de1afc39785111ae22fd466b8c7f1bd6002c39b838d14be221478f507f81d618147994fdfa2ca38848604c2d95fa435a6dad1651d4228d47c44c0ba3d62b8450c8cbf1815379687f851b1811304649692009c77320c9004ad995b238128d1d0e905323afa877d16522c6426256ccbf11af531768f58bd318ba04c48f68cdf038a3bbc561862b16ba2c845748f09169635ac60c8d5915b135368a98d4c9d0b2084742517994de2d847548e4c9a1f2ba41d68792959731cc8694c33873a47aa5e9c8d923d52c164e591eaa2ff199c8f550e9857647aa8a9c48723d5317607791eaa1ff28ec8f54c3b847247aa61bc77523d745b46de4b99a0e62d846028d8717322e4a893cb8f171a3b146d685c517793bc668f86131bd1471e5d79200a2cb45945378acd238e3bc489391eb080a38b471c85ff1d5230dc61d90ff1c9a32448398e551b563f9462e90671d0d471e8e391530dde347c5f78d3521d247ac2028e2d1c7217fc754917f17d206d47648b0500161cdc3ac8c1717a630ca8bfd0e923d610147168e390bfe3aa45c98d871c9a41ca8a9cc371876454c8bf91eb080a38b46658e8721fe395456591c722fe41cc6c38d0f21d22e4c8bc814522a62aec87780d123d610147168ccb1d0e39845f48d3501d645c40f28d9922a2296c8d18e3a95973bc45699066a2f345fc88d51a3a2fe2aec8778acf186e30ec8d190ff241e45e28bfd1eb080a38b471c85ff1d5239328a9d12723d610147168e390bfe3aa47f28e4d20e5471e89391eb080a38b471c85ff1d5236f48e3915320ce45fc7f28e4d20e545fe8f584051c5a38e42ff8ea922fe29bc5658c111c9a39a28a9cde522a545fe8f584051c5a38e42ff8ea91c122d448d68aeb1821471e8f584051c5a48146484c11997230dc61d90ff147627946738b2d23f2393c6084de5a24e30dc61d90ff14763a1c6f291c722fe36d44f28ce7165a479c65c8e4f15ce47e46084c33a24e30cc6168d031fbd454e7438dab22a5377e33e8e68a1d3449c8f584051c5a38e42ff8ea91c1243a4888875521df47ac2028e2d21dd2b567628c931bd234fc56a50e9a3d610147168e390bfe3aa489388451fca39348395127a24e36ac6485127986e30ec89391a31a4243a48398d871a1e377c71d907f23d610147168c2f185a3a1c73086bf02ea0f247a980051c363d148f584051c5a38e48748c371876449c8d1907f1d0e398435f90731b0e343c0ba8c2f185a34846ef8e3b07923d4c0028e1b1aea38cc7c88d012236328c8998eff1de13d167a285112235449e89390e91caa3bac6ac90731b0e39b483f91eb080a38b461b8c3b21fe0aec730894b19e9449e7438cca9dd743a48398d871a1e41fc8f584051c5a332c7438eeb1cc205d466b911a9aeb41cc6c38d0f1d1a4412775d0e923d610147168e391d0e38cc6b48eeb23d610147168c37187643fc51d8dbd20ce46346bd8d75189a39a2882cc9d0a22446a6efd0e920e6361c7368c37187643fc8f584051bbe468c8829127186e30ec6ef91a3227643a48398d871cda43fc8478d931b8a30dc61d90ff11b22ff45aa91789b8b35ec6ba91cf1ca9449e778912722f1441687491052235423e61b8c3b21fe45e41d6920ea20b30dc61d8ddf2346441489d90e920e6361c87f88d915e6423c7788dc5211e43a48398d871b0230dc61d8ddf1aca39e41ac89891b3241347838ce51bc137165c98dc522de364a672cd1d1cf9423e87490731b0e36044a1908f21d239548398d871b02144461b8c3b1bbe468c882913b23d610147168e390bfe43fc46c8a3b1a722cdc8b78d9319ca324466591c11c6610a472d508f97261e2c66b908ea2df2cdc5ac916e9bbf377c8348ef121d241fc8f584051c5a45946658e871cc2)) (q (ReplayFast.packedGroup 6 0x455c6058e6922823932613c005040634b42a58c27233241da86fcd2f029a30648af5177a2ae45dc1e1854515b2389c537920116aa437a8bbd20114de2b848ab870b165e2d54785910d198e0bfc7dc8cef15b2437c7134ef18c2645dc778516594de43748b290dd22ae34e48b48d51111e264c5018be71bca264c2558c5b1d4537966f28c5b1d4a355c2ff8c591d5204bc1389043199639347198c8b16d545a653790dd22ae45a4255899f15063a8c56c8e27159e2eea8b4ca6f22ae2cbc65c8e6921ba37948b491411c9945966d49201159e483a645cc15224d45a65378de515c245a47518b2f197231cc5378845225638e462d91c30d72399c7668d0102ea3d747358c8a982b35cc0c2809d15e6445a78bc3ad237d32e65708ed90f1e3be2751ca6f108a17fc7548ea3197238cc6654ea38bfe3aa45378ec31c9a39a265ccd1d1fca39348394fe3830a02747f151698ffe45a25a8cb511bba2bac65c91f8a0cf43746ca802517e133d60f9889d15b12aee8a0914319512b465aa8d931662331c907892d15a23bf417f8fb8987726b40da8b6a9eb333cc49687171eb1318e6318e8695ab30ec56a51eb9d0e47ac6808abb20e6361c88990f313960aec67a840522ae419c8ab89cb1d46286458f8f171ad643aa833d0671cce0c5c60a8f16a1d33a1c8748cf499ff454c67f4d95a2ca36528decbd32379448e5829122962b2c1458a50ffa1fe3022781cf0323d52dd68b28b74a3572f4c8d550d9a1fe4362688cd1123d52b4e56991ea97fb2f4c5fe5143a1fe450a7ead1651faa47548d34da9a2ca36a25b3d0e916cd47268e491eaa31b43fc8c64dbba1fe36ea8cdd19b23d546868b291a0a36b46d48f550ada1d242b28e1d0e9238546fe8df91eaa317462c8f54fd99fb247aa7aacf5523d5483e90791ea9e1b3c348f54d91a1fe3642790d1651e4147b68f691ea9ae745946b9519d97a64672866d0ff21992fde5fb91eaa3af2c148eb51af986e46ba873d16521cd334666891ea9a27454c689510d97a644328efd16523bd458e8b29162969345945a45145a1fe45128e7d1cf23d53cf679e91eaa2d330dc8b452159d4647aa6cbcbad23d53a868b28ea0a1ef43dc8f54d7fa2ca35fa7d8cfb123d539fe73f8f909947328c7c84d6fa1fe35ba727d0ff1c9d355e8338e869d4b3a947434c41a2ca31027d2d1651f493e9e8b28fa69fc745947f14c7198e23e42619ce611d0d38168b28e049dbb30cc76e4bbba2a62eea883d153220d3eee7dd91ea9f873f0c8f54fb99f7247aa710d1651c41447e88f8e8698df43fc6374e1d97a638726fecbd31bf936be8a98dae9d7f43a475f4b85960a2e128bfd17f1aad427e87f909e9eb330cc7ac509da1fe427286dd15321b547668a9851e9d9743a47654f19960a3c625ebcb051e2d37c68748df09e172f4c7854f0997a63c2263ad15308593bf65e98efc9bcf2f4c6f34ef9986e3be2652d0e91c723b347338ca519860e4c58f8b7d1d7d384e62d85ff1c2631d48794e1398b617fc7098ea91b0e39348394e139b1a38ec709870b17263a1c40c906717be2f5c6a8853b0d423a9462c91d9118204bc6cb92149c273a1c5e98d8d163e0f0c71d8e2720ce364c5988d651656384c7848d630ebe35849008e9918b22d1c70e8a7b1ed931d67548e4c9edb02ec7b690dd0b3e20cc0994d8d965630d45bb92011b1a29bc63a916517a63a1c6c68c6b22ae457c6de8c291b522f7c5eb8b2b221a3544315853b0e161a8462d90671d4a31642ff83050abe09c475492151b2e476471f4c759af6437c63a4d8da2ca31ac8ab8c29240236a45bb8c35165636346538bd31b7a2cc45a783ad18b617fc7548e09160e452a653cca718b617fc75491a89b1b45945e98c6b22ae36f46148da916ee30d45958d8d0c5644346bd8acb18e9363662d85ff22f12c1e6168b06994f2f4c8a98dbd0c5644346bd8c7516762d0486d514b9c4e2b64201914a98d745945e98c29240236a46de8b77186a2cac63590dd125a2ff46bd8c7515fa2c0c6538bd322ca48045bb8c35185236a46de8c6b21ba24b45958bfd1af631d486f8a6e994f31cc8d64c6ba2ca3a1c8748c29240236a46358ca719a636348298d590eb239ec6f98ecf1d9a39842ff8e671d5233ec5b38e4d1ca9414e8b29053171e2e346698c2b182e457c6de8c291b5230d46358e051af6311c6218c4917be2f5c61f8ea91c9a446c594917d1a6a44ca594cb2921ea34d47684d8da2ca414c5c78b8d19a6457c61a8c6b1c0a35ec6148da91b7a311c6218c4917be47442738d8d187e3aa472690731a7634f45944d3b89ce2e3c5c68d3b1fca30640ba800522662ef261fd0ff187e2f5c595800520963b144ae8f691d8245445de4c3f9832337468f8ec1113a35ba829d16522be334c6398c2b186a31ac7028d7b194e30a46d48dbd188e310c6248bd716562d8481a8e4d1c2e17fc8298c5b1d9e3b3427390a7000a412c762895d1ed2450461f8ec9223221148984c2ba2ca457c61a8c6b1c0a35ec6148da91b7a311c6218c49165617943a38c2b16c231a45b084e718323da468f8ec11d1531a6634875918323da468f8ec11d1530ae8af874722fa311c6218c2b1a1630643ac9082985745947438c2b155a30bc3a385e5124e0b148af8c3518d638146bd8dbd185236a45988c47188631245ef8bd71656) (ReplayFast.packedGroup 6 0x361c88d8d5714de36f469b8fe5108a2e4c3028be5088643cc26f91710e7e40246ce8ba923623244902913719ce428471391f89ceb39548398fe515a6418c6738e33199547e62028c7099cf41cc7f28b6114de395465f8ae719ce44dc59691f91c9e2b6269bcb6102ea446c28884431a6e250c73a898922ea40f40758a771d3246ba81ed11b1a6e250c5b08e75110e40f45d481750a22110c4c491751dbe305c0c690fd23623a648d7d0731b0e2e4c6ab8dbd223639545b090f31c4e101463891af1dd237f28d8c13d236134de6ab911b1c7241cc6c38d371b7a38e472a85ff16c229bc6658e3308523b0c8768d191dc934de5c98d37042a2f945b081750a22110c6de8e5514de466c8ab9063080a2ecc72a8b6114de466c8398d87082211fc6388e2b21422da48ce8b0f240d2ece8b8873f22ea3a6269bce331995430662690c09dcb37246484c19804a2b62589ce271b522c4c8ab515b96ba2d7c6bf915aa3cf319c5a39200a31307ec8c4919d06ea04c4710915a9bfb48146484fdba40231cc7ed90d3222e38145a38e3d1bfa3b3c8f38c6722ca347c60a8beb08ea30647728f871ab2471c6bd83130b8634dc7628d5b1bd234fc058915708922e126feccb91c9a3aa462d85fe9fb31a4c78b4fdb9972393475485ff18b63f6c68f90dd1eaa48027edd2011fb632e47268ea918b617fa60cd16522be30545f584751dca3e1c8e389411a56373460c4fdba3ce2d1c633916516ba2ba48af873b182a2fac68784751d9e3e1c77283130b8625048e38ec51b9a34ac69b8de91e4a356c0588fdb18e942b68ab90ad1ccd3f6e2249156a3cf36a48f38fdb1a3e3f649004fdba3ce389c88b8fdb1b5237f45f18bb31b262c4c8ab8b491e1a46448a889ad0d722e4c068919e9e1b2a946e691e7222e36a47138bb31b262c4c8ab8b491972393475485ff1c72480471e8f0d1fb2432c7334bb39b52479c6fe8ebf15d21eac713856923e92ed68988bb5176632526fed2011bfa41d46aa91e7222e38147138fdb1b523afc5aa8e3d1e1a3f648b18bb7166e0d8c6f38f091706358c56c8d7b22a60f0c57785310b3e364c8ab8aa5071a3a043af8dcd127a432c73f4dfd94de479c88b8fdb1b52382475485ff1c7237f49008e3d1e1a399c7ec91631a5e43bc0058aa51b3240d46e684bf20a943be71c8da91e1a399c8f391171c7a2f8c7138fdb22c643bc57781911906363470e88f322ae2c4c6de4e1d9a5e42ec2d0857320a93f665aa8b471c4e3afc86e8c671b262cc45898bfd1fb2387456c5055a196306482a8f229bfb48046d491e71c4e382475485ff1c72445c71e8f0d1cce37f46c98b311626455c5a49191154a35b46e68b1f219643747ec8e1d86c638726fecda916aa479c7138ebf0f56454c56c8dfd1b7930b663990d295e7149421a8af29adb1cdc6c68db91cce3c3490051e7a3ce35b46168e091d52316c2ff4d6d9fb62e4c35c85c91ad9479e6d48fdb1b5e35b48f38daf15fa41bc83685c91f2d479e2e48b929fb736a47ed91e7167a2cec6698fdb23ce30b478c8fdb23ce30b47048ea90bfe38e46d48b8d23da337c7d34f199c123aa462d85fe99a7455c6698f191c82002c5c68a6f206a41b2669ccd321b9479e9008e271b523afc5aa91e70f56454c56c8dfd1b79479e88b8e3d1c4e2fa469c8d4b1b262c4c8ab8fd9169206d486e8d1f210e2a946e690cb1cf53f6e7208da9171a3f6c8f68cdf23ce444c7ed8c891dea2fa469c8d1f1f4e455c87287ab16b22a946e6920122be071462e8d4ca1cb37a40a490e4a19734bc3ac8c1896273afc29d8b1316aa4802589cb31221a3c245c4c3c315b1440e6c98b311d7e43749008b551fb214ec8818f089fb3445c7028e271b262cc475f8cc91fb22d547868bfd15b235ec38b91c91dfa0bfc5c48b1321960ecc8524cd38a76334a720ccb918b617fc7548e4c9e33337c68f8b3b167a2fa469c8de91d9234fc872915713da14ec78c4cdf8d12184c57951eda1ba3d549004cd38d0e440c5eb4fa79a3e3afc7648aa51d8a37347d3873719a636e48bb92009f4f3e9c900915f23da462c2cf8cdf1cce1d647205177a316399a7edc7ab16b23afc7138fdb1d7e454c9004fdb95b237f46de4b8d9b523afc3d58ae90ad236bc8fa8e26a2a733dc8f651f596b236f45988dfd1e122b648a991f4971f2e3c5c690dd22c6339439b91611fb532e65b08a6f21e6445c8398cb921ba45dc7f28d1d213235cc6d48fd92401426665c90dd17c641cc6c38b6114de446c72a8443032242640058ec5182e45dc7f28c7f1aba34d435c8f5d19ae2e4c6ac90e3215235446c18bdf23d545de5b080d114dd32e66b490731b0e2d8453786b901a22e4c7f2916122353afe09892009987330c2348ebea2cb11648af4b039606445c8738dbaa33346648b2915714de316c2ff8ea9197243347268c911b92346c7618e68997346648ab8cb9111e3a946ab8a0318b209c48bb8da91aa204bc8218c5b0bfe3aa45f38a6f108a393466590731c66322c7f24cb9a332316c2ff8ea922ae29bc5978cb91c9a39a28ccd15714de2b8459789932332146c5678ef9133a427c873911716762d0486d519994de455c4c9884515c2302c8bb8da922ca466483b8c1517ce29bc89383132402457c5ae83ad1a1e11d422c8c751f0e1aec6c68b1ea0ef31cc895519994de))) (q (q (ReplayFast.packedGroup 6 0x483c9004d379a6e36f25c4c545171134de8798d371c5a10147138ee319ce30046028ecd1c66332a602cee316c229bc83980d11fc939a60488e689dc7300469b8e2d080a3b8c6028ecd21ea455c5f68b6114de466c7344bed9c66332a5f2c81917ca3dba886cb590c56443287ad0f31a6e38b42028e2721ea3f7c8398d8717da2e4c6008c051d9a324466e8b32992341cc6c38bed17262d845378ec31cd12cce6658e331666324487f8e4f183143d68398d8717da2e4c5b08d2114de3b0c72a4bed9dc643cc69b8e2d080a389c5f68e2b240243d45b0878b14de2ba48798e27222e38f41d6920f1fbe348418d91df1e62305c73b8d5123ea358488d904b06b239e273bcb6117ca39da5f6cb611dc643cc69b8e2d080a389c88b8a6f17da3a843ef8df503ca387c6338e3d237e32fa633cd371c5a480420251bf875a358422c91bf19e63f7a65fc4751f1130167718d371c5a10148398d87180a2e4c9008b6114de15a457490f31c5a10147138cbf1c5a10145a38c6721e6445c71e8ecf16c229bc2b491a11fb245945f68d2121be1d1c6e88e009fb3399c67d8fd916ce395265fce2b0f563afc8fa4c0596c21ae45374ee3980241cc6c38b6114de3a9477186b917253b8e6008ea51b2643cc69b8e2d080a389c88b8b611a721e2c40c8be51dc6357c602911b197e087473c8eb3110e06345ef8c171ee237d46a88bf51c561d7c8818b311d7e379c8ef8b57162532fe5b08a6f1a6e30047528ee31caa32fc88d8c5b1b2643cc71684051c4e445c7338393199638cc8d1878b1c5a101418d91df1a42390c7158e7b2401468e7ef8d95094e468c8ac4b139b722c7a771cd3718b6364c716840522ae3b8c8798d931a6e38b42028c011d4a2c4c8ab8b610f16316c71391170a22085472a8ed916c229bc5738bf704aa3c7a76cce671db2340469091a118f2437a76ccfdf18de38cc6654ee39dc62c0c7198cca9b4b369456e4c019a6e38b420290731b0e2d84600915f060a3b645c98ae11b2629ec8cc8f1702ea212c88d85111286110c5638cc49e2f2dac5b04ae196c238b42028ae120e62d845378e2d080a48044228fe521e6389c8af8f171fbe1afc690863702ea0c148ba4ae1a33236f28bad04b06b20f8406d91751e722b848e58d24a097412c5e1917d18813c5e78b8b6120e629bc4228fe51c5a101483f8dcd1d262d840ba830521e6389c537884b1f863f7c31b917d1786320a83fd1991b793c5e4a08b6114de0eb48798e2d080a389c88b8cf3241e3c5c7158d6120fe11d46da507f9c5a10145b091991b7945d631b86bf1e653f0e1d68cf3241e3c5c7158d61146a3cca76ccb611a6e38b42028c0122be0c1490090f31c4e29bc83986051db23f9488d8e55096e3f0c569915709be03ac7ba8aad00263f447499175060a29bc31b90ad20fd45d67ef8cf31e2e358483f8c9b07f634927e1cd371c5a10148798e272402457c76c8d9319ce316c7198cca99ef2d7467b86bb1f85448e6a9809b15b2267c89150ad9c5a10146ac84e70ba242b276ccb6121e638b42028e272236395459c8ed916c2446c28884b7042a18145f29175196626246054ed98a2212dc10a860514de2f948ba8cb30e7e26248ab91711cf211fc35f8e2b1fbe241c5684ae196c229bc5708d511b7a2cbc77c8ed91cd130068798d371c5a10147138c011d313dd67ba8bd51ee1302e5b090731b0e38b42028e5518162e4c3029157223643cc7138a6f15a63f942888c9d12961afc73391c31fbd302e8ab8a6f2332302c6c9512d96b2316a741ccf31e2d48165b08a6f181639a2648c4291cd134de5b08a6f223638e42ff90731b0e355c2218d371866318c35c8fe51a6a32445c9920517ca08547418f711ede35445ef912d1c2a479c18d8b6120e6361c72a8a6f0d722e4c73c8e1b031a08d46a8919b042a15a46de8cbf15ce43cc6b48b5f1a4235a45b08a6f1caa36f48cd90731b0e1ae45c9856915ce43cc5ae8c75220e356c3258b0f21da2f3a5afcb5f16c229bc8cd90f31ab6192c587914f214247e25afcfb118ea2d645af8e2b1cde389c74891df1afe101469690b118e20f4c9038e9f22860d6c6e451e796c2446c2218d5714de395469b8c331a6a41cc6c386b917262f946318fe5042a32449028e831ee235447b78bdf225a08d470a8dbd165a479c2028c71231239bc6268e20a25b2d845378e55233641cc6c386b9172615a45739157080a44b46618e79110e063481d8d8f24062d1c5ae8d2718ea441c6ad8da31945330e6ac8e5516c229bc8cd9157080a418c6de90731b0e1ae45c982150ad232fc5738d21029a328c3e48cc319aa3b2c7128ad919f638ac6b78ebb0a963e448b68d3522ae10146b590731caa361c3e48bad1d862e4c5f68eed240e38c2741cb6114de39546de8d57233641cc6318fe51b0e30cc35c8b93042a32fc6488d350ad238e42ff8aad00263a0c7e88c9f1b9239e48a190ed1ab22c3c6948e551b7a41cc6c38b6114de355c6198c911c7217fc6318fe50d722e4c10a8d351d0637248768b0f0026327c73c8d592286079470f919b0ad22b9c879831b043a4304713840521d2328c7108e25198639bc76b8ea7191a31c2694d15720c61014860814d1a52328c6618ecb19f634c2860d0c11fbd34de6ab8dbd1c7241cc6c38b6114de34dc7f28845172639d40758b6120e6) (ReplayFast.packedGroup 6 0x38e47168b1f24023a645ae81c508ea2f1c2e18941229e36e46e68d5b1cce45f47388c7519f6391c574819d14de31cc7658cbd1fcd3d5674290dd1eaa48026a6d1171d7e36a474291a121ba3d5490051559d0a455457485691a9a2d74900515598e6434a75fd0731fca3f6c8a08e851d7e2d643d5915517063c240f98ad91c4e36bc6164af7a0ce445a7f2ce4d20e53f9e83a8c8f1fce3f9457b8d811cd53a168398e4d1d52316c2ff5119966233a4088909d03423bf2654d0cd195132963ac831b1c723b346528e6714de232c7659021197a31cc88c4c658e1a319468d86fd1a123a125a5c4e717852bee6b98afb15f226b40da911922621d544228b4a9ae73554639907497d72fac6b98dac9bef37dc839d0731b0e34dc5c98b6b1abe2d846de9199240a10147168d569a6f2dac6af8d371e6a3a3468e8d3d1a8a2d845378abf157a34e45f4878b1b3245c46a8911b1caa2c2c25b8f5d18fe3b0c8548d9f19ae34046ae8bdf1d8a356465b91eb1ad6458487584051c5a328c8ad8d56996f2c1465b4d999e6a34dc5f48e8d1a3a07946cc8d7d22363b0e0c88d3696d73cd45b58d371d8635c48318e2b1b06079465c8d9919c9360e7618d7122ae10145b590631c562d8479a878b1a6e2fa47468d1d14de45c46c18d51223639547ae8c7f1b3e335c5f28d011aba3b146ac8bdf194647ac5ae8f211fbe309c75d4d839d8634dc79a8e8d17d22d843c591712236360c6ab91571c5d35c65b08f350f1634dc5f48e8d1a3a35c4764800b2236305c6c191709d8741cc6c38b9316c229bc69b8f351a3a3b0c72a4f3596c229bc79a911b20e63f945b58d3716c229bc5f4814521d23c847378e2b1fbe347c6f4800b182e37446b28bdf1c2a2d8469b8be9223605145b58e6f1c5643a47908fdf1a3e37a439b8a6f1caa2b9c8398fe5197643cc0488ad31e063ec46ab8d5b1c5a2b7458f84049c2b385430280e518c635dc7169165080939be72a90731fca43cc71384051c5a39bc5698d569cdf43cc71384051c5a41cc7f28b6b16c229bc8318e6f16d634dc8748f21223605145b08e211672139c30280eb179939be7378e150c0a318a874cb6b21d238ac6508b6b21d238ac8398fe516c2446c69b814517d239545698b0f1a6a3cf488d8d3703222dac715814517d22ab40f28d991fc6425a79ed17108fe3a92650cd351c2b2d8488d8d37028a2fa48398fe51c2a07946cc8cb90322328270aca6f22e2385423f91571c5e318a65ccaad1fc634da874d0731fca39548798e27080a38b4874906315a6355a874d0f31c4e10146b88e2d223634dc0a28e5516c229bc59c860501d62f341fd8d5921d12ce68398fe516c2318c5374d7196d634dc52d8b491cdd448e08291229acb2d8469a8be496d741cc6c38b6b17262d845378d371caa21147f28d1d1d852dae69b8b6b028a446a5b5cb6b080a38b46b28d3716c229bc6639073103235c47f2911b1caa2ce45738cb90c0a36f46ab8b3116b22b4c7dc82ff1e7a2dac2028e2d1aae36f45b08cb90c0a34dc88d819110322fa407591710e7e07948048d9d1b322ea465091b11ad631c279ecf3d1a3e367c0058aa5182e37347ba8d511bd646f46b08b0119453cf65ac90631fbe3cf456c8bfd125a480a651ce2d1aae328c88f910699732d8453790731ae23f945b584051c5a318a587cb6101a229ba638d19d18e135c65b0878b16d610147168d3714de446c72a8d711eba355c0058d0116b2305c651911f161e365a5b5cd3720e62d84879911716d63f9465c8b8f0f16206488d8e551ae231fc0c88cd71eba002c7628d5d2152356460b8bdf21c635446c191ea997334dc5f1907316c2361c5c98cb91a6e2d848398b6b1fca29bc69a8e8d159e43cc7139117169236b45528c9f220a0c6c7718fde997346646de4b6b96c229bc8798e27222e34dc5b5916319723f7a5b5d0731b0e36f45b08b6b23322e4c8ab8a6f1976300469b90f3223639540c88ca115ce2b4c7d883171e061cdc6ab8e131ab6399c8c28b1e99732b3c7714b6b9a7a2d845b58d3721e6445c5a48c011972389c61d91591a6e2f8c5b08a6f1976446c72a8ae71f6243dc6ad8ea501d6412261dcc3b0e6e34dc5b090f3222e2d246af8a6f1976300470290731b0e38ec6bd8b771b1a36e488d8e5515ce3ec46ad914f217630443198d0d1dba399c743884317c6064406888451afa39845c9800b0e6e03ac8b94c3b9a6e2d8461d90f3222e2f8c7ea911a980343cc88b8e051a6e32e471390731b0e2d8469f8c011b262f8c7528d751bbe39a45c99157103218145a480eb210e3dd26bacc011a6e32e47528be31b2634fc879911720e6361c5b08fe51aea455c8cc8e1317262d4c5b0881902ea34dc5f1800b154a3b1460b8c9f1ede438c882911b17b22fba5a9cd712235421e0f28d991d36421c9008d7b1fbe483c5a98b4f17f935d65b081751a6e2d244258dad193235d2600cd3f20e630047f28d87180a2e4c0cb8b6114de2ba48798e27222e34dc6de919917c62d246d68aa5193e34d45678d7523ea0c6c6088fde980b41cc6008fe521e6445c69b8b6114de2e3c6088e832401300669b90731b0e377c5c98be916b22d845378d3f21e6389c88b8d35159e3b8c7ef8d1f22c637a40058c17161f34fc69b8be916c245c46a88a6f15d231d45878e5499cf35446ad8c749dc7)) (q (ReplayFast.packedGroup 6 0x3a942ff8e8322f130ce8398c3322be11d46918be7182a36f45e38a351f120c4c6e885e516563b14639907321ba39346d68d3f135a45244a1914121fe451c57b4dad843a43746d68f431e9245046ad88f3238e13548a39117163e419c6884b2b98b617fc7548e4c978f41cc7428ecd0bfe3aa47264c33a0e63a14619884b1d9a17fc7548e4c98673a148af9201186611d460a8bc71d0a35445954bc7975e36346a88bc6986735843db8c3322ee3a926a8c5c312823f447498d251aa23aa42ff8ecd146a34d479b4d519c9a41ca595d15f08ea48045f38c151d0a3e1c7c48b2b1aa228d43ef8c331d9a3a9473385ff15523aa470490751aaa30d45728ae9176d30d661a8d131db5348e8398d231a420c6c81b85ff1d523932690d15f08ea348c690916517ce30546b98747000a15cc6e890191fae3e1c5ed8bdd1852471c844859f1bee34bc680814d21722f8438686fd008e3d6a6fbcd73000a3b1460a915f08ea45945f387471ba23e1c61491c715de167c8ab92011a4637dc35f90fb206e40d42ff8e169bef37dc6de8dab1d0a30cc7668ea51cce17fc7198f8f1d522c0c6cb8ddc9ae737dc8ab915f08ea48046918d211ae645945f38c151b7a36ac74290df220e37dc6918c151a42437c8ab915f22ca36f46d58e850626170c80c8ec51b4a471c2cf8aef18ca3b4c35f8ecd0bfe38cc8668dc8a20f3e1c7c48b2b185235448e3859f1da61afc02e8c331d9a3a947168e670bfe391c7c784e315523aa45378c75220e38248d68ae516162c0c8eb8bb71c6634fc2f48eb50a620e34740900b211937767048ddc9a4741cc7428d231d9a17fc7548e4c9a47348c8ab9165182a28d485691651a46455c2738c15128237347698e93146a457c6118d351e6542b67c4847522bd36967eb8da49a472f9c742915f240211d469185ff1c723b3462d90371ab217448568e6719f62cec5548ecb197a31cc8884d23a0e63aa47264d899b123c9a59dd165182a356c59d8849163e36346958d22a06f3a147668c5b20e6474477e915f1b7a2f9c23a903722be11d45f38dbd24022d748e88efd1b1a34ac7c385c312822b747498dcd1e4a3b4c79f8d1f184640e451a847f22ae32a470490751e72351c6738ae515d636c45c94f399a6a3ce281ccd351e6540de8e3859f1da61d1c00281cb1ba240dc81c8e5f21f63b147c38f8920422bbc5e88071146a11fc84591571ad62424809870d195239326b5d0731ad6309430886fd195239326b5cd351e71365e12a8d96995332a48a04efda4023bf48ab8c151b5235ac5ac862b169e3c245988dbc9dfb3bf412e82df238d458e77e916319be445a5a7cc151b522d3c5988dbc969f35ac5a78cf71ad630546d4862b16b23c2c86d8e2715b2100c6de50db982a36a43158b3b1682436a57fcaff157e2be46ee4efd9b7a3bf47139117182a36a486e8b571692455c8e78b5524012d5e86e8efd222e30546d48c1116ae45047269072a39f30546d48b31182235ac7428f0917fa48043858ad92392473c42480c7241e3d625abcd9522322d5c5f84efd9bee30546d490dd1ad636ac77e915715e636f48968e0921a6333c62d8e3319da2b44900512d98223aa48a085ff225a4462667cc151b52304474192009dfb36f486e8d6b182a36a46088b311dfa3aa42ff8ccf18b53bf67269072999f2d643158f08a41f2d549078ccf16623c2477e862b05fe2b4456d8cd0982b305475485ff2036316c9008b5d1a1e31cc8694c159c9a41ca80dcdf72036455c60a8d6b1b56445c8d08d531b262b4c6748c5b1c6533a686e911719da33a46ca8dbb219a31bc5f890d71bba33c45618eef198e3ebc8618acd1f752b4e6a98e091d52316c2ff5123a2462b4c8d64d53a22e468486e901b22ae354c7138ad9182a36f48c6d073231a45047264d9d842636747bf8f7d01662f2c898501ba0363a8488b4e859d0a3afc6d48fdb0892455c7f2901b1a993f9675f8da91fca45947aa4fe59fca3aa42ff8e391d0a3f6c0fd8c591aa23afc6d4906d1d7e36a46e8918b18522b047d2518b9ba2170c8c58e851fb611248ab8db915823e92836cf8901ba457a560cfe51d5217fc71c8e851fb607ec62c844922ae24f475f8da90fa2084c6ce85c31fa609dc6a88dbd17522b047bf80b30c4a12945c98e8120da308c74c8e26a3173a147ed8fe51d5217fc71c8e6724020b9c8c54fdb9fca3f6c8a08ea90bfe38e474291551c4e439c5be8ad91ad233548aa8f5516fa2c7c6958d691c4e2b648738ebf1b5245946a68e851d9e445c7f28fdb2282352c5cf8d5f22821d1c00285731ba240fc80c8e1b2176356c6de8be715762cb46dd8d9102362dd46bb8f87213e19546398d3f1e0246e48d6912b0f162e9a5cfcb9f178636f266ace671382161c2718cd51be22e145eb8b1515ea09545c58101213a2cfc5918b210ae2476456f8b0897872cb46c8811b213e31cc12a912a96fb439c7428b7d1fca3aa42ff8e3921ce3a148da8e6722aa2ddc71d8ebf1b523d548b28d4d1d9e1d648af8a211786374c5e34b7da2ae33dc90050e7a2aa445c7f28fdb2282439c6b48b7716fa2dec71d91171fca3f6c8a090e722ae3afc6d48f5522ca35347428ecf1c4e3aa42ff8d4b24023a645108bc7062625046e68bc31ab232926b4d1571d7e36a48aa8f5522ca35a46a68e851d9e389c7f28ea90bfe) (q (ReplayFast.packedGroup 5 0x38147268ea90bfe316c88c8bfd21ba347c8e8916317c630cc6d48dbd168e38f46c4907316b2389c7268ea90bfe316c71c8bfd21ba474488c9163186636a46958d2f1c762c7c7338aef236a2a945c48dcd1696455a6c4cd891c7635ec5bb8d8d221a455c27390a71de21d1c2b9903b1cbe453c6dc8d351a4a1e9479b4d899a3e2bbc2cf8d8896b341cc6198da91c9a3aa42ff8c5b16b231cc752920097fb41cc7268c731d5217fc5fe8c5aa23330cc6d4911916aa480288cd073223233bc7608c1121ba48046778ec1186636a48af8cf51c4e31cc752515f9d0a33bc2ff8ecd23a2457c71c8efd186636a46de919d18b22b642af892b157620843868d1b20263e8c82281cb1e4e40646958c651f49446662d85ff1d523932608cc331b5236f4608911895b339348394cefa0e63aa47264bfd986636a46088dbd16b22ff46778ad91c4e434c741920099df30cc6d48c111b7a33bc67891c90e2e46ac9004c3398662d1c9004c33a0e630cc6b0915f08ea480469190dd17ce30547428e4d18e63aa42ff8e391d9a316c5ae921520e6393475485ff18b63a147668e3918e630cc6b0915f08ea480469190dd17ce30546de8a351f120c4c2e18dd11d8a4444839915f08ea358460a8e851c9a3aa42ff8ecd146a3e241898ec51ba2480462d8b5d18e641d46aa8aff186633246918be715d2343c88b8ced228245447498e9b036a2bec7cd8c8f108a2ed2749d0732402393475485ff18b62d7468791171c0a0eb48af84751ac230547428ecd146a3e244a08e930b863f4471c8e2d18e630cc69190dd19e62ebc6bd8d8d1b72399c6928d351e6e326c6ac85271a9224ac1828b671c8e31647f391ad0d6a2774462917ea22344445658c9319d6445c7138d9514de3aa42ff8c5b20ea355457f8dbd22b22d448a08e9b036a1d545da4d95975e36546c691411b72399c5548cbd05ba45ac56a8d5b1a1a42ba90ad157242a448c7c78ae9075a343c7338b1f1a6636347c385c31fa642ec5d48d5b19ce33fc63a8c59132624ac6ce512394de444456591231c4d33b686e8dbd19da2cb48338fb902524362619d0731866316c2ff8ea91c9930ce8398d611866455c8af84752402348c86e8be7182a36f490a8b5d22f2470c57483ad1a1e39346398e27163e3aa456c8d8d0bfe267c8c68f871c72451418985c31ba2399c762912722ba34cc73e90af2262356c4c98c74a2f341cc86e9215182a29bc8bc91171c4e2c7c5f88ad91b1a36544cf8f8706263b1464990211c9a31cc8a09145234a39f45f58b931a7e264c5728b2f0b663be28bccc7321a53a9668790d29ac348048af8d2321ba3a146b087b71d9a) (ReplayFast.packedGroup 1 0x1c5a41cc71c85ff1d523932716ce2d080a41cc74292011d9a17fc7548e4ca40348048398b59222e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081041000000000000440000000040400010400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081041000000000000440000000040400010400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  exact peel_all [9,34,40,58,66,102,106,156,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b29,b33,b51,b53,b78,b81,b84,b87,b93,b102,b117]) rfl
