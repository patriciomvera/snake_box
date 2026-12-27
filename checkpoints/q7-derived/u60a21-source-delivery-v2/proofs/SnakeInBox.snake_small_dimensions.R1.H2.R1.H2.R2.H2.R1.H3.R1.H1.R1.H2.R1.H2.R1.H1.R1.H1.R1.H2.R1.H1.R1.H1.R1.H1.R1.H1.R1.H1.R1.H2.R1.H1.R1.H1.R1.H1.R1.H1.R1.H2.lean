import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 116008879808643)) (leaf 68727329169461)) (.fork (.fork (leaf 35738356211743) (leaf 123710025113807)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4489629) (leaf 4243717)) (leaf 4588001)) (.fork (leaf 124805644050563) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 42280214599)) (leaf 52229017165851)) (.fork (.fork (leaf 444985893593) (leaf 123709085573321)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4292973)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 118210990497927)) (leaf 141304358772929)) (.fork (.fork (leaf 4276601) (leaf 132506252353737)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4374835)) (leaf 58383297)) (.fork (leaf 114908697059465) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 762606125262424593148619816980)) (leaf 87420906365063)) (.fork (leaf 44) (leaf 4473289))) (.fork (.fork (.fork (leaf 450892194535) (leaf 1049843277800703140339202981928)) (leaf 123710025162911)) (.fork (leaf 4506001) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926084087873)) (leaf 72019286728707)) (.fork (.fork (leaf 67626206978075) (leaf 4440525)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4538837) (leaf 4522453)) (leaf 110512261111943)) (.fork (leaf 128106594902153) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 127004935774343)) (leaf 55253571)) (.fork (.fork (leaf 136905641205941) (leaf 473711993635)) (leaf 4522493))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 457335431929)) (leaf 136901614280857)) (.fork (leaf 59928820162629) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4424137)) (leaf 4325759)) (.fork (.fork (leaf 4358513) (leaf 4489631)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4292989)) (leaf 99513654485013)) (.fork (leaf 4210951) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4358523)) (leaf 439079592649)) (.fork (leaf 4571549) (leaf 4243789))) (.fork (.fork (.fork (leaf 40132468775) (leaf 35736342732825)) (leaf 46440415236)) (.fork (leaf 458812007165) (leaf 59930430972003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 911196409186092210184164016176)) (leaf 132507057627309)) (.fork (.fork (leaf 42682916941) (leaf 693292363247137775041065943048)) (leaf 57269049))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 443375084243)) (leaf 121510330736837)) (.fork (leaf 66527500738601) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4391297)) (leaf 48934106603603)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 136904835899561)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 54352341) (leaf 53331750395921)) (leaf 4424093)) (.fork (leaf 53959077) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 53614971)) (leaf 54303183)) (.fork (.fork (leaf 47834058006599) (leaf 455321920243)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4538849)) (leaf 101717107974313)) (.fork (leaf 118208171548823) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 55531042054213)) (leaf 693292364427837485998026178568)) (.fork (leaf 99516339658901) (leaf 58384695))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4243781)) (leaf 4227357)) (.fork (leaf 57039645) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1143923699357457876775989264462)) (leaf 69825364418591)) (.fork (.fork (leaf 4374801) (leaf 120406926254107)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 140202833862863)) (leaf 4473241)) (.fork (leaf 4432411) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 55974555)) (leaf 57088803)) (.fork (.fork (leaf 99515801968661) (leaf 4489665)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4440523) (leaf 4563499)) (leaf 34637770743823)) (.fork (leaf 935920755438411884356153589818) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 132506252353741)) (leaf 53778831)) (.fork (.fork (leaf 4227437) (leaf 56515293)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 42145980485) (leaf 53221707)) (leaf 990414901474535384244131266576)) (.fork (leaf 56482521) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4374837)) (leaf 4325661)) (.fork (leaf 68727060930605) (leaf 4276553))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1010224360840251973481320742936)) (leaf 65426915254343)) (.fork (leaf 52883652708) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 123709890863261)) (leaf 123709622493385)) (.fork (.fork (leaf 53017886822) (leaf 58039191)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 136904835670185)) (leaf 130304007577645)) (.fork (leaf 4489725) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1025081454921766890906921844766)) (leaf 464718308107)) (.fork (.fork (leaf 4334095) (leaf 7129)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 673482905652448238364382052364)) (leaf 123709890928845)) (.fork (leaf 458543538941) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 43433863553039)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4243837) (leaf 34637770743847)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4211019)) (leaf 70927023743073)) (.fork (leaf 4588027) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140203773255855)) (leaf 58006419)) (.fork (leaf 70926889607261) (leaf 4276579))) (.fork (.fork (.fork (leaf 122) (leaf 97318389293101)) (leaf 67626341195803)) (.fork (leaf 138003407855771) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 460154348287)) (leaf 4309317)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4465183)) (leaf 54335955))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 127008828350631)) (leaf 469282267927)) (.fork (leaf 132503030833297) (leaf 47830433718279)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 85214097530899)) (leaf 52822711)) (.fork (.fork (leaf 4530727) (leaf 109410601984131)) (leaf 4211015))) (.fork (.fork (.fork (leaf 53926305) (leaf 30239724216359)) (leaf 140204444672231)) (.fork (leaf 4227429) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4292929)) (leaf 457066963705)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 51129505521691)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4325757) (leaf 454113813233)) (leaf 4571547)) (.fork (leaf 76425118900227) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 802244385921482852506127581188)) (leaf 106114751766673)) (.fork (leaf 141304358969569) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 62125695688749)) (leaf 732911280207620468745741565960)) (.fork (leaf 35738356211759) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4342021)) (leaf 80814775779332)) (.fork (.fork (leaf 53565813) (leaf 643)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 57990033)) (leaf 454248047345)) (.fork (leaf 55761537) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140200686117023)) (leaf 95111849811981)) (.fork (.fork (leaf 4571529) (leaf 657)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 96211495673871)) (leaf 70926889394241)) (.fork (leaf 861672762837928402911926845516) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 132504104607917)) (leaf 99517413531813)) (.fork (.fork (leaf 623) (leaf 437468783299)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4260137) (leaf 70926084087889)) (leaf 53942691)) (.fork (leaf 437334549187) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 58384753)) (leaf 1084509830362490931464203714614)) (.fork (leaf 139103322218653) (leaf 42414448713))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 5021876)) (leaf 87421577486363)) (.fork (leaf 85214231748619) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4465183)) (leaf 434515632827)) (.fork (.fork (leaf 4489697) (leaf 47380054034)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53598585) (leaf 4489713)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 441898509007)) (leaf 56171187)) (.fork (.fork (leaf 137997233119323) (leaf 140204577906811)) (leaf 4555265))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 64328745918563)) (leaf 455590388467)) (.fork (leaf 140204713140347) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1158785629216065251710269030484)) (leaf 57645927)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 70922862534689)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 106115691323567)) (leaf 841863303177095435342177665044)) (.fork (leaf 132505178595533) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 35736342749209)) (leaf 464315605771)) (.fork (leaf 443643552467) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 56122029) (leaf 46173003905)) (leaf 4506085)) (.fork (leaf 635) (leaf 688339999733882083300511727622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 134702322327605)) (leaf 106114751783085)) (.fork (.fork (leaf 4440533) (leaf 53331750412305)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4276485) (leaf 1163730740281207899548793618518)) (leaf 114912724066449)) (.fork (leaf 4235779) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53385567)) (leaf 132507192058031)) (.fork (.fork (leaf 44535388905489) (leaf 4555255)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4325659) (leaf 4424089)) (leaf 452368769771)) (.fork (leaf 85214097530891) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 53689057392)) (leaf 68726792233005)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 836910939368709853920291733522)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4424193) (leaf 107212249784323)) (leaf 66526426882133)) (.fork (leaf 123709085556881) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 70926084202577)) (leaf 1143928535060736335292688089166)) (.fork (leaf 95115071037453) (leaf 56711925))) (.fork (.fork (.fork (leaf 4424185) (leaf 72018481422339)) (leaf 470758843163)) (.fork (leaf 101716973494325) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 62129722662957)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 53332555702301)) (leaf 5218911))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 66528037642341)) (leaf 53330676293649)) (.fork (leaf 123709890896077) (leaf 44535388872717)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 48934106603545)) (leaf 139103322218701)) (.fork (.fork (leaf 575) (leaf 585)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4571575)) (leaf 671)) (.fork (leaf 30238247673863) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 29139004497941)) (leaf 54494462076)) (.fork (.fork (leaf 469013799703) (leaf 99517815234611)) (leaf 172))) (.fork (.fork (.fork (leaf 4374829) (leaf 114912724066501)) (leaf 4489675)) (.fork (leaf 141303956250817) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 124807791796355)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4374789) (leaf 470356140827))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 57219891)) (leaf 4522465)) (.fork (leaf 871577492225609516479488393248) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4538781)) (leaf 56531679)) (.fork (.fork (leaf 140202833862871) (leaf 4555239)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 62127843434573)) (leaf 47833655336967)) (.fork (leaf 4473319) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4522393)) (leaf 58384717)) (.fork (.fork (leaf 4522423) (leaf 106115288703129)) (leaf 681))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4366867)) (leaf 53332287332425)) (.fork (leaf 473577759523) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4555249)) (leaf 70926621122649)) (.fork (.fork (leaf 453979579121) (leaf 633)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709085556937)) (leaf 653)) (.fork (leaf 631) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 51133264076869)) (leaf 4407783)) (.fork (leaf 1079557465668652625655670014100) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4391269) (leaf 23641312026627)) (leaf 44535523156043)) (.fork (leaf 4432411) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 136905775440055)) (leaf 139103053652125)) (.fork (.fork (leaf 7194383321030331514884) (leaf 29139004465157)) (leaf 4325657))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 438945358537)) (leaf 673482905652376172523805573128)) (.fork (leaf 4456905) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 43891023967)) (leaf 123710025179351)) (.fork (.fork (leaf 48051224604) (leaf 55531042086981)) (leaf 4424141))) (.fork (.fork (.fork (leaf 4538779) (leaf 4522395)) (leaf 69827243728959)) (.fork (leaf 58384761) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 72019286777859)) (leaf 4506061)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 140200551833759)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 822053844696854088489839919116)) (leaf 4456953)) (.fork (leaf 105015642808479) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 109411541508227)) (leaf 4292939)) (.fork (leaf 4325729) (leaf 56498907))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 106115557138605)) (leaf 4309293)) (.fork (leaf 100615985488007) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 432904823479)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 4555261)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 460020114175) (leaf 45099130993)) (leaf 1158785629363639204299945443412)) (.fork (leaf 693292364427837485998026178580) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 141303956250849)) (leaf 4391267)) (.fork (.fork (leaf 4391295) (leaf 1262776220732490710621275799678)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 56367819) (leaf 2163392811492445440261135065858036871672676356)) (leaf 112713566560333)) (.fork (leaf 655) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 42951385169)) (leaf 5014110)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 135805726941411)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4243787) (leaf 14844950634499)) (leaf 48933703852103)) (.fork (leaf 70927023825015) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 47830836387863)) (leaf 61026049810447)) (.fork (leaf 50601672770) (leaf 4358465))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 48934106112023)) (leaf 136903762026697)) (.fork (leaf 51132727140365) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 34638307647519)) (leaf 24740152582149)) (.fork (.fork (leaf 120407060602907) (leaf 4506057)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 1084509830141125496230477217846)) (leaf 123709622509769)) (.fork (leaf 99509359501333) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 16084238292916330507)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4440475) (leaf 112705378295877)) (leaf 55777923))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 577)) (leaf 74225826193411)) (.fork (leaf 46734143692805) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 54712833)) (leaf 645)) (.fork (.fork (leaf 62125695672361) (leaf 132507057823917)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 55450203) (leaf 625)) (leaf 30238650343447)) (.fork (leaf 128107132035209) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 55237185)) (leaf 136904298930377)) (.fork (leaf 4407767) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 68726792429613)) (leaf 58384669)) (.fork (leaf 4424149) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 11 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 141304358969585)) (leaf 4424161)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 4456841)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4424189) (leaf 1257824460501553204927940493436)) (leaf 629)) (.fork (leaf 641) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123709085573325)) (leaf 70926889607285)) (.fork (.fork (leaf 55528894341157) (leaf 53975463)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 15971647750865510403)) (leaf 119309428007063)) (.fork (leaf 101716972740661) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 123709622395033)) (leaf 4301323)) (.fork (.fork (leaf 53205321) (leaf 66528305913909)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4227409) (leaf 4440571)) (leaf 473443525411)) (.fork (leaf 4227405) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 139105067032699)) (leaf 35737953542169)) (.fork (leaf 53330676293663) (leaf 53401953))) (.fork (.fork (.fork (leaf 55220799) (leaf 4505991)) (leaf 14844816416771)) (.fork (leaf 136905372803273) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 945862961526514563876414799934)) (leaf 4309361)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 125909316690019)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4506097) (leaf 67626072694811)) (leaf 931005867666333555936184696888)) (.fork (leaf 4243811) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 861672761804897222335639683100)) (leaf 45501833335)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4555257)) (leaf 4440451))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55040553)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4358501) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 135805324288227)) (leaf 99509627953173)) (.fork (.fork (leaf 70927023349823) (leaf 54499815)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 57285435) (leaf 62126769446957)) (leaf 1153833264669796396540917596242)) (.fork (leaf 62127843385361) (leaf 4342085)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4440477)) (leaf 46843117578)) (.fork (leaf 44535523123217) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 113810124972175)) (leaf 55433817)) (.fork (leaf 123710025162959) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 452637237995)) (leaf 4342093)) (.fork (.fork (leaf 96210421899303) (leaf 66528440164409)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 467537224469) (leaf 66526963769429)) (leaf 4276521)) (.fork (leaf 58022805) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 92919001391241)) (leaf 4587977)) (.fork (.fork (leaf 4489679) (leaf 931005867666333557036501762104)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 16084304263614980227)) (leaf 4555235)) (.fork (leaf 70927023611969) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 66527500738633)) (leaf 35737416605737)) (.fork (.fork (leaf 58384665) (leaf 137997098901595)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 119311307448473)) (leaf 4399639)) (.fork (leaf 4358441) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4506059)) (leaf 443509318355)) (.fork (leaf 140204578660475) (leaf 4391243))) (.fork (.fork (.fork (leaf 4342099) (leaf 58384737)) (leaf 53582199)) (.fork (leaf 55204413) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 14 3 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 85218258280459)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 123709622493337) (leaf 57629541)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 127007486189767)) (leaf 436126442177)) (.fork (leaf 439213826761) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 478275953455)) (leaf 40669405231)) (.fork (.fork (leaf 57662313) (leaf 4243805)) (leaf 4235779))) (.fork (.fork (.fork (leaf 55941783) (leaf 44535522664463)) (leaf 871577492225609516479488393296)) (.fork (leaf 56908557) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 56695539)) (leaf 62129453998121)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 4276569)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4489723) (leaf 4342039)) (leaf 4596271)) (.fork (leaf 4227417) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 688339999733990172990103502854)) (leaf 4342049)) (.fork (leaf 57105189) (leaf 4456863))) (.fork (.fork (.fork (leaf 4325685) (leaf 4260209)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973658265) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 112706183602245)) (leaf 86322065793051)) (.fork (.fork (leaf 31339772813353) (leaf 66528037642313)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 54139323) (leaf 1143928535577249675704961974350)) (leaf 51944013910)) (.fork (leaf 53823291506) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4374811)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 457201197817) (leaf 458677773053)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4587983) (leaf 58219437)) (leaf 4227333)) (.fork (leaf 4211023) (leaf 822053845287203942044074016780))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 1138976170883411369896697168012)) (leaf 4407759)) (.fork (.fork (leaf 4473317) (leaf 4292877)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4227393) (leaf 4227369)) (leaf 53332287299617)) (.fork (leaf 95117218521101) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 451026428647)) (leaf 62129454227497)) (.fork (leaf 14844279480323) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 4292987) (leaf 117110136348821)) (leaf 1129071441495734758279361364040)) (.fork (leaf 37934560485379) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 70926621139033)) (leaf 615)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 464584073995)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 42817151055) (leaf 970595771292620742025836265480)) (leaf 461765157637)) (.fork (leaf 4374813) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 101717107974297)) (leaf 4309253)) (.fork (.fork (leaf 64328477483107) (leaf 4276581)) (leaf 53746059))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 70926084202601)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 137997233135739)) (leaf 29140078370853)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4260113)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 53328528744465)) (leaf 55056939)) (.fork (leaf 53331750035473) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 139103322218709)) (leaf 136904835801289)) (.fork (leaf 56187573) (leaf 4571545))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 56302275)) (leaf 4407803)) (.fork (leaf 807196751205662006868798095366) (leaf 95115071168557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407687)) (leaf 80823433846787)) (.fork (.fork (leaf 118208171532423) (leaf 4268551)) (leaf 4391281))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 56154801)) (leaf 4522491)) (.fork (leaf 96214716899371) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 648721082183211673325238550535)) (leaf 46732801122309)) (.fork (.fork (leaf 96214716899367) (leaf 53332287348761)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4456857) (leaf 140200686117047)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1084492905179650891422031331382)) (leaf 139100905971885)) (.fork (.fork (leaf 4276503) (leaf 1158785629363652716749034913876)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4292893) (leaf 87421577420827)) (leaf 85214231765019)) (.fork (leaf 1158785629363652716749034520660) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 466060649233)) (leaf 4440573)) (.fork (leaf 117111747322053) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4571561) (leaf 68727732084829)) (leaf 4358451)) (.fork (leaf 70926084153425) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 679)) (leaf 55401045)) (.fork (.fork (leaf 130307497500845) (leaf 18144022454287)) (leaf 4506063))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 55630449)) (leaf 141304224555201)) (.fork (leaf 53332555767837) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 891386950410734484999266664520)) (leaf 35736342749201)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 62129722695761)) (leaf 4506087))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 139104664461493)) (leaf 473980461859)) (.fork (leaf 48856629288) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 127008962797667)) (leaf 4456887)) (.fork (.fork (leaf 141304224751841) (leaf 1129071441495734758279226654792)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 51809779796) (leaf 42334217674757)) (leaf 56892171)) (.fork (leaf 18143888236565) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 85222151577731)) (leaf 53332555767885)) (.fork (leaf 35737416622125) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 57056031) (leaf 86322064891931)) (leaf 4301323)) (.fork (leaf 473846227747) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 131404458745903)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4227361) (leaf 66524279119897)) (leaf 4243739))) (.fork (.fork (.fork (leaf 475054334761) (leaf 76424849481731)) (leaf 663578176264681548157429039108)) (.fork (leaf 25840603750407) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1188499817268455151218130681952)) (leaf 4440531)) (.fork (.fork (leaf 53795217) (leaf 33538661785629)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4342041)) (leaf 85218258313243)) (.fork (leaf 583) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 68725987057749)) (leaf 58186665)) (.fork (.fork (leaf 92918464454791) (leaf 713101823203226734181224775704)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 72019286745091)) (leaf 134705544077493)) (.fork (leaf 68727597867061) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 26)) (leaf 639)) (.fork (leaf 53008689) (leaf 4522461))) (.fork (.fork (.fork (leaf 4506083) (leaf 121510330736797)) (leaf 463241732871)) (.fork (leaf 4506055) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 96210421899279)) (leaf 35736342732817)) (.fork (.fork (leaf 54663675) (leaf 4374849)) (leaf 4522391))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 97318390276241)) (leaf 114912858317001)) (.fork (leaf 29138736029701) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 30239321546759)) (leaf 4260193)) (.fork (.fork (leaf 4243795) (leaf 841863304062557166928214392852)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 46734412161093)) (leaf 25839664226311)) (.fork (leaf 4243835) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4391293)) (leaf 68725718556749)) (.fork (.fork (leaf 106115691372719) (leaf 1188490447982663666200514658400)) (leaf 53002939))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 141304224686305)) (leaf 95115071070253)) (.fork (leaf 931005867408065628105368862776) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 911196409186092210183895384112)) (leaf 45631544647683)) (.fork (leaf 1143928535577249675705230868558) (leaf 133))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 69823216607263)) (leaf 4522389)) (.fork (leaf 35737953558581) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 69825498701903)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 4587973) (leaf 140204310323383)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 70926621089889)) (leaf 58384685)) (.fork (leaf 53332690018391) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53332555735117)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 58203051) (leaf 127005338427527)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4309357) (leaf 461630923525)) (leaf 599)) (.fork (leaf 16079734143533146123) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 455858856691)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4292909) (leaf 58384705)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4243741)) (leaf 96214716899343)) (.fork (leaf 58384693) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 51132727140421)) (leaf 136905775440087)) (.fork (leaf 4522451) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 58384741) (leaf 4342101)) (leaf 106114751766697)) (.fork (leaf 4325725) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1208304440340565946931072008296)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 99509896421429)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53286355050)) (leaf 822024830477183337389646970892)) (.fork (leaf 57613155) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 70927023743041)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 99509896388629) (leaf 138003542139035)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 43756789853) (leaf 649)) (leaf 54122937)) (.fork (leaf 4424129) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4211043)) (leaf 136905372803303)) (.fork (.fork (leaf 21441483431939) (leaf 89619258433539)) (leaf 4325717))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43435608825863)) (leaf 131407143362735)) (.fork (leaf 123709622509721) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 50064736314)) (leaf 4530727)) (.fork (leaf 66526426865689) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 141304358904033)) (leaf 54680061)) (.fork (leaf 665) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 467671458581)) (leaf 4309265)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 119311441272983)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140204444672215)) (leaf 87421443301511)) (.fork (leaf 1005271995260933923337441165334) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 673482904471784551806394269704)) (leaf 98)) (.fork (.fork (leaf 647) (leaf 871577492225609516479219892256)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 140204578889967)) (leaf 4210991)) (.fork (leaf 99517816021045) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 57596769)) (leaf 53331750395977)) (.fork (.fork (leaf 42334217707533) (leaf 110512261243017)) (leaf 56859399))) (.fork (.fork (.fork (leaf 54696447) (leaf 4325753)) (leaf 111610833232003)) (.fork (leaf 110511187435657) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4473337)) (leaf 1005271996146377638875499642902)) (.fork (leaf 53332689936415) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4440501)) (leaf 139104127393965)) (.fork (leaf 70926889525345) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 475188568873)) (leaf 4571527)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4309347)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1138976170440675999679115264076)) (leaf 1188499817268446144018875940960)) (.fork (leaf 120406926319643) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 95118293082253)) (leaf 70926620958785)) (.fork (.fork (leaf 127008828317795) (leaf 4456849)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 56875785)) (leaf 118209782210711)) (.fork (leaf 130) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4555259)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 461496689413) (leaf 1105924)) (leaf 5021748))) (.fork (.fork (.fork (leaf 435992208065) (leaf 469148033815)) (leaf 250)) (.fork (leaf 1188499817268455153417153937504) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 52642485)) (leaf 120407194820635)) (.fork (leaf 45636067449) (leaf 4227345))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4366867)) (leaf 4268551)) (.fork (leaf 455456154355) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 53328528793617)) (leaf 69826572574767)) (.fork (.fork (leaf 17043571204103) (leaf 61027123585063)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 673) (leaf 35738356146207)) (leaf 4358525)) (.fork (leaf 127007083520135) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 136904298930391)) (leaf 54876693)) (.fork (.fork (leaf 4276505) (leaf 85218258296859)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 445120127705)) (leaf 911196409186092209084383756336)) (.fork (leaf 112711552868493) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 66524816023605)) (leaf 96217938911367)) (.fork (.fork (leaf 51407077454) (leaf 118207768879239)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 56679153) (leaf 46574649350)) (leaf 55958169)) (.fork (leaf 52212482138) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 881482221023039860632889884708)) (leaf 4587989)) (.fork (leaf 51132995575877) (leaf 4374825))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 125908377215173)) (leaf 89620063739907)) (.fork (leaf 121506572230797) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 54155709)) (leaf 4522421)) (.fork (.fork (leaf 56548065) (leaf 140203907735783)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 455724622579) (leaf 66524279136309)) (leaf 4342043)) (.fork (leaf 136904298930329) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 132506789388489)) (leaf 4522397)) (.fork (.fork (leaf 464852542219) (leaf 56924943)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571523) (leaf 99509359386645)) (leaf 846815668756404478836625424406)) (.fork (leaf 55073325) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4309289)) (leaf 4505993)) (.fork (.fork (leaf 4210971) (leaf 87421711769627)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 92919001325703)) (leaf 42336097181701)) (.fork (leaf 4538777) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 40266702889)) (leaf 955748349207967563039883952259)) (.fork (leaf 128107132035271) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4456959) (leaf 812149115899509319876720754696)) (leaf 72018749874179)) (.fork (leaf 4538821) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 26941189365801)) (leaf 54532587)) (.fork (.fork (leaf 132503030849709) (leaf 53762445)) (leaf 56351433))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 61027123585067)) (leaf 4210999)) (.fork (leaf 31339638497305) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 53331750363153)) (leaf 124808194449539)) (.fork (.fork (leaf 4587981) (leaf 30239724199943)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 136904835915945)) (leaf 56138415)) (.fork (leaf 83022322917507) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4342045)) (leaf 141304358985975)) (.fork (.fork (leaf 53330676293661) (leaf 4292941)) (leaf 55024167))) (.fork (.fork (.fork (leaf 58384681) (leaf 4358445)) (leaf 861672762837928402911926845468)) (.fork (leaf 4407711) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 95110776004621)) (leaf 140202833862815)) (.fork (leaf 911196409186092210184164016208) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53025075)) (leaf 125909315919971)) (.fork (leaf 101715094462601) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 693292364427837482149534138376)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 123709085573265) (leaf 54843921)) (leaf 4555191))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1267728283084220674327277469824)) (leaf 62128917192777)) (.fork (leaf 4325697) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 39058595863)) (leaf 69823350956063)) (.fork (.fork (leaf 58384725) (leaf 58384767)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1247920940039705221737177874552)) (leaf 31339772813337)) (.fork (leaf 55530505150469) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 100615985504407)) (leaf 4497955)) (.fork (.fork (leaf 113811198697607) (leaf 732911281978543932467369508872)) (leaf 4227441))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4292891)) (leaf 4325755)) (.fork (leaf 100617059360903) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 57072417)) (leaf 4260161)) (.fork (leaf 136905775308983) (leaf 54483429))) (.fork (.fork (.fork (leaf 44964896879) (leaf 443777786579)) (leaf 24740957888517)) (.fork (leaf 437603017411) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30ee61d85ab0625323e4108c45169a2d246234c7387222e7c5cd8b9518de1f2451c85c31596318436e8c7309f9322e6328c5f0ab222e450f80c30b8629646204c8d924e1b142b58c7f0b8a11e46468c3b181631ec1a7848906260e8c2d584b1054604fc6454c8d86060fac1894c5987e231641044c8b8a52082263fc8ff181631fa644c2970f8e2fdc5fd8904990f07ac6068c8584ca0822641cc0d190323fc63fc977041131ee61b8a8916ea2dcc143819b0e0e30f263ecc5f160a2c0c57e8c7d16062bf463782b5176e2eec63d865a98fb28e45dc8bbf056a196c38c80c298f7312438c825d18f3287c63bc5c314b131d661a88f714ee2c1c582805f0832253c27e8a39101a0ffc639c971087131c654e8b0315fa11c4322802d18cd31be62f839101861f2438c85c30cb629645e08c6d84ba3122635c6110b8a11e41f583129893277c6248ac11586253c27e808b0951312661a88f701f62034045894f158e13f2634cc6518be31a42ac8a1f0b8622e40618c4114b209740458c4909fa2bdc5dd82b498931acc2ac8a1f0b86030c45c8c4898d3317c63288b90ab2030c57d8b0118cf0ad45db865a98cb1acc62fc21918c7221412e89df18c2318c5618ac718bd318e63182db0f1a22141ac825d1472022c5cb84fc98c703ec25488f7186a2b044a78b8f172213f451c867b06b21e32630cac51592317e53b8c35129e317640688f698b70c0c1f5847898b314a440b4c57846e1ff262ac4710722044c3d68a7d0bce03744de80f311cd31462388bc3177a3142629c8ff0c2225dc40b8c4a98a32a740168645189f196c57b82b4989b10e427e4c4b87e230141044c498cb631045e08a5909fa09740454c4784be0182621c9d91885311633b8c438f561132620cc4115ee2bfc15a8bb91471310632d8bb7177e0ad457c8a38987f11945b887be987b119461287be9877282461cc993186f2a241c04c358df61782619c9970aed30c63188576985f117c2bb4c2d806215da615c2450aed30a62bb82c30391309e2bb88dd039130962bb83b90391308e2eb8664984308ac3324c1f8ec6199260ec4110cc9306e02a8664983329b43324c1792521fba60aca4d0fdd304e43e87ee98231ffc3f74c0f8e621fba606c7ef0cba125a605c7ef056e125a604c7ef01b6125a603c7ef147a125a602c7ef10d6125a601c57703ca0392600c577079203925ffc577002a03925fec577154e03925fdc7ef0ff60eda5fcc7ef093e0eda5fbc7ef01da0eda5fac7ef11ca0eda5f9c9f50cc92fc6194866497df21643324bed89d219925f5c1410cc92fa649d866497cf171c3324be5843e19925f1c7510cc92f86202866497bf01243324bdd8cca00bc1604bdb8cca14241604bd98cca05841604bd7876e029c3f74bd5876e1a6c3f74bd3876e0c043f74bd18c1e03925e7c79501c92f361e780e49797005c0724bc9890e03925e3c0e51462236a5e2c0e5066e236a5e1c0e509ee236a5e0c0e51296236a5dfc0e50bb2236a5dec0e5045a236a5ddc0e50826236a5dcc0e500ae236a5dbc0e514de236a5dac0e510020eda5d9c0e501e20eda5d8c0e511d60eda5d7c7170cc92eb61c78664975722dc3324ba9876e155c0724ba791ea0eda5d2caa9076d2e8e1cf83b697430edc0a48000973f0edc4a28000973b0edc2e7800097370edc112800097330edc3ac8000972f0edc2058000972b0edc026800097270edc533800097230edc3768000971f0edc1b48000971b048c0e44b8b8b6a07225c4c6d503912e1e1a681c8970b01d40e44b83939607225c0c2c903912dfe3fb81c896fb12740e44b7b83922ae42bb4b7983921ce42bb4b77876207225bac1c9057215da5b9c1c9148615da5b8c1c910e615da5b7c44505812db604c82c096d727b41604b698d160b025b3c2f105812d9641282c096c706ec24b4b619372125a5afc659092d2d76159849696b71f8424b4b59892e177c3f74b578466125a5aac1c90286236a5a9c1c9127a236a5a8c1c90b92236a5a7c1c90442236a5a6ca9b05812d2e0c182c0969325f41604b478c320b025a2c26d05812d0e3ce82c09683110c1604b3f93d20b0259ec68505812cee17582c09673207c1604b37858201cc3324b35858227243324b338cd20b02598c2c1058a1992597c2c10fe61992596c2c109321992595c2c101ce1992594c2c111be1992593c2c10af61992592c2c1039e1992591c2c10e6e1992590c47305812c7e24088da963b033c46d4b1b9456236a58cc6bf11b52c5e3ad88da962b29a446d4b138dde236a588c36b11b52c3e46d87a101c92c3646d809701c92c2e46d89eb01c92c2634488da960f236c41180e4960b236c08580e49607236c2cd80e49603236c1ec80e495ff236c01080e495fb236c54780e495f7236c1c280e495f3236c45480e495ef236c2a580e495eb236c27d800095e7236c0a8800095e3236c4a6800095df236c2ee800095db0b041a9866495d705bc1604ae992d60b02573c5ff05812b9612b82c095c71e0c1604ae1885a0b0256fc00113aa236a56ec0010ce6236a56dc00105a6236a56cc61300012b5e133800095ab1e640004ad387a60002568c01b00012b3e000891b076d2b3600085ad076d2b2e0008875076d2b26000895b076d2b1e00085ef076d2b160008421076d2b0e000806f076d2b0600089c5076d) (ReplayFast.packedGroup 6 0x12243938415006e261c2c4816a9c8b309c2328313124e18bc3a78e43899239065508a229c0f10547034e3f8e9e249a62ccdd51812303462c4e3d916211a271dc533105137ee6fd80b89c731efc71bc8a30f6d378e6a58de29b2f365c6bd4e35894618941084e3387661b02625c1eb0f2e09940818c4a9c63132461ec45b0c5e228c61e4dbd99f636f2717cd450ec1388e4e78e229adf35bc1894e2d8faa2112715c0ff108938a617c87189c4f05ac03c8533052612e43874de59bca0c4a712c5330971388e67d8c43115e36f2710c8390ed5387e3878df89c3b0aa45164e1b8e9e1e5a70cc4790b8936566bd828114fa179c6ca80dc9b27364c4de4e179a3624726e8cc3b0c96374270ac3d505d9384e17c815700ca18a2708c15700ca263a707ca3314e138365578e0b85c638260be8dd59baa30ec1514e078c3e04bc25c8e058e1e1f0a701c47107220be46f5cdeb0c5138063628dff8e1e10546fec61f097137ee458856b12161b143d4841514e2187c4c38863097205ac465870f006e0a4c20480789bf30a4c03c4df787d630e405a4df5936221526f9c5630de537c65258c450da537be3f2886c9bdb287c2ac84c3131e37ae03288e702ae37a64018573091d379e247815700c93796613846518b7249c61b8c5b0b89365e6cb82809bc72ed45fd8c0103a1378608189b69bbf324411c4ddd937a376e3d680dd0bce29f26ecc56b1465375e40b856a9bab04fc4934dd38cb637144734dbd80fa29ac6de877e9ba317144934dcf9aba12b26e6c0810786372e32f8dc9947e08ec37f84511af5371e53b894e9b8b359c26187ad14fa179c06e89bd01e61e0410685b90bfa128440183af0ae61f94247886d02ae107c03281910c5227fc17c802d0e3211c450f81390b8631044b88c4d1472296412e8d8f0599370e0b58079130e11a46e0c90b116136fe2b181ca9b7b20e419a4dbb876624e26dcc4e7027936de13d8db591ce075c40188d29b5736ac560894f095231a426187ad14fa179c06e89bd01e6239a6d9cb79084536c647d8b2705bd31be62f8c6f0e3228e45df865a9b5f2b84697837d1b5b063c58d82789b5730d447b80fb18d2130c3d68a7d0bce03744de80f311cd36a66328a389b4f33d40f44da5943e15642618da38f5a239c53e8da181e6179c4de80dc9b3f2b0c56088e701e626f406e85e714fa1eb42618c69191612a4303894f1b3b19ec6cdcb8f09f936662e187c90569365e53e85e701ba36564de8d9381e6239a630cd4d0596250c6798166989b2b2c6268c609b23337416e8821083531061c886dd07fe170c50f87c90e3231026c7cb95173631226c6c8391441362e0f488fd145236263b585369b0f0f542294d85866a360e41c820498e72e7c5cd8a3915962bfc63084fd18e610e462089710e3235fc36e4d8194b228e263ccaf715f2196c51c871918f135fe50f85c29afb044c1c88c5f0f92156438c85c30986196c0de8aff172628e46248c6594b209726bdc5a71af624440d48c649af7322c0de825d1af32e4c5cc8c489aef0fc41048977020535d62328313186e35ce18183ea9ae335a43df4d6f850e0c0c1f584790b8a249a6b6c4c90c5e11926b5c20d017222c448587a914e228cc2b5861118fe12c41d18489082a187c25c870f0f8604bc1664d6995121c1a61bcc37033530e661c80a89acf22e46324c5f8186317a631c93518c5359637d898c9ac7028c4fc4d618d2a0bda6afc82b09793576087890c9ab716940ff4d5987ce00a26abca990e2535561c688b49aa715540d34d51934e190a6a7c2970f8d353623680c09a9728643574d49863a21326a3c4db026535161fc803e9a87295436c4d4186aa220269fc51d02e134f64b686009a7709643c34d398866021269bc0f711dd34d62c381e09a672a9438e4d31873622fa697c9ad0c9d34b615287d89887156c6214d2b835a310a694c9ab1885349e3248c429a4b0a846214d238fa6310a690c6fb0499347e37d87789a3b1bec2134d1b9886112c3324d199886027c3324bf397e6310a68bc5a1188534560fd8c429a270f8c6214d11804a310a687ca95188534361c58c429a1722cc6214d098aa2310a683c1a51885341616a8c42988b310c4028c449a07310c0ef8c449a03310c1e28c4499ff310c38d8c4499fb310c1cb8c4499f7310c3da866499f3310c22c866499ef1bec03f4cf593a6310a679c66f188533c61688c4299df1bec4994ced8df613bc1db4ceb8e8e3112674c4011889339e0218c4499cb29746224ce38dbe3112670c35b1889337e622802b05812d365a68c4499bb311438a82c099b7286c6224cd98d62311266bc31f188933564278c4499a713746224cd1826a3112667c92f188933362df8c449997084c6224cc987f63112663cc430e3e3112662cc43073a3112661c8c1188933066228561188532fe62289af188532f66228651188532ee62282a7188532e662287db188532de621847d188932d662280cb188532ce6228a27188532c6622832d188532be6228a65188532b6622829d058132ae62287cb05812c865908c44995331141588c42994f122c6224ca581aa3112651ca35188932863638c44993f0cec6224c9d90ca311264dc6fb03d93266356854f0b3e1ea413b890b02d622c44a1846900f1325e62a8138992b211c1664c9388461192648c3b30a61)) (q (ReplayFast.packedGroup 6 0x2e64624825d173a28e452c85c3148e057c4738f2b100615cc247815700ca29fc1d58d95131e25a408987fd18ae018458e8f209e6320440ce828b1e563cbc1d58f311b293cd64228dd111ce3cac4018573091e055c0328f3517420b343d6898f14fa0eac2f38b2101ba29fc4de831101e635dc3c089b70b72218c78c4f3582263cd279bc0b51e6e29c43d4890b116202e42dc87811e713c6e5d082cd1e363ce279ecba1059a3bfc0978b730f86316c3878c831e113ce65c98b99189209745ce8ba1059a368451c8a590b8630a44738f3917420b345c98f349e7731f44738f399bba044a79bcc2910c628cc4db834f190e31ec51183130d3a2a8279acc7d069e28cc53887a9121622c405c85b91df61e043fe8d951e4a0eaa799c7a912153cc64b487fd19ba315a797cb2104793ca6523815f1e5608f41d58f2918ad3cb64928c589e57336466a83ab0ffa3ca64b48d94987330e41f583129e4f2c8453f84d318b13c9666e8cd100c23c8e2558f2188763baa6fbcdf706253c7e37d82169e3b34646788baf101207a278dc781146616e478cca711b8302e43d48dc09b4330a457c8aff160a3134473834f12e228cc36e8a710b861ea4775890b022622c43d680b91b41321e643874f124d3c5e63e88e705f218a40328157091e15cc40185fd025e0b32778c6c5082a187c25c870f0f8630a456682cd025e06f42fe8dab0f0216e405c88b112161ea45388a33069e31f477888e69e2b351c5fb8bf905f53c4e5b98b7518793c462688cb70d493c3e57d8b011dd6044c3d68a7d0bce03744de80f311cd3c36020852302ee31341ff8a389e17184425883a301a608bc0c682f3004618f449588470f860b343878c7f1e1312e42b5861f0d8a1052783ca331ad615ac4b48c831b5606f2782c0fb095223dc4a78ac118693c0e05a84ed0b523b5a6b7cd6f1e03316c6b84eff9742303474282cd074604bc3e1870f0972187c20a86c5091215ac1a78de519013bf63c884169df708344b48dab037a2e8476e82cd1df316e412a4ef796b234dc6558a7f02b2282c480872d1deb326c66088ce9de713245a78b5316e62dd463d8c3d0d3a0afc05a8ce503993bc640182f91ddf15cc6f3cde70c513bb66a18a6b174a174a775c391143e1f2438c8c669b4316e453e87811b413ba62ac8d6718be319a725c3131c9631fa773cb6707ae03fa6b9cc7b1ae60c4a772cb951b5606f2771cba1190e0b344db83f706721ab437a854f013a167a770c3ab16721db41d54c77978e2f145e18bbd0722310463c8971056a31343e48c77147130fe6148c27186f0a1c61b8d69187d3b7e6978131101e225a6eec0f31bb93b766e588e69db7139c1e04ed995c619f444b4c47969a34f459d8cd5096e311a76bc4931a0626fa769cd3d19ba3b4a76ac83f0cd60492769c8f919a6178a768cd3302493b3e6a68bfb17ea37c453d8e219c420812766cd2f167a16ec0c74ecb92d21ff2764cd6313ce36cc5b388449d8f0a1c34e4ec5834222844e04ec397ea2fdc1144ec185262684387812f09720b3430f8c8d08293afe5f98441113206e275ec19113fd37fe1d988d6992b0d3c706822f031a0bcc011863d125632543e18c8d1bfd316e612846518b60c4a75dcac31c5d3ae620b8eb78f220cfa6ddcdbb11ad3ad670e88949d67130c6b3865a9bcb249c2e28de508f138462478e1107553a2e69c8e8a9d63200c38785fd1d5f1f0c0974ead930a3aae1ea80bc9bcb30a46f24ea999e6250c3474de59bca2dc43df83131ad23a9e1f58287060539164318e45136d390647f8797124e0c4c720874e9d4b33a455d4c85990a07aa74ec5411d393a865c78b9b1d413a8e5c88b9f1d4339646d54e9f8992116c74ec62f114630fa74cc92718163a640f54e9b90ba27c274cc313154208245118e978e9e099274ac7a902193a4e106896904aa36ac2dc8b9505993a46629856a9d1f0c140048b769d1b23fc2b54e8b90fe212a737c65506f239ba744ce6708f217144934e438d8a12242b5834f11fe390c3cb4dbd8cda36f2743c98f02253a1660684b11baa0822741cd4d157538fe47f8e3f0f2d3a0655080c69cff2d5c5bb86c90bd6074a73ec5190ff939be5fa8bf717f2398c73784c49cf731fc2b54e079c0e0b3273ccd5f0f6539de30f8829049d386670c89269ceb239c40185729ce702d42328c370d3936f6692870d1b7939c63c28d049cdf361c35a4dd98b660ecc0624e45990e249c7228b711cce390c23c834f0b8a3762736cc830ad5391643189b7190e15047228d6f069e37666418dd89c8730a43df8313124e228c3a7845b1c8539ae26487bf1cd3228c22d4e678a820a1c18183eb062539362588e4d0c2139966b7861109620e8c36284890ad60d3c47f8e450f2d398e2728bdd0275372e2c28dca9b9307046e44e0b9c16006261dcc3b0c9535ee1408d7a9c1b38341574e099c121a026eacdd50a513986189884507d61f5272fc6c1076608e26bbcc09181a35da61ec541187938e671c89189cbb288c55083129cb708342fe84a1075e1f94436841f0a72365c6f682f90f02170c2dc82cd1b1e31946394e59859a395e2dc87809cab346c6118d2b123a31841848e53876616ca728c4e7000537e638784ed1bf1393e22983d50839393618989271c970fac70c4e49881e03fa723c3a30f5229c45fe834f1466) (q (ReplayFast.packedGroup 6 0x33447338f13187a0d3c4938ea3172a29dc16685b90f02367c07986cb137a2b8406e85e714fa1eb42618f1b1b2a3ba45858ca318aa178c0308c8717020d0c113899510bd3a8e7518ea1041a17f47018139188225c46268a391cb60eac6688b2119ba36ac624878104ba3c3401c85b914b21b2c35682cd0b863c8c2a78c0b0b3e027437a8339136e32143a787d5108a07cc030815310d20c1422e88670a062d5c2698a7e9e4f239c10685fd100615cc247815700ca18a461482f91e4e2f844738dcb1d261ff45ef8e5b0756334466e8be3166a2e5453b82cd0b721e046cf80f30d9626f457080dd0bce29f43d684c31e3631542f18c870a06117402d8999112d3c9e6d58c7d0f020d3c01c85b90d5a0b342a7859f013a1bd419c8e99136d3746356854f0b3e027437a8339136e249c5908bdf17ca2cd453f85e91ab2134c35383111a6a211405a87d505d238fc3a7856b190a28cc0d985a914e21ea448588b108d201e477dcf03061e315e39d812b05521aaa643cb2117be2cd405685e898ab2b845908bdf17c62cd4434833f08ba0a2428184170bd21ee444b4d9594ee2b846688b2119ba2f845ef8be3166a243c2f18869067e11741448503082e17a43dc88969e7b34e43014f1b895610ec7744c5997c22f7c5f28be3166a30a45bd892718b22e645ef8f1b1e7a239c07989bd01ba179c53e87ad1b2a044c1d58c4118aa25c46264c5597262e64624825d173a28e452c85c3143e3cf462a84e117c21dc40af8a471e36321c3fe8e85074630a479d834f0912105430f84b917c63c343658c57124e2f5c5ea8bdf17ca2cd44738efb01e602e44de8dc911622a4c06e890b0bce1ea453e8a710f5a28cc78381130ad637442e28719108a11e47938c39198a33646658cd7016a075c3f186f902320cbc26c80bd08d60cc451489850b22071415682bd188a35dc63c865b17923c743bd8ae5032a36b262ccc591e520c4c733834f1c8a29c43d4890b116202e45c98edd1df610ac3fe8ee30e9e288c3ea8aa1108a13240f98c3c9aef21fc2244c8797c62e745cc8b9318923c34365825d17c22f7c59a8cdd11ce365407983ab137a2c8466880dd0bce29f43d68113188225c46268a3914b2170c79185e3015a17a279ecb9302be3cf42fe8ba1059a2f845ef8be5166a30a43c089690b721ff405c88b112161ea45388863136e239c64388030ae6123c0ab80651aee2e8416687810b7202e4458890b0f5229c45f08f3d12d21ff45f28a330ad6320c6e888451e5a07cc5f28ba1059a1e042dc80b91162242c3d48a71146615ac6418dd1108a3cb45b38e850746122420a861f10522cd45ef8be1148e2f8c5ce8b99172631246ab8f1b1e1a1b2c79b8f3d0bfa2e8416687810b7202e4458890b0f5229c447388030ae6123c0ab80650c5220bc54e89690ffa3374614847118e219141c8802d069e044c764898f0756334403084ab0876319a79bcf3d0bfa239c4018573091e055c03289690ffa337439f88d902be315c12e8bd717aa3cdc6b08f35190637444228cd11e4d3cd61d58d7b131e29f408985e7188203744b888d3189a28e452c85c309c23c8c20d80611a7632e46628cd3199236cc3f181d71aa60cbc08c84d9017a0cc420e81c51dae35642c78d49014a018c498824e9aef0d3c5b98c7b18fa0c4c62d830302260fac4c787d5075621145908cd114fe134c6bb4f2d99062dec6b74f1b9e7a17f4614813911ce200c2b9848f02ae0194314882f18e20d3c09c84710722044c79e85fd17420b345f08bdf11ce3154401878112d215cc2dc87fd091e02e40ab88b100ca242c4c783ab19a22cd45ef815f0f5229c4519856b17ca320c6e88f2710893b2679e8b7b146631542b5896919061ff46e8884503e635ba62bc9271e7a17f45d082cd17262e646248b9d17c22f7c5f28be3166a30a46b182e91e52291c39f8f370d96239c7868803027215cc2388c55091e0e443c0896902ae044c2dc87fd00ca02e466e8629131e22c441783ab12162a74638802d19a21ea4322834f00c2315c5388b1d1466196c2b58bb719060ad46e885c5162a11e461c80b518b633847644f2997420b345c98b9918922e7462c8e451e52249c7338c291e363a246414f1b8ad60d3c7228f1b14e2054c43487a9060a117448588670a0622c405c8ba1059a16e43c08b9311ce3bec6ca8dcb0ffa0eac2158cd116423b8c53f874f1e5a2d5a794ca710d961ea4786890b027222c405c85b90f02315262cc31317420b345c98f3b1e261e0426485b9154202e451188b1190e242c4db87a91b43218c5384f2d8faa134c4224f37948e2e841668be117be2cd479b88d917ca2cd45bd8c831ba2249c42285c508f230e405a8f2d1b422f946418dd1108a3cb45f08bdf166a06741458c59195a35bc66f8f291dfe320c5b98b751add36864088b6518b13cde2b58f3717420b3436284150c3e12e438787c3025e17f46148b99173a368451c8b931892097452c85c3148e057c5f08bdf17ca2cd479a8ba1059a1b1420a861f09721c3c3e1812f0bfa2e4c5cc8c4904ba2e746d08a3914b2170c5238be117be2cd479880b30756239c7958d95100625a42b987fd091e33740308157095610ec0328e871dd53cc65d082cd0d8a105430f84b90e1e1f0c0978b991b422364523815f17c22f7c5f28b351e622cbc59585fd1726) (ReplayFast.packedGroup 6 0x3cc2fe896910061ff42b98e8999a23842781c16d0ce20ebc3f2886d083e18a429c80650756055c668848f0ffa15cc28c88029d631b14032841502ae187c24784b91d6215ca793cb9514ee0b344738afd160631640de8b7318b62c1c5c784fd0cf62c145c88a3918f60c0c18983eb124e3a4c7818f269df72d545a78b690ade149a77aca590c0d32060ca8b6904c53c9e77484c30f5a29f42f380dd137a03cc3c085b9017222c448587a914e2218c4db8cab148e057c3b88be117be2f945f18b351896314c3a7856b0faa1b1442284150c3e12e438787c3025e17f44b488030ffa15cc66e848f02ae0194314898f05f20eac77585c314b2181c3658ae114fe17a405687b9046e0f2c0c74f03924e2e5453b82cd11ce2bf45818ee918b206f426187ad14fa179c06e89bd01e61e042dc80b91162242c3d48a7110c626dc0f58091008e32ac63d830306260fac749815f17be2f9459a8f03172a29dc16688e715fa2c0c7748c59037a130c3d68a7d0bce03744de80f30f0216e45b98c5b1e1605b433883af0fca21b420f8b07171e13f433d8b05172228e430884b10746034c117818d05e6008c63d8e9302be2f845ef8be3166a30a4793806502ae123c2b988030bfa14640978ec10ffa1f0c38784b90c3e1054362856b1c82320434e81b3150e3bd453b8cab02be134c53f4ef5875614e417c8eeb0b86296430386cb1dea24940948efa9deb337453b8cab166a3a4c2838b6515c22ccc54381b316b2071c0368ef519ba291c5f08b350212047c11b4ef598ae01e43978ef49e4f2bf45818ee9098632ac4c783ab09a629fa781c845018e1f545508e3f0e9e1a742b58c850d8a06cc54384150c3e12e438787c3052604bc2fe88030ae6123c0ab8065131e0eac53f86a706223bea62bc30f016a0ba42d4863918ae3c0a77dc0b500f20ba42d486391df53a4e62c8d5717c22f7c5f28be317b62f6459a88e71d2602e4458890b0f5229c443189b703d6024418989271e4e3a240238cad1e1606f40b68671075e1f94436841f032227fc6358afd16062c145838f1318e23ba4264813909863a647208aa10f5a0b342b580c714fa1b1477888450bce105463a8b6501ba187c4c389bd097203cc3878a930f860a4c0978f170bfa25a45c78b9110061ff427e8a390ae6337433d848f02ae0194314898f05f20eac77584d319a2170c52c86070d962b8477b8a7f1a7e0efc39781d902b2140c3bd80791bf605ac505845d12aa16243b988690e8a2ccc08f8a21046e28a46b18d8898d7150414383031d2602e4458890b0f5229c44938f2718d612c41d18c59037a32b45ac8b7b1d12399c4738be117be2f945f18b3518520d3c7218a331ad610542b585fd0c3e38fc7208c81100612e43ea84c90d3a06cc2b9870f1526211461e848f05262d94673815700ca3c1c53b8a8718de1c240f980b50ffa16a44b48d971b3e0eac36584d315c2367453b8d5717b62f6469f83bf0e5e07643bd80791c8e25543a2830f0c721f3409589b1142936767918ef698df3a4c05c88b112161ea45388b7b1d123c9c614834f146615ac6408c5917ca399c71f87d5108a39042648c3d11ce35ac2fe88030ae6123c0ab80651e0e29dc0de862905f231bc66f8b650a820a1c34e8cad17c22f7c5f18b351b3a3a4c05c88b112161ea45388b7b1d123c9c614834f146615ac6408c5917ca399c71f87d5108a39042648c3d11ce35ac2fe88030ae6123c0ab80651e0e2a1c2a082870d3a06f45f08c410ffa25a46d280f318c6372463f8cc519b2332c66b8d8098ff316474980b91162242c3d48a711e4e2dec7448c29069e2f947338a330ad638fc3ea88451c82132461e88e71ad617f44018573091e055c0328f0714ee2f8c0de8be118821ff44b48d9f0d962b842698cdf16ca372c2158c7f059a0fdc2a082870d3a32b459a8dd102b2140c505845d0ee6023c599830b102136761d58d7b131e37b46cb8a7d0986318c4b485e71b3a1ff406e86cb1e36234c5708ea100c213fc19f8a0b05121dcc20b8b331076225a791c8cf196e075464d854305c93a865438cc519a633546648d81816a075c3f182e90b521be436b832f0b7a02f41988985038a0af4622844898832f9474980b91162242c3d48a711cce2dec7448c29069e28cc2b58e3f0faa21147938c59037a35ac2fe8e030272239c4018573091e055c032862905f231044b88e41099230f47838b8f189a31bc66f8b651b9610ac63f82cd07ee1504143869d195a33446c08dd09e0f06f431482f918de35ac2fe8e03027231044b88cdf16ca32b45f08bdf166a3c147838c690ffa130c0f9898f075633442698ea1158a360453f4ea19d422b2402f8c4c9d4333445ef8b3514fe36065f08b3502b2140c62a8a0b08ba1dcc4348b33023e08da793ce93017222c448587a914e230a47448f27069e28cc629856a98df2b0c5658acf15f62c0453b8eeb189231bc2e1825d17723602637cafb160231bc15a4c8794161dcc5994d9d98d2322c78286071b3931564a98503060a11741378869046e018458e8b13161136562f585029d47140c2f588689e4f3a4c05c88b112161ea45388863136e249c1898f1309922a84511874f18953a4e473820d0bfa200c2b9848f02ae01943148c59037a0be46e58be117be2f945f18b3518522dec7498e5b1e4e1ff41d584c919ba)))) (q (q (ReplayFast.packedGroup 6 0x87459b8f1298e335a46f6862f08ca2d9c7304c5797423b943c080390d5a153c2cf809d0dea2ef4625834f0672249c61b83031c96232c01b856b146629c43d4890b071209dc4db8e990992302c642874f185617cc198814507da1ad45fc8bf51ac62f9449f8c571aa637a43bd8e63175e352410e8b371926216c2328f130c5d315e5f28d6317423b943c080390d5a153c2cf809d0dea2ef4625834f0672249c61b8303136e3a64264845b1816301c642874f18ae31c45e58bcd177a30ac2f98331028a358c5f28753127e34445d08ee50f0200e4356854f0b3e027437a8c4b069e0ce44938c370606392c46580370ad628cc53887a9121622c405c820d0bfa11a41c48277136e3a642648c0b180e32143a783ed0d6a26145db8d8f04ba2e7c5cd8b7108ca0c4c473862f07d6200c2a084790faa15cc4e188d90b8a21142478157037a01947018dc50c5204e432d82f91e1a19d46398a5909c239243168e410b46009c3658d51015e1f8c71f868f02d60d5c7704e49841225dc08183f116ca2f6c5fc8bf50ef624dc6a48e4898af1efc6b488a30c5e1cfc2328cdf06260fac23c87d50b8a21145b38db319ce0fc4081897704113c4e2a08d6911b21efc18983eb0faa3c4a649cbfb17ea05ac67a8d270a1931c65f28d6317423b943c080390d5a2ef4625834f124e30dc1818e4b0ad628cc53887a912160e242a7859f04ee027437a8339136e3a642648c0b190a1d3c61585f306620fb435a8bf917ea31c45f28d6317423b943c080390d5a153c2cf809d0dea2ef4625834f0672249c61b83031c96232c01b856b146629c43d4890b116202e413b89b71d32132422d8c2b0be60cc41f6859117f62fd46b587bf1ad2228c317873f08ca337c5b78c57192531c63bd8e63175e352410e8b371bda1efc5b88465062618bc1f585410faa2364789c8451c932cfc7244ded88b62fec5fa8d69114618bc39f846519be36cc62bccc719d205ac67a850c9ad708342fe8e990992249c6058c850e9e34645db8b0b1b1e09745d08b9f17362dc4232831311ce18bc1f588030a821f542b989c3108a123c3168157037a01947018dc50c5204e432d82f91e1a19d46398e410b46009c52c86cb015e13845d581e919e21f8a720c80f1322009a6f4cba11dca1e0401c86ad0a9e167c04e86f5177a312c1a78339124e30dc1818e4b119600dc2b58a3314e21ea448588b1017208342fe8277136e3a642648c2b0be60cc41f685911a322edc5858d8f17f62fd45cf8b9b0d6e221c275846502d618bc6f88cf50a8235a46a889c30f7e239c0de8e031b8a04e432d8f0d0cea2a5c40781e917561b2a758cbf917ea1dec5d78c1d04393b862ca807898972edc5d08b7308ca3b943c080390d5a153c2cf809d0dea2dd447387bf189635a44db862f09923a62625cbbd17762ee4431833914e20d3c3d48b03037a242c32d88b10172371271fcd4d17f62fd40a38d2710f13b0633883ae9e072dd45b98d6e9acf358c3cf4c5f98be0ad2627cd3304e93c8e5ac8cab19723c8a6beccdd02222cec11b4c6d82260e442388139178e31b45c981bd178e2f145e18bbd098635f46b38c4e98db31dc6364e01881e12b2784cb3b19ba229c2078811046e3ade75b843c9dff2e841668eff025e2dcc5ba87c31e1235bc6414f099e121c3a6e4c0f31b913c5e585822698a7337c5bc870919c2324a793c7a71a0227c263dcb670e1224942c74ee998b22dcc62d8ee9037a31ec7938c0b18a63c5c2b58e010f853c9e63d88e716e6316c62c81bd1dd231f4793862900ca055c2478573100617f410680b91162242c3d48a7110c626dc62982090ad625dc3628103082a0fc430f8c070972381478b4c7b91ce2dcc62d8f0b02da19c41d787e510da107c62c8b3517ca2f7c749815f18f60c0c18983eb17c23ba463e8f271e0614e41d5862900ca055c2478573100617f410680b91162242c3d48a7110c626dc59089271d82239c62c8ee918fa3c9c5b98c5b1e1605b433883af0fca21b420f81bd166a2f945ef8e9302be31ec181831307d62f84781853907562c846058f170f861c3c25c861f082a1b142b58e3f0faa21142698a7e9d8332143a787d5108a134c53f4f2785f206f2774cb7318b6184425883a301a608bc0c682f3004631ec181831307d6249c4738afd16063ba45838b051d2631645f08bdf18522e3c5c88b9514ee13f451c867b037a0b3426187ad14fa179c06e89bd01e61e042dc8f271d822f8c57e8b0317be2f847858f0305f23bac2e18a590c0e1b2c5708cb71dd2130c3d68a7d0bce03744de80f30f0216e405c88b112161ea45388863136e32ac0368be5189632dc7858cab0ee201b45f08bdf17ca2f8c59a8ae106fa063c13c8c9b0e5e1ee42a38ee108c6314c1d5856b1d62263a770c8d902be3b846d8898f14f201943fe81570a3237a2625cc9b108a1cbc3ea874f18953b06635812f1d821f0c03c870f0972187c20a86c50ad6390434e8b95059a04bc3e1870f0972187c20a86c50ad623fc4bb8d6b18b206f430884b10746034c117818d05e6008c31e8be117be30a410481b3150e315c66c8cd507561ff41a78afd16062c1477484c3131e01940ab848f0ae637b464682cd108e146440188e69bdb105430f84b90e1e1f0c495812f0a320b346f68b9f1b1e170c6d44c6b8f5a29f42f380dd137a) (ReplayFast.packedGroup 6 0x322c7858f03192931f6781834e991737947854e5787a2195c72b814f0dea02742cf854f0d5a322c5c98c69085607744de80dd0bce29f43d6811318f9395e0a786f5013a167c2a786ad18d210ac0ee89bd01ba179c53e87ad18da0d3c0a786f5013a167c2a786ad00721e0472b8dcd0632068c0fc89f309f20dc26e6ca511b99322e0de8c69085607744de80dd0bce29f43d684c31916097463288e71b960fdc2154c6980721e041fb8e569b5736ac3c085b9173e0b32567cacf172231a26d5cacf172236aa567cb9d0379395e77282cc98cb363c1664b9b9736395c6324b9b97360b3262ecc5d171e31a678284c318d1319662e8b8f1b5531765cc81bc986b317461a4f0f9c063c3c2e14e039c0631945678ac31909380e5658c371471321653b8c489c972e841664ee597423b9261bcc371c9603944c183b69c97392c46d88ad01c9392e000899d076d30de61b8e4b000218dc1db4e4b91b60e1c0724c3781ca06241db4e9d967234dc59089a9199617a274ccd59065e21744134c4b9ac20af2626cd8f04ba2e7c5cd86dd14b225c46268a389ad72f846b58ba11dca1e0401c86ad0a9e167c04e86f5177a312c1a78339136e3a642648e9d0e7e0ed446c8a47124e30dc1818e4b0ad628cc53887a9121622c405c820d12d217f42348389021a09dc34e8c0b190a1d3c61585f306620fb435a8985176e2e547828c691b1e09745cf8b9b0ffa33747018ba11dca08344b487fd1d3213244938c0b190a1d3c5f28d690c5e119418983eb0faa33745fd8bf5108a07cc5b38b491d6231c45c18e2b08f605ac6498df1016a35442048cd50a7a284c03c4e2b908a2fe45fa877b1cc6352444e8e2b0ebe093a701c7bf0626239c1f588030faa15cc2478157037a01942618e031b8a18a409c865b05f23c3425f8c7314b213846358ba11dca25a43fe88a717ca2112635cd7d198a31ac6698cd50fc602d46f48cf1065e21143478b491106106c25586ca98af2e547828c691742130c0de4e5b99ca0b9c29e4de997d631aa758cd5301f236cc674816a9ad72e84772878100721ab42a7859f013a1bd45de8c4b069e0ce44db8e9909923a7439f8a47124e30dc1818e4b0ad628cc53887a9121622c405c820d12d2232c6058c850e9e2edc5cf8b9b006e35ac6a98eb11bd2396c5de892717423b943c080390d5a153c2cf809d0dea312c1a78339136e3a642648c370606392c2b58a3314e21ea448588b10172083474e85fd1b1e2e7c5cd8c571e1a04e470181bc98af37a45de8c2b0be60cc41d3892718162e84772878100721ab42a7859f013a1bd4625834f067226dc642874f1d32132461b869d0606392c2b58a3314e21ea448588b1017208344b488cb006e315c6b58eb1179a0e2435a8bb7173e2e6c4e1873f18a611943178d690f7e0c4c1f587d5108a06f46e986751e4a203c5f686ca9e4b354c5fc8bf5004e3524316877b17b624da72dc7fd19ba396c5d08ee5041a25a43fe8927181632143a78b9f17360c4c47383eb0faa21145a481bd1b8a196c25f8d909cb71efc6b4862f08ca0c4c47383eb0faa21145b38b49037a36cc6e28cb90cb60b740304e9d9d3a116a629cd3d1aa634645b887bf062635a41f5862f0faa21145b38c53016a34444bc81b89bd32ef44938c0b17423b943c080390d5a153c2cf809d0dea312c1a78339136e32143a78e99099230dc1818e4b0ad628cc53887a9121622c405c820d12d2232c01b8eb10bfa116c6c7825d173e2e6c6f48ba11dca02e410689690bfa363c12e8b9f1736150452388e7100615cc2478157037a01947018e5b0c5204e417c8f0d18e6296479285c29bd318bc2328b710f7e239c4518803148e15cc2478157037a01947018e5b0c5204e417c8f0d18e629642e18f25966a2fac5f88bef07561b2c79287fc9d633ac46f485991cc137a6232862f1ad21efc1c18e609d6330dc1818eb09cc32fbc3fe4d6b97423b943c080390d5a153c2cf809d0dea2ef4625834f0672249c61b83031c96232c01b89b71d3213246058c850e9e35ac7588d6b17423b943c080390d5a153c2cf809d0dea2ef4625834f0672249c61b83031c96232c01b856b146629c43d4890b116202e41068969136e39845d08ee5041a25a474c84c91ad218bc232859917de1ff2730c7bf07062fbc3fe4eb19d6215247304eb18f7e35a4317846507ae39826b5cba11dca1e0401c86ad0a9e167c04e86f5177a312c1a78339124e30dc1818e4b119600dc2b58a3314e21ea448588b101720e2413b89b71d3213246158877136206d42f9833107da1ad42c88d6b1d6237a46f68ba1041a17f474c84c91a322ef45db8b0b1b1e09745cf8b9b16e21194473862f100615042b989c3091e055c0de80651c06371431481390cb60be4786867518e6390452c86cb09c22eac0f48f1318f2369c5e44f1399e205ac3f180fd020e0f926f6c7bf1ad237b43178b6f08c935ae5d08ee50f0200e4356854f0b3e027437a8bbd18960d3c19c8927186e0c0c72588cb006e15ac5198a710f52242c45880b9071209dc4db8e990992302c642874f185617cc19883ed0d6a16445fc8bf51ad62e84772878100721ab45de8c4b069e249c61b83031c9615ac5198a710f52242c1c48c2b0be60cc435a8bf917ea37a43bd8baf17b608726b5cc710f7e2dc46b584650ef6398c3178baf1a92)) (q (ReplayFast.packedGroup 6 0x3a5c1044c3b924e211461d85c49c37386c493506d924e011c048506b92ee08226eacdd5041141a601b84b10e4d39f601b88ff1195322e6458e7c96af1e4451b8b5696671e442fa8b3299371e442598c9aa0cf1e4421450658f2210f2831c79110dd41862f586c916ad417e2f58105193541762f58240a0b717ac53150598bd61bc282bc5eb00f541562f5828ea0a717ac1254c2b82aa21dc6154c0f82aa160c6074e7182aa39c2828c1550d71413e0aa8abca09b0554542504b82aa18fa824c4e70d5604aa823c4e703b6303a566c4e713ba2b32676c4e70fba33b2822c4e70c39410e27388c2a083139c1ed503f89ce00d281ec4e708dd40ee2738474a0730ecc18a812a9a0b0ecc0418d04a06f0ecc0668ceca06b0ecc3fa4cc381b223c4661503381b205945994b0981b2224c5844f1781b20ccc78b503181b20b9464d502f81b228ea816c0d90d9d40ae06c823096ef27dc4708b76a05327dc06b8b56a04f27dc4af8b329b6727dc2878db2a04b27dc130502393ee1b32810c9f70685407e2c0874d1ea92f262c08569179140762c084371599406e2c081af19d940662c08298a02f16044d24c5387aa0074629501587aa17cc615501387aa1354095501187aa0d7c7aa500f87aa202c566500d87aa03a2805c6a310ce2d5a804c6a304de2c226d3c6a306c2369a803c6a3072540163518948a0071a8c35450018d4610927ffc6a30fd13ff6351851e9ff71a8c2cb4ff98bee0eec5bb4ff78bee0cf45ab4ff58bee004c6614ff38bee186c5844ff18bee09246d94fef8bee251c78b4fed8bee240464d4feb8bee2a8a7f4c5f70fe13f9e2fb82ba9fcb17dc3704fe38bee05327f0c5f713a13f7e3f1829b06453f763f1847109c13f6e3f18a1f18c5366e51c86cb07fe05da77aca390d963bd46cd4fd9907225746154fd79072275c6824fd590721af46764fd39072126a7e8c839036137b61468dec9f9f11846f64fcd957e37b27e5c87b1b653f264b08db29f8f05a46d94fc58eea36ca7e1c73f1b653f060758b769f7f074c5bb4fbd8afe2dda7ddc48d16ad3ee60f18cc29f6f0d1c6614fb5848e2cca7d9c50716653ec60a58f169f5f13c478b4fad90be3c5a7d5c5d11e2d3ea62f68f169f4f25fc5844fa5830a2c227d1c52f16113e8640c8c9a9f3f164c64d4f9d80da326a7cdc1ef18a53e660b18c2a9f2f0d246154f958a1630aa7c9c0b702553e462178d049f1f29847aa4f8d808a3d527c5c1b517913e264da8bc89f0f02245664f858ca633b27c1c1eb136d3e0645880b89eff23b42b94f7d82260e427bdc471027135ee53e8d7a986b148c61a4f7992e230d621c8c349e4734bc360847f002215c277bcf231ded37a669b8de89d9f355c7674e9b9a663a6a6decd4316b230846de4ed59a663b5272dcd611cb53b666978ed89b5b34bc6d64ee79aba3b9a63dcd5d18f5351e6ab8a7a9d5334cc7544e6f9a8e39ba752cd4d1d493dde6a785ae9eeb35340024f739aba1d2a7b8cd5700c53dbe6ab83769edb351c17d4f6b9a8e13127b4cd4710613d9e6a389129ecb34cc5084f639a5e15c27b0cd590d193d7e576851a9ebb35240344f5b9aa218527accd5104d13d5e6a8817e9eab2c344444f539a5e225a7a8cd3912593d3e69c85bc9e9b34cc41f4f4b9ac214f27a4cd1903d13d1e6b087ea9e8b353443c4f439a9a059a7a0cd4d06953cfe6ab86fc9e73355c44d4f199a661122790cd3301352cbe6ab85369d0f355c53d4f319a9e241279acd430819319e6a18a6a9d93350c1144f379a86013a796cd330d1d3b8e6a185d2959b2b342534e459ac22a0a794cd3902e53c766ac88aa987335843304ea19ac2038278dcd3302493746699830c9b03355c0fe4c7f9aae168a6d2cd4d039931066b0837a9c8f350c2234d9d9a8627ba6cfcd4304e5365e6a3847698df357407f4f079aba163a61ecd63080d390e6ab87109b13355c0134dfb9a5e09e263acd430f493b866ae88109c932d644674bcb9a5e26226d3cacd111531e669785349e2734bc3104e419a5e063a6f6cb7b107939866a386469e4b351c3e84cfb99f601f26e9cd430eb9314e5bd8a8c98ef337463b4d7d9a7a35f2795ceff1e553c5e5a68f169de735347794f2f9a6e3cba761cd431d85323e69e8c8e9be335346f84ed79ac23b5a67bcd331e4d2ec65d88cf6993732ac64d4db399be36ca788cd331e2136c66ae8db09b5f2d2c6d74c37986e10625e6cd4d169e2d4c1d68ca70af137a65908cd714fd320e0b589871215384e273862a98ef34f4030827d0bc538fe6798e3e9dd731342e18ba11dd60be40de4c51981639e2632cd391095392e69c84d89bbb37743c088e7041a16e42fe8e4b18ca3144401825d027215cc63b848f1c2606f2777cc1d126d31464738c5110063bbc4174e859d0a0e8c36284890ad60d3c6f28c8298d70ecc3e24c7387c20a4a786c90f16763b4a6e2c8091cc5324e13582e91ad53c16289890b0eca1ea26e3c0fd020e0492563cd470229366e33d82db0952366c5638ac31b8d366e6cd8f049d7b1f94436841f1d7938ae0118c7d85e630fe0c68e4d845e383670680d3074639341818c3f096231f43084dcb9b96239a638c3a3091137764738ddd18d9395e72b86e5124d395e4f28e569d631bd46b4c09d1b9b167c64ac54f1dbb1ab4634cc6908563b72785c16d1917) (q (ReplayFast.packedGroup 6 0x45228b8cfd70aea312a738cd191d8e35b416c826b1a4639c468290c317ba42f287bcf7d1afe12ac21d90f6a2df3d4c4cc909ca2db12ac21d9164a2d737f47c0906f22ce45346415169948e057c6689097015a42628b3cdfd1f0241bc0078c82a2cb41dc6cc5161a0fe45828b1ceb320fa2bdc62f516198c645647ed515f9ef62a7483b8af71cad45765628ac922b729dc845515995ee38a2758cda11d623ccc8abcf811bb9455649290c6a2a719346d951519b2635ea8a7cceb218d4536574914b994e3e72742c6c51d0a3c0c7364c5398a6107479c514997ae2f5408c8e4aa28f0f5c7e14e9f8a823a7a8a2d06b1bc1450e5db8d7f226e364c7ee8ddb01fa41e28a0cc0d227f3754834513d9eea3a942488af4a273446489091391c2144ee70c8d931cce35ec89cc15f1d3944de7be91359b26376a882cb931c0644145628ac9211544ce73e8c0d20d544c67c18c0d1d2d44be5c98da11d623ccc79d912d9f02445a895ca470a8240bc6b68ec7003e33847e550f599e22edc62790f5222544a66068f8322423a5a893c8411e61449670d9121a1d63972891d103153a2c145818afd224644848825123a0fe2c0c57e911aa2433f7483d8bb720ed447e62180770b123d0a88ecb55169e43cc837511b9fb6318c5db8e28a1f72d545a78b690a4d44665828b0321f2446457e8bb718be2efc582907d21f243ea88cd1051d65445e1068e590bfa44566f590f0a22733c479651119c5a3a9c883d1071ae9443e57e8c5f22062c1458190771b3231348828e051c5217f46f5510da2062c0c83b8fdb1fba38a462690ff9bce381487f510b96ea2dcc884cec71ce6441e6128d70a20b2e7487d4b97991639d46f38b0315fa35fc87c8ddb1b263b2c77f90efa1de38a277acef5172e1b2c36e8176972f2e445cb8c48a2073b044178ebd1bce440677f90ff8bfa39d287ecb0515fa3bfc6bc85fd1b3639d472b8de7105e2a7287dcda91af143e66bf8b0315fa3df487bd0ed20f143d650b90b8a1e705ec5988974a1e32c0c57e8eeaa1df41fc876cbb71b3135965838b05186e1da411a8d64a1d72dd45b985411c6143a68748b0516062bf483f8e2917822efc5db8c851b3236a2874cb0515fa35fc62f90e797762ee46d48c84a1cb20bc58190771ef62c1477a8d9b1afe35e47144e2397ce2fb47088c5d159e366c6424d8b961634646c54c3580be13f44a78a390d960a6c42887411869359653b805f1ac93b4e3048d2f168e3b4c75c889698332d6460c8e229ef3017c27e894f14720ffc7bc50e380be13f44a786cb008230d26bbcd331a1635da870ccdd1a7a0fa42f14e49995a1e440068e48a1bf2b6c3c8803b1ebd437665685eb1566392286dccaf0bd61d543744e1796f205545068e16a1b332bc06c89410dd1435e65689f7077a392286accaf13ee172c3744f49961616041708f48a1a732bc351804b0dd1434665685f70e5a3922867cb791072132c70b50cd961620e447e8f48a19732b40ea8e48a19332b41d48e48a18f32b40e38e48a18b2de408e8e16a1872de41848e16a1832de40558e16a17f2de43508e16a17b2c2c40a8f48a1772c2c0808f489d8b2c2c2578f489e4f34cc3c585171e4d396e66d8e5a9df71ec45748efa99f333e469b85211d893afe69e8ebe9cab2de433c8e5497672ecc6988316a1732ecc698812ca16f357c0cb50b59a822fdc14850b3964234dc3b650b1964234dc53f4d91969234f46c850af9a7e03ba856cd3f11d138be5aa8e2ea1572d3c6a988bca1532d3c6a9855ea14f2d3c6a98398a14b35041f950a39a622bc447150a19a622bc43fc509f99ba34f4030509d99ba34f420d509b964234dc53f5099964234dc2f4509799ba34f411b509599ba34f42f15093976634c426b4d4b9a9630042be4bf39a7a2fcc0dc509199f234dc4e0508f97fa354c3c44d4597f2351460187dea11b2fe46a28c0305552bd66a58af51489422e02f84fd129e1b747bc4bb1995217ec5d84d1f9a7e2fd468f4d1d9a7e2fd468e4d219a7e2fd46904ebb96aa3aea844cb370f22061c3d15087966e26043d15085966e09c43d14cfb96b2139c2fc8cfaa1072d641d9825319f542065ac88390efe33ea785c8e703ae3c2c33887349b93239c6e481d69d83239c7858ec09bdf0eac6f7841f0a7135ee1d58d7b01ba179a714c1bd1c52196a759ceb303793af675e81bca0ff06f417c8390a0fb06f42618558a0f70ad43f1864509c1318e15a87e30f92318a72bc2b50c8a04e271bc31308ca02d43df8e371cae046c2ae4e5790ae395a740c3131d022112753cea706253be61898395064d31c61f88037102e232a704c3f1069e38246384eaf87e200dc70487269baf375c1f84de19bc20fc26b4c34f0a2635a451980589c170d3c01b8e0b091132561a784b118e1383e707834e9d633ac419c834e9c7705ac1278e4d1c7537366e6827702d538960b58e4d1c4930fe61f8691049d3a561278e95192931f6166877b18fa0f847574e2b859a01e471589a1025d372e16687fd1df2372a702c2cd1c0a04ba83cc65b02261c6283bc02d0cb541d623280b50c5e20da71cce3908c939a605a87bf1cd220da763cec70169383670685db0a2541ce3b2851298e71dec03c8c7d18e541c63bd807918d22a4c234506f8ef62a4c05c4edd9dba0e243bd4e3d80f238f46344e97924e) (ReplayFast.packedGroup 6 0x354c2c48fa9194a37328f0cba11ef639d48f0523998ae2fdc5fa8ec91dc6295c6ac9238a42b291c5a38ae3242a427a920cd530b123ea46528c82a0332fdc5fa8b95203148fe70c8e67148e3a9c57c8c4d173e363c7bd8fdd1b3632746698b4715c63ea484f8c7717023c0291ec6b51b0e3da291dcd8d0ed537666ec8df0a0330a7c80c80c499df07cc8fd5019a03238cc6778ec8a4733844668909aa46f1dc45a38ae502623d4a90ecbf917ea487291ad02315fa32746698fef213e31dc5c08b76a46746f48dc8e5d1bce489c5239233166a427a919ccd117be37ba918d191213d48be6228ea0a45b3c0c6f28e0ea4572e847608ebca453383c7994c798ebe31ba789cf13164a31e2913d1bd2372399c8908e191cea39ec2fe820d1f023ccc7079225984e30a474f522395c637ea910c1112139487e3269218a43b398c837521b99d23f0a90ccc9d15d63ea290bcb6f1f85485665b8fa8a42730a461392119d4e48269048d74a22b31346bf8ba12419483e9078bc3222a383a907cc4d1afe2e8473a8de7241b38a457b9178a41739cc763920996e235c2903ca9d20f63f74902caf720ed37a659c8de8a4072bac5128fa8a40303247d48b311f8547fe59d890f213947f62cc838323f735c46b651f997f22fd460e8852a3ef057c6ca91ed10d2427a8fac75f1b9d47ce0988f12a3e339d42fe820d1f023ccc7078b51169e36228f7d1bd237244848ef51ed8a8216641c18e30a3d738647338a470ee23c0c5a38c4d1afe2e848f58e291bce39d42fe820d1f023ccc70791e3213a266478951eb8ee22d1c0988f12a3d335d46fb879b1a4607dc8f3d0cf23cb15d475051e39cf616641c18d6ea3bf2ef47338e191cea39ec6e0c5fd1c1e37041065103a37a46e46268ba11606440c5cb910d224241dc6698771148e3dec8eb8b47212a266478951dda3ba477a8f0cde720fd477e5d08bb7189a35fc7148e751bcd47765a391bd237231345d08e751bce41fc7ee8cd3238a1dc437b87671cce408c63b909f1d1e07cc5f28e2ca3b72c0457f8b9f172a36bc7bc820f1e2547665fc8bf5183a21c442951d7973e363c5ca91d59b362b145648acb21c5474e007914ca3a3255481e51cfa0fe39d46f351cd9baa375a8e5cc0b227d472616b875f1b2d40f670e903d17ee2fd45ca8ec319df3b8c1908ceea38f323420a8ee51b9a320c896d12d1c1d471659e81311e25470e59e91c182622f2a8dfd1bd181641ac73e51bd9dca36847588f33225946ee2b78f9ca3733e0c6058e96a36f37f446c8f811c3e39dc09481bf1b62431c0288ce71add46d67b2905510d146ce2c4889d1ee146c65e08bbf1fa946be6028dd6a35b440c54e8b0516062bf4873907717822efc5db8c8520f636a28d5cc5b0c2146a67818610a34f2d145a490ed1c21469653b805f186e406a8d1c771167a3ecc41d8e40a3433d248bc519f9cb2364a794ca9f1e5146765dd8bb919d9439e7ee90e718c5466e57e8b031c52317a8ccccc51a1e342c8768f0b1676465e1f49096a1db322c73a4acf9786405262ecc5718ba2b3c7ea51959efa46548828d7f1fba41e44f090eca32b41f47598fdb176e278462f5193a3222f9461d5191914e07cc780518f84b625bc7ee8ef4a31b38f479986c51c1e10546ee8dfd1c3d2bd65708aad1b593d667418f751eb212441b18fff15e93d667418f7509223d628c5cc91217546267148c5e9b8716244aa82cb1d9237c44208de29c4f41f47598bb718bd393672681d90e5e389a634cc69001e15bc6e14c99993231a28b9cb9b1cb23c3c6e5917322ba36ac6d48c85220a46246c98ddaa31341f4570918922322b846558cdd0876328c8c5876714e6408c7f7909d0222047c8138b8516ed462e651843b15c232ac66e8f53133220ec84e8153067e326c5998b632015462662f8bb71d6612ac4878131213a0cfc77e8f52a30f0dd4632511ba0fe446a8c2ccd12131460e72e8e1aa30342643dc8f52a27b33a489e517f90ba088c618cc831c7943e66698f1aa2e737746d58d7f22e6291c19f8e6720c63bf46c98ddb21f241f487b8e191cda383c6188ae31ce22f7c8a84c319afe364c6ed90f71efa36645db90791862291c27f833f20c63bf4811869322fe33546c98ddb1afe3df46cc8bb720f22bfc64b907d17263c3c5708f7922fa2f7c8a84c31867e3bf40988f52a2e745cc6bf8d931bb643dc84f8cb5196e30c46ed90f721f23df45db8d9915c6337408f811113323d4c3b38a73204e3fbc5c28ff89863243c83c5173a13a43dc6c98dda9faf16ec7bc4e719ea61ee4682ccd1213145fe6c98ddb1afe3df46cc8bb720f22bfc64b907d172643dc787917f1afe364c6ed907d21f23ac48988e671cba15047638f7d1b322edc83c8d191e662f5c5e990f7197233146648cd119a637248a88fdd19e234146b68b711cd604647388ff11fae354c678847b1dba45ec8b94fd79b9a349c0a38fd722e211ac6189148a2ff04c47a98ae11ef22f7c8a8917d835642628bdcbaf219939c65b38be51c59341667891311cce386472e85411d8e34645eb8bd3184a2de46918e6b1a0a2fac7168cf1226239745eb8bd31ce244cc38086751b12354c85d8aed1bf53dfe6bf8f7f1bce45e45db8e28a2f341fc6cc517796d23eca8bac32f14ea046417491491d5626140e28d77188a312a8b9c46b0df2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c8e58e7b1bca323420a8dfd1c32399c3b88ee517422fdc5fc926f197e41bc76e820d0bfa478473a91d723d2379c59e907f222a2f9461d80a51cee04dc3138f691b0e107479c92b917c23b2a95cd285239639ec70c8e67148e3a9c92592a7247d32fe9428e7b1c32399c3b88cbf17ca30ec95b91e117c2322a95bd1d7032a47a28c9ce4f1e7132fe73d8e191cce4a145238ea7167632fc62d8d710222464c84e526fa50a35249378e7b1c32399c3b891e923c22f84645526b95d649aa8f4d1d7167a4ad2937d2851cf6379464684151bfa3864733877116764ad48f085fd041a41bc5d08f7b20fe39ec70c8e67148e3a9c59d924b1bee4a148e58ec124562a745758cbf18b635c40888c77213a331465b8cd119a63ea46f78fdf1aa60cbc9378d75183647a265fcaeb16762d34523864d16de3ea465f8cb71f66047c84a52b5a446475a942cbe325094ace4bd89e724114ac66b18e7b1c32399c5238ea71676492c84e8df702220ba46b852af99a24ab668280ad212935be5b48e7b1c32399c46c8c0b180e2cfc6ea8dd7124a338c8638f071dc2231c2078fc31add4aae3d89288a49b24948e64fcd93f610c47e6529399ca2da423d92958e123f0a93ec9bb1d49471673d8c3b167e2da470c8e6711b2302c60387b1251237546eb8129037e38048638b7d1add476e46c815f1b9e0a2c85952a9a32247fa942d1cb24562a7494292a924562a748ed91c523964a1473d8e191cce23643b8927d15ca2f9459e8c3b032a2da494a8bcaa4fb39ec70c8bb71cce291c91591d71ef641dc8ff8be121d9476e72b91d715ca39ec70c8e670ee22f9461d8b4b032a37ea954d2a923b639ec70c8e67148e3a9c5f28c3b24fa2f8487651dba53e2edc73d8e191cce291c9158c4d1fba41dc8ed8d63252647fc87651dba4562a7494f8fdf23ae2cf45db8c4d1fba41dc73d8de5191a10546fe8e750bfa083483788091f023864733877117ca30ec8ed8e1f12aa47446a8924d17c243b2954ce5723ae31345d09179167a39ec5f28c3b25522f84876529da53a3a9a954ce7b1c32399c5238ec11d4e464484f8cd117be37ba953c32f1bed4a9659e8f811cf6379464684151bfa386473388d91816301c6a48955113a387c73b875f254237546eb52a3967e39ec70c8e6711b2379464684151816301c6a4889d1cee1d7c9508dd51bad4a865b281291b9d476e1be91daa53f39ec6f28c8d082a37f473a85fd041a41bc4048baf17f22fd46788ec520762f6c10e529d888214ac904529b99b63c6a94cd095252f26647a951d1a3a21794597527d969249f2780c6330e123c02944ce7b1c32399c46c8c0b180e3c1c09491cca36f2da473d8e191cce379464684151816301c8db91cca033387476452958a8e31ba929ce671aa60b6407c8d7519062dbc90d51c5a3964a1473d8e191d4e2f9461d919117c243b2943d095196a3eca947c4d3239947665d7880923b240ec76252859cf6379464684151bfa38647338a470ee231346bf8ee517422fe45fa8de720fe45e47bd8bb723ae38a4942928f23fe2cf409892871a6647149298d491aa22f9461d837d252a202473190191c3e2f8494452959dca41bc1068be11d954a1e5d08de720fe3dec8eb8e7b250a4a3c59e8e191cce291c6268d7f22f22edc71491ff11b21dc46f28c8d082a2fe45fa8fdd19e22f9461d9287175e20248d0829f1b8a08746a48955113a2cdc8ed8e3d18f239da949c4410a5635aa947cde71742313494791789bd325ec4f38d6aa50b379c5d08c4d1afe45e45db8e2920fe3dec8eb8e7b1c32399c0af877118ae4a148e28be518760f2c6f48bdf1c214a166f38ba1189a45e483f8f7b23ae39ec70c8ea717f22fd47ee8cf1250a2f9461d9191250e2ebc40491a1053e2f6c10e523ba4762cba948ce9d1c214a3e6f38ba1189a35fc5db8e291c32399c3b88ae5251b2cf4945c1311ea54a261068ecaa50f379464684151bfa3b94837820d17c23b2a942ce7b15ca31345d08de71afe45e45db8e291c32399c3b88b3d02623d4a8fccc4d174245e483f8fdd19e22ebc40491a1053e47e2941ce750bfa08347c08f331c1e309c61491faa50303245b38fc2a4ff15241eb8f00a4fb334c9185157a25a39dc8ab51fd95fa39d42fe820d1f023ccc7078c2723f949ee3268c5aa4f315241eb91faa4ef024c0c08365241544468de91b9070620842cc9110a3fb30a48fe5275a426491a896c6c5082a3b9474a8e77225949ce0cf8d231bed49c659d8cd3213d39be3b88b3d15c63d4c70c8ea7148e2cf47998edd1346266474a909d1cde49be8c88c3a9cdf2b8c57d8af91a5a16ec73782351aa6328c7d4525396022bfc3b8824324a63d4a936d1d702621dc4789526b994a1f5c7d452698b763b62933cd27024249968278ea0a4bf2ef492f520f9dca31346458ecb172e08347c08f331c1e2ef49075263a45a491473a5261a4562a745d08f7b1cae41fc5de8bb71bce41dc92fcb03248d49764a18c82a4b710246415259993e495e57491baa4ab471477552539e222b840db8234a4a343b46f3524f994243e2926cf331cf638647338a470486379464684151d4e48ac54e84ed0a5a10246fb9073190633549258b4723ae3dec7ef9077119a32846e8524b99aa31dc84f8d71003e316a924cbc3248f383c73a92459e6617f47c0820ca487) (ReplayFast.packedGroup 6 0xcfc434906520aa4a8414f8f49195233c48818fdd068a334c91d8d511da945fe4668d689c6315040f988a71c613c066a890f8a5432ef491491bd18162fe45fa8c071b8a255444e92c1225a1d7c9509144a4db478c5859261176e31346bf8ba11bce38a45f1926ca5932edc5858be3259137a658591bd237237a47808e67148e478c6b9923122fd3c065f28e2c9bd32cec6f48f011a92478c5de9229175e4b2c5f28c3b254e46fa775cb3b23c647fc84f8eeb19aa379c8859246a54f202495351f1976e2e846268d7f237a46e45de8b0b23e244848ef8de71c5247fc19f8efd23c6498492a91d6a3e3478c52389c323fe3bac8f88de6a2ff47fc93a917e9e03478c59d8bb7161631346bf8c5717424b2c7338d732592291c93a8de71c52243c78090949bd337a48df8e191ad6399c7538a4724954b2e8de91b917ca38b2964c77123c649848eb8b3b189a35fc5d08d7324ea379c8f98e28a4531b1420a8dfd1dca41bc76e9117245135ae70c8c3b1ad637da5bbc925201537a66b191bd2372324c6f48e2d1cce37dc5238cd5213d48de8f1920f16ee48da963c5411692427c63b81f31c614b160f988a71d1d440e8f18b0b24c2475c5db8bbd241e1b1420a8dfd22054b0e42e8ec896ef478c585926116ee2f8c8eb52459692291c46c909d033a31ba5bbcb4916d22edc8de91b9189a35fc5d08ae5032a4a1c89091df1bce38a48e18767204647fc0f988a716ed4a1e66e8771148e2f2c4cc883b250d477692f8e28a207440c707924523b948de8de91b9246e2f9471652c18d8a10546fe8ee51c3e445c8c652bf85ce43e295ecc4d1afe2e8483f8e291e1a3f72780ccd117d2384291bd1e3241e478c6b98bb7174231346bf92751bce38a47338a471616498462b8b3b121e42546688e11246e2fa48eb52319d4e0e0c2cc9106a3d733c41978d8aa54f2edc5d08c4d1afe35cc8f192751bce38a483f8e67148e3c3459d890f1fba42546788cd5254e362a95bcb4119a231da8f4c809175e362a919cce12501482675386830c2e48226b5c79b103a35aa911cc4d174241fc8bc8f7b2445490672b91d6a3c72f8c5f091e3248239ec70c8ec11d4e2e845f28c3b24fe1c048eb8f7b23c241fc9198c8aa3c72f8c8f191e91cf62f9461d92b717c2322a95bcb3f248239ec70c8e6711b23a9c95b8111033a35c47738c5aa3c7478c5f091ea9c43324488951eb961639ec70c8e670ee22e848768de720fe3dec92a91d6a3d339ec70c8e670ee231345d091e11cea47a46f39178a3c72edc9208e7b1c32399c5238de52456478c8ff90771ef647ac8eb517f9bce3baa94dc5cd1dc532fe60d923d9a46433a78ace131e294a967a484cea4df39ec70c8e6711b23a9c6058c070c5a49fc59f8b6918de3c1c2078dd51ae2375c62d8b5d250b1adc7e152b190922f2a95bd2411cf638647338a4723c64272920cbe3248239ec70c91cb256e4a7477292b11d9608347c09285191647848768de7256630ec93791d7254a48f26c3cd871d4d490673d8e1923964adc94e8ee525623b2c1068f81256630ec93792851bca323420a8e6717f62fd4575926b1ade490465f8c831bee37c4174826b1856048294acce125294ade5f192b71aa239ec5f28c3b250a472c70c8e6704861dc45d0929b22fe39ec5f28c3b167e49bc94291cb1c32399c5238ec11d4e388491e8de717be2f846f790ed19a248c294dcf81041a17f48f08e7523ae47a46f3837d20fe38f4276885d253637da91ecb0b1c32399c3b88de5191a10545d08bf717f22fd483f91151ef6475c8f48ae3014a490473b8e63026e189c91e517fa56e39ec5f28c3b250a38647538e6724d645fc93d8bed197d35be73d8e191d4e3c046b752b797c64ada93dcaeb167e291c8c8909f213a32dc0888fa924f635c295bce7b17ca30ec93792852396386473387711d4e3b9495b92bd256e39ec5f28c3b24de4a148e58de5191a105470c8ea71cce2e84710923b1aa649042c484a516622b8c6418d7523ae33a47bd8fc320fe46446f38be121d94af67c0820d0bfa47848eb91e915c6352491d8d53094a3ea46ba8cc116ce3f0c8c88be11d95488e8eb8b4b032a488a91dcbf917ea48ec7314e219cf62f9461d8b3f24de4a148e58de5191a10546fe8e191cce23643b88c0b180e35244aa889d23d239dc8f0875f0bfa083470f92a11baa375a95bce7b17ca30ec59f926f250a472c6f28c8d082a37f470c8e6711b21dc46058c07256e47842fe820d1f0238846a48955113a387c73b875f254247328bfce7b1c32399c942926b24de472c3b88de5191a10546268ba122fe354494291cb1cf6379464684151bfa386473382430ee248ac54e8ba10eae088c2048df7253641fc6f38e750bfa083470f92bb1fbe327466d8f1aa2ff320c7c0820d0bfa478473a91e92576379c0f3917f20fe48647ee52bba3ae0a148f4529b989a3f7464e929aa5732cec9254e219c32399c9358aeb1bca323420a8bfb17ea49047108c82a4df472c73d8de5191a10546fe8e191d4e3b949378d63253a4ac4765820d20de4acc61d8d6f1b0e37da937cbe324dd361e174826b24114ace9598ea6997f354494291cb1cf6379464684151c32399c1218ee5189a2e848768ecb1bce083483f8f8119061d5c1118df71fba336c64e8f1a9c432cbc7108df0a5234a446da526fa50a)) (q (ReplayFast.packedGroup 6 0x291c3b88be523c6483c59d91bd237238b4888909d033a266491152bb99a2427a911cc6f16622f2a789d23724562a7472b8f131d82313491b8ba122f2379c9138a4723c6483c59d92231ac64aec5e192451a92313491b8ba122f2379c8f1920f237a46e45fb8bf924922f94716837d014a0424960912d221604dc3138f6909da464a911d09f19a22f7c6f74f1397c6475a95dcc4d246e2e848bc8de7244e291c6cc91bd23724aec5f28e2ca4531b1420a8dfd20de37749145245a46e48ac54e8e57248a313491b8ba122f2478c6f39227148e1dc49078b3b1e26358c8f18de9189a48dc5d091791b3248ac54e9223178648a46f392270fda090c90791bd23722fdc5fc924916a22d545f28e2d0212442c792912d026e189c44e8f691c2617947b78f390b12354419791c7249e41ea789d09d13323c4a922cbe323ad3c96424875f1e49488e6f39227148e46f48dc92bb17ca38b26aac4df202137a691b91e3241e46f48dc8c4d174239746f48d551bd2478c907922316d2208431692449aab1504890922723da379c8bc9115144a2f0c6aa8d4908ae4b045758ba11bce41fc8de91b91cba478c6268bfb17ea2cec7d5833f09fe40bc8318fef198232a46528c9d24f6471c7ee8d6d1a56250c91c8d851e8935565128ba1237a46e472e92271bce41fc8f691210a823eac5e18a2515d6478c6268bfb17ea13fc811902f1fde1a4c6608ca9194a32746c48e43238e3f746aa83071aa235a41a8927b191235b43438d2b1b063d12767d2b523ae2d1c95e4fab95d62cec84f909d197232dc0888f171f563a3c93dcb6f1f954af63b38a7320464af47f75223948e37a48de91b91cba48dc8f1920f18ae376c6268ba11676488c57e920324d6311c6548cb7193a427c63b90e123fa16648848de720fe44547ee8bc31a2e383c8e38f331c7e051c7c084cf041a37cc2fe8f1910fe36d2911d1e31bd246f48dc923724562a746268ba122f2395c6f392751c5a488c4c88be323ad488e8f1923724562a7472b920f16761dc49118bf123ad488e5728dfaa1e32c149244de9a37a46e472e8ba11bd243c473392271bce41fc7bd8be51c5a06545f191d6a1e3478c6f490f1032a483c5a48b69148e46f48dc8e5d2446379c93d8afd254e427c84e915302224a0a93dd23724562a7472b8be323ad488e8f18de921e21ec49608915241e2d243b88d49246e31345d0907f22f244549118bc31b8a44b44fe927b24d6478c5e191c702be31345fb8bf9026e10247b48ecf0506354c719921924723f7293dd1bf1c3249ec75352bd996e427a95dd23723c6483c36284151bfa48ac8879077254e47fa878d1bd2372478c8788de724ea2f9471650f1a3c6483c59d8a4702be1dc46f48d49246e31345d090f120fe45e488a8f7b24d62f0c6e291c71c1e2f8c8eb92bb022e4b0489692bd237e386491f8ea719324ae491c8df7066a360c71f52bd9786478c93591c702be313420481371d9e354c90a92191ac63f7479c8e5f247137a68de91b91cba48dc8f1920f189a2e846f492bd244e379c8bc8aeb237a46e472e8e3122422d245b48b771f5a054c19f84ff20ca31bc783840f20163a3c5ae864d1fe13eb65758e310a822d24963909d196e04447d68e6b0c9a30946b651538c9a2bac65c8cb722a63eb25bbce31169233748119025258e42746378cb5123e409a6e8ccd321294af66f491bd237239748f192bd178648dc6e08dd117c6475a72dc4d3228937468f18771241e2d245728dfa9b8b2f0c6e252bd91b2291c8f1920f16922da491b8cdd0d8a10546fe922b189a443c88a8de7254e47fc84e909f18de41dc65a891f1b322bac7d952a783e6229c9414de9a37a46e46f48e6717ca38b2954c7d7194a3fba6e2d0f1248d37a65f191e3241e2cec91b8de9178637043b891d715ca37ea8efc89519ed47c64f3897b23f54b0e5fb8bf5258549d66b99274a5972c149234dc1a4562a7472b91e115fa37026f4d1bd237248dc8f186c5082a37f488791151bce49d45f28e2ca56b475c5a392b4a4872ff47079242a46f478c90792371bd22c2c93092cb23e21c045f191d6a3e337a44108be323e14b2e8de91b91cba478c90792371bd22ef49148baf176e31346bf8ba117f22fd49658d4923be35246f491e3177a48a45d78bb7245631345fc8bf50486291c6e28baf176e478c6268d7f174235cc75392751bce38a495491ff237e358c9534dc59c3246fc4048dc5053e3d246548cf1257a379c92f90771fba49c46b1923b1aa243e28efc5411cce44848ef8e311c32379c8df907f1c5220246e291ff053e36340a988691e921dac82a905d195233d467891c71fba334c6e88c931d8e2ddc72d4dd1a3c648a491d8f6f1aa212d48bf8dd0a59746f48dc8e5d23c6483c91b8de9177a48a45d78b3b176e31346bf8ba12596358c9368d63237a46e472e8b0b177a291c9648eeb1c32324c8df526d8a82399c89091df1c32379c8df907f1c52324c40491ff1d8e0cfc434906520aa4a8414f8f49195233d467891c7257e3f72965d1bd237239748f1920f246e37a45de9229175e2cec5db8c4d1afe2e8496591e3241e48dc6f48bbd24522ebc59d8bb72456313412188d9259238648df880924da497c83b92a1053e3d246548cf122063f741a28f0124754b2e733912123be38646f391bf20fe38a44048e3123fe) (q (ReplayFast.packedGroup 6 0x46f48dc8c4d1afe2e8477592c117ca35ac93a8e5d24c638b49138b69032a1dc424a92b525062cf46d65283a0ee38a4941924b10ba47f4626843b24aa36646898a5722263ad4961524b97c2483a6b5d1fd189a35fc5d08de71c5212ac5f0920ea4ab46f48dc8e5d244e498c7608def19a2337459e8ae5237a302c603921920d62db46f04eeba4de48148eb8b3d15ca46f48dc8c4d1afe2e841428be51dd549be9378b3d15ca39ec70c8e670ee23a9c6268d7f17422f9461d8b69032a36b47148de724aa2f84876525591b2291c8c88c6f0616067491190969e0339dc929c8491c8149be73d8de5191a105470c8ea7188e48ac54e8ba123ae3dec7ef907f20ee379c57b8e751cae17f4678820d1f022f9461d8d6f24de37dc8e58d87065e2f84876919124a62f646c551039cce057c6ac83dd213642a666c8df6a38b1a9c8e64c47988e2f946a491c51cf6386461d926f23962cfc6f28c8d082a37f47338771189a35fc5d090a915ca36b47148de71cea17f41068f811c3e2a0473b88491c8142a66a491c51cf6386461d926f23962cfc5b48de5191a10546fe8e6711b23a9c5d091d71ef641fc6f38e750bfa08347c08e1f17c22a048768e77232231e2623d20523ae2b946a491bd237231346bf8ba1188e4b0485491fd09562f8490750a99c52379c93a8e5d24c6489c24a90a91bce46f48dc8e5d244e1dc459e8d4900ce455c4248e40a15338b45b492b52506379c8de91b91cba489c3b88b3d1a922a048ab88491c8137a69038fdd20fe41dc92f8de6a5074a0c8df4c47967a2b946a491bd237231346bf8ba11dd62cf45728d4923fa48ac8de91b9189a35fc5d08c0b180e311c8fe84ab17de483a623d0771c52379c9318e5d244e1dc47208ecd15ba21248ab876f237e1e3c6cc92cb046a32ac2b78f9d1976468c5b6906b1bc13bae7758b3d15ca47f48de91b915ee2c044078dad0ee21bdc3b38a731cce40148128fe51fd63864716919316d2311c6e78de921513bae7148de724c649d472e8e2d244e2da48c9877111b2373c964c5471c8149b6421917f96da431a5fdcbfb17ea03e41118df09f5b0cac7d452b99b0637c291fd1bd1816301c72d52199642057c7d982032131322667e8c64a29f2db48a75239a37a302c60391458d4e4512927cdf31d51491e5de8b07248d464e8de8c0b180e04a48a2528396d223648de8c0b180e2cfc7b092830d6e451c8358ce71bc149ce59c912d8d4e3bda921cc831f014a9e66f8fb2959f2fe45fa84351846214a737ce5b1e0d491666b8b4508c6426a6e0ccd721313b3e5a280b3213535a666c87bd213548165d08f7b24c2481483f8afd2492379a6cfcd9f04a235a2623c767204a1bdc7838129201548562a483d71d1d455e362841522ad37a63af8e2e9ec315242078c6ea5972ef49654ec397ee302c5fa8c071c3a41147718ec306423d82862c4a52189478e57e92489e272c1c9245237835642ca888d0cd066948863848d74a153098c3068b81059e42a28fecbe123f948169158f7b240a498295acb4f16aa098a911ccb519663eca8fecbe323fa379c5d0907f1ef6488c8de91b923ae4ad43809221256a35245d091fd1bce41fc7bd91d7222248dc88a8bc324463c4c8de91b91cba478c6f49229241e2cec6268bf917ea291c90a9271213a311c6a980c906563f7408891091cc6471c76780c4a443399c5f28e2c9d9f394c71f52b59e262e848fe8de720fe3dec8eb8ae32222488c57e91e3241e2cec95a8ecf0dee1d9c064902324423a3a888d22323c6483c5f29110a3fb488c7898afd237a46e472e91e3241e2cec91391fd148e427c84e8cb9196e04449009282a4473c4c57e91e3241e37a459d923718ae488c5e192491b82383c9228e6f23c648dc9118bc31b822b3c9538d49248a3c4c8f19223178646f48dc8e5d1bd248a45fb8bf917ea2b8c92185411cce2f9471680a5225a04dc3138f690f5e36347318d530b1212948e38d6d194a33a45b38f171f952b3e5f191d69cdf46fc70c8e670ee2291c84f8cd11c222fa48eb8e6f2569490e57191e3241e2cec3b88a47213a26647a952a797c649148f1923724462f0c6e08f1315fa483c59d8cdd23ae4ad457186f70ece29cc95e9023213e48ec84e521b9cce486c6ba523b996a044408f8c87170a3a3a922d1e3246e488c5e18dc11e262bf48de91b91cba37a4914920f1ac62f8c8eb924515c6352491d8be3248a352478991e3246e488c5e18dc123ae2b8c57e8e0f1bd2483c73392a71d4e399c6b18f1315fa478c6f49229241e2fe45fa92431cc61ad43e68d8d0ed63dbc26f8acf1ae2308c9398e16a54f39bc8df523b9c3246fc5f28e2d1c620df408481f3114e490c960910909da48ea922d1e3246e488c5e18dc11e2646f48dc8e5d241e4ad43b88e671c622f9471652239e262bdc57e91bd237239748f1920f167648dc66e922b222a41dc6f38f7b244e291c91191d715c649148f1920f1e2646f48dc8e5d246e44546f38afd24ea4a9c5f28e2ca48b427c84e9215196a044408f8fb3170a4a0a911d1bd237239746f39227148e478c760920f1676488c8f192751e262bf48de91b91cba483c9538be51c59488e84f8cd117d237ba789d1bd237239748f1923724562a746268ba122f2395c6f3926324ea3c4c8df8be323ae488c3808be51c59488e6f3922711b2) (ReplayFast.packedGroup 6 0x49ba923cae315f2372c21d8b3d1cb23c3c6d592471b262f7c6bd52479ce229dc7bc85bb03563d4c9238d049ce32cf47388999015a3d4c8c292479b2a016a920c3751d153f5e0cf8e6aa3a32b8c57c8b3d0ee247447eb8f52a4b744c47338e19226647b472e51d3999243828e8cca319562b8c5a68b3d0ee23ea47ce8f531bf62e041d6872f1076227c1be90a71f6642241e34add86fe3192745cbd717aa3a2a922d09b08c61a9c8059084a543057c7ce909b1a7e35646334e7195c2334459e9095067e418c77e8e70a3b33ce41928f3ea37b0bf41288e60a45347bc5f18af0a43b39f4308906b180a31c2951c30f201d324e83d910522353b9662f8f7d20fa3664882529f8e86425a567d09b1d871a9c80552899d0241b2930d15d1b5147be72c8c9695e336ac5cd8e591e1e3bd45788d7f15f2364c6cd8ddb18922e4c83e4af19cb23c3c77a8bb71b323df46f48dda9deb457477a522b9b46446276ec6c5082a37f476e906f1e66377470791191bb639646c94de99cb2364a775ceeb1bd2379c8fe922b15e247f447c8be121d92bc683b8f7b23ae18245f090ec9dd73bac8fe922b189a2bc48fe922b189a47bc77591fd245631346bf8ba124c247f45d092891d863bac8fe8acf24562a745d08f7b1fbe41fc94f8de6959f475c2558acf17c239ec61d8809175e379464684151bfa3b946268ba121da3b2c6f3820d20fe3e047ee8cf119263b1470f903b25464872944d1cb101e0b748eb8f7b20fe379c5f090eca4c341dc7148f7b1fba379c8eb929f239614945f090eca3df44546f391ef23fa48ac54e8af71cae475c2559260a3df41dc7bd8d9923ae10ec9304af1a40a475c57891fd245631346bf8ba123de47f42558be1241d47be83b8e291fba379c8f7926324ea23649448cf124522ebc59e91bd237220248ec8ec5192638b481d92c106fa4a82944d1bf0a4a2f849074af195e247f42558be1241d2bc683b8d9908762f84907526f85fa3902930cbe121d93b0e8fe8e7b1bca323420a8dfd1dd63b945d0906f041a17f473a8de720fe3dec8eb84ab17c23b2a881ce7b1c322fdc5fa8a4122063b8a775d1fd1dd63b0c58592611dd637a46f38e7b1cea17f41068f811bca323420a8dfd1c3246f48dc8e5d244e1dc4699926f23fa48ac5788de71cf647f447c8b1901fa43b494491ca95e341dc7bd91d712e6182457291cb21da4a74404928917de2bc461d8b4b032a49147208e1f15ba2b544aa823523a2474c92d5261a4c2475c3048be1241d3b0e8fe922b189a3b0c8fe922b153a2bdc2c592409d8741dc7bd8d9923f319f48eb52899bce386494e8bef1876202473a85fd041a3e046f28c8d082a37f48de91b91cba489c12192891a6625548e88d51081213b46418df71942336c7a652899c3e49166f38ec1237a46e472e922702be49145f38dee9dd747f46268d7f17423bac90291d725123bac90291d724de47f49158c4d1afe2e848fc8ec324de3bac90291d723f22b948de91b9248e48148eb91fd0956483c57b8b0315ca31345d08bf917ea2e545de925f175e20246f3907f1fba343c67891a1219a0a7c2678a1d03162fec8e38b3517b62f9c4298d4912aa22749608f1f22ae36b44dd911300b635441b390591b3d491e88a8de724ea39747169227169606543b88dac9d8741dc7148fdd1bce3b0c8de91b91cba489c071877124ea38b40ca8b4b24c62b945de924725962ebc4048cf12176394c5fd91c719264b044dd91931c82453463a8ad904693b0e6cc843b17c2483a944d28915ca47f440791bf1c32399c3b88ec318762d2c0ca8daca51338a46f39263237e14945f0920e986b003c8a64ec3a3fa12ac5f7920e992720245d78cf11d8a255442e925119263b0a8fcd1fd245631348fc91fd09562fbc90751f9a0ee3f748ec8d9908762fbc9074eeba3fa31346bf8ba11dd647e47758e7b24de47f49158c4d1afe2e845678c3b16d2065461a8eeb1cf649bc5678c3b032a2d2c5728e191cce1dc46d64c35a0ee38a47ee8de7186a39ec6f38e750bfa08345a58e191d4e2ebc4048cf1219a0cd4944919117c243b2944ce7b1bca323420a8dfd1c32399c46c8bf717ea4a247838e1f1ab2255442e8ee2986b366421d8be121d947e68e58525101e38a46f38be121d949466ab885d19e2362a567d1fd245631346bf8ba117de2b3c43891fd15ee12ac92891f8959f41dc7148fdd1bce43b421d8d9923b333c48ec4eeba3fa48ac54e8ba123ae3dec7ef907f20ee379c7758e7b1742475c7bd907f1bce39d42fe820d1f0249bc9158a9d20ee2bdc72b8baf19e2379464684151c32399c6ab91d9101230ec85d8f491ca60a7c5fd8c83159e39ec5d091d71ef641fc6f38e750bfa08347c08de5191a10549158a9d20ee2bdc72b8cf124de2ebc8fe88092176394c5fd8c8323b230ec58d8b1f16022bfc6a48955113a39ec6f28c8d082a37f45d091d71ef641fc6f38e750bfa083470f89bb1f0239dc70c8e670fda038c9158a9d173e2e548a68c3512ce365c63a89b3236d2b3e5678d75252637dc6c391ea9dd7472c16e8be121d949be9378de91bce47f4775860917c243b2775d26f1bd2379c8fe922b23ae3dec83b88f917c243b2623cb3d1a921dbc7804de9a3fa31346bf8ba120fe38a47bd858b23ad49be9158c4d174249bc6f4926f240a475c5728c472456)))) (q (q (ReplayFast.packedGroup 6 0x358c09b85c1212e39dc8398999237949165b9815f248a4862567c3ad15b2329c7cf8159159d4c066728e369fef446473a92f999a22f7c70852ff99ba05d45708b3d1bce44647818b73169e2d4c7998da102be4bfc0ba8f331b422ebc8898e21112a276c70e8c83194e3fdc97c52ffa336145c5ef8cf71c2222540c592191c3a3f4c6c1903f1b863fdc6538c82a5fb151483952fb975e202471052f997be3842710ccf11c4242ea97bce05236a2f8476552f58d8a10546fe92f11c1e2f145e38c8524c24bbc70285fca5e738142fe5261a4c22b2c6d452f1a1d2379c73a8e050bf94ab65f192aca5df35fc9758afd15ee39d47078de7178638a2976cb39213541d684b902f219539a62a08b7516e639a461290749d87086c76184e2a5d74b847078b031cea379c87752e1977a37ac8bc4ec3a0423b0c84d4ed3a5c6466c5e08bbf1da54b8e5dd8bb91da7498462452ad8d8a10546fe8e050bfa4ab473a92291f023ccc57e8e0f18da2b0c57b8de7178638a46bf8ef525b22f7c70852ad8d8a10546fe8e050bfa327c6558ac3158248a47c08f3325b62f847658cdd19a62cec9568ac3177a2f0c62f8e751bce45e47148ef515c23b4a956ce0f160639d46f390ef1dea182457092ad1e363d944e692e31ea6266441d8dd102a60cfc64d8b3316c6402a971cb3b0dee1d9c800902321c2428a8dacb3b25331dc45239298a55b2cec4cd863520463bf494c4d81913e37ec6c0902b01414ba61d68bcd206201c2973cd49113a3c02877d0ef1afd3c960528f249fef2b8459c815f1f3a3fdc84d8b5f215e40a43be5061841617048084ff795c22ce40af82bf1f3a426484d8d3f03b2080c6ac8ff7243a41844aa8cbd1dda35446d24b2d9c9e3d9a968ccd71672327c6558ac51582090c0af8f651e36426c74e89cd2146258c3bb902921aa4b445af8ff5165a3e7296dd22b1c1e368c63650f9a0aa43e28e4c69923914b4e59e8ae10262162c7a9528b967a2b849455229a4524b4c96d8b931cb2325c6c9924b15f62be46d592e725a62f846e592291cb2364c9748ae7167627846698c9d1d464ab48da92e325c243e2974cbdf1af54b9e7bc92e724d22f8c57852e797be35ea972c7bb25c7278491a899aa5c327845738ac116762bdc4e690a3246a258a8dacb3b19a646d47b280ad1336408484c52df999a0e947b25269a5ae40843b38b3924d14b6e72c8d931bb641f46bf8afb1b56498496d8be31de94b7608f8c86a55b2ce40ac84ff25594a8e54392a2a5b739645cd8c851b264b645ef8d7aa5ab399c70c52d9967a19f45738cab193a2d3466b92d91d3a05648108fe11fde3fb43b3899b1ea62fe478d883b11aa4b5464352d999ae2cf433e8ae71582327457b92c31ea61ee484c8953204240044cd92cea5ab2d8c85752c3993a2bdc37b805b2002415496752d39cb24b4c5db8ee51bd2376a969d2d3258648a48b98be31e1e2e4c6d591051afe46dc7bc8d931bb641e45cd8c491b364b545ef8d7aa5af2ce466b917c9e5333341d28f28a5ab2cf466b917d1b2a21a47868be11b954b4e9698bb71dca37a46ed52d3a58648a48b992d2a30f2f5c5ea9186a5a744145628d7f17362e4c6248dab1b26376c83c92d315c23b4c5f08dcaa5a72f8c6cd52c3a5862edc62f907d1bd2376a961cf0f245236ac5cd92cb24c232145f18ef525862f846e54dc38812370a968d09b16ba3fda967cf1b1eca2734851506195c22cf4655815914e6426484d87b916be3904830900b1f6a2aac84252cd99ae426c5ad900aa5872b847698eb31b26376a769c131121e3b4a871cbaf19ea276c86651b599a646d484a525582be426a914d14d245236ac5cd91731cb23c3c92a8b9318922f8c87152559cb23c3c9658be31de93a8e6688b391d3a3a8c870524b95ee367c6c991051bb641e46bf52839ada007c76351b795fe46da871cd9b158a2b2487151d192860b2c7764ba78b3a2e9c79b514d9cb2416682c9105226e3f7282cd0591fb548a6914914d1b3e396457b91051afe41e46c98ddaa29b48a45f0914ca10f2d8c5c2832b0e0242bc82b9086a2df10ec523877115c62bec59e91d122dd35ae36b837f24b6412c7c3529397463c625fccae3167a3d4c6fd883b113e328c6558b4d1fd63fbc5fc8c8723272e148534d9f95ee39646cf4d1f9a7e398a957c12704fe2b3292dc6d715b92b666538bf8a2e73dec72c9136a29b453472c8dcb167a3b748b9922b231a3ac46b18f0f167a36ac5cd8ad914ee2b845c98bdf22ae39c42558eb31b26376a56ccc4924c24b2c6cb925115b2496c0af8a4717be4abc8a85251975e20244aa9250a01f049c13f900ea07f426c5ad921ca26b44d4772514d9dba45346e58e59207e29dc5708b931ce212ac6cf503f97be455a8a6ce591e763ac46d58f0f173631249308d431b962cf46ee91731ac64b2c604914d1b2e33c45d788091d8a42f481d903f20862f6c62c8c2b1c2e34ac68f8745043a22746a2514d9afe496c3b88ad9229a2f948c951b79b26376c83c4d979b463b9256ccda321ed453659e91f320f2364c6ed5193913e0df461d9132a59735fc82cd13520f9367e6d18eb2a2af364c6bd4f1f994e491e1d68f9c97f733ac8145229a3de48a45fd8be1248d2fee5db8ee51bd2376a8d0ca771ef1497e67982231e59430633c90c097f30eb47f6526f9092) (q (ReplayFast.packedGroup 6 0x376c83e8f031bca383c7998f81173636ac6bf9261190a2edc72c8d931bb63b9478792d525ee2f8c77a4f3d97c63cf297bcca324522bac7998f81167a3e74801843b17c2372a801c77115d6400a761c77119462bac33e8b3d1f3a400e7d488c71bf53cf696a8f031bca383c7998f811cb24b2c7878f3d1de9360657282851b593cf67818de51c1e3ccc7c08e591b26376c7598b9b1b564b2c9308c850ee24a2c2558be11b9542865b78fb29a9f342c6a7511fa5aa291c6b891911af9359e4ed81471c41353e36b8c4ea4e712ac8e152ad993e2ba433e8f9d10263ea2914d229255a2e4c5cc8b9d1dfe31242fe9273177a2f0c73a8de7105e457c6a78bdf1dfe17f49398e7518da384477f85fd1f023ccc9398e751bce20bc6138da1226239746148e9f148e057c5e18bbd220a4b6c6b38b3d19a2447c6824d6797c23b2a6a7cbe323a94b2644f8e7f1bf647cc57191649b632cf47838db116624b228fad1f51ced39fe407878f22c949e659e8e9f11b21c0493c8f071b622d9c5b2840f1cfd46f666591bca23f02b48b69094a4e73e04799922d1dfe17f496d8e0f1cea379c939911f1dfe2f847658f811e6636848948eff0bfa39d488c8c0d18123ff45ef8e10a23f35945ef911ea4e72f8c872511f967a3e047998da12252057c77f85fd1cea4464708917d19a22f8476551458356451485951f196ea2dcc8f851e999e247a2800cb3d1e6636846a492e71bf614948994ffd99ba2b8459e815f19a2486484d906b16b637828dec9a91e5d4ab65f192ad24523e047998bbd17861b1420a8dfd1c0a17f49778e751bce4bd456192db1dea2f84765924515863bd45708e7518da39c45ef8e10a48b12ac21d9188959f203c3c78ff2a4df2cf49374f01967a352429d8f00a60b402c7cf4ff78ece29cc9848cb71fda1cbc81452e998062ffc69688491cee049c80e81931ed14c263b3902114e632ac84c909b040640a45ad8b5f204e32ec7f650fd901e43563c79188a55b48a47c08f330d8a10546fe8e0f255a4bc2684c0fd011a4592851cb3b19a6337464f8a47048644646ed8b0319562b145608f1b1eca4c1c6e8927123a635446989073214634ec6b18db512c6342463290d51d563edc0e28cc708aa442c17f8c4aa1cb2e748728bb721f94c1e78d89cd1ec9438666b909b20d62d7c6f04edd9852309c74f8da11cfa397470d5181967a05645399180a55b48a47c08f330d8a10546fe8e050bfa4bbc95692db1dba383c56190e1158610546fe8e050bfa39d46f38ed322462d3c5a88f81167a2b849839309082a37f470285fd1cea379c89191191aa22f8476592e90a4a3fdc98284151cea379c8918d511fee33745708b3d2232376c5ba8b7316062b047998da112de2e8c7088acf190633cc92291251cfa16248de8f191a06342c6da83e91d3a254c0ac9021205a36547fe90010ece224443492e7212e358c597876b1fa6360c88f8f411e8637846f18d3f24e62d946a78fed1ace428465888331e794ba620a8dfd1c0a17f45708be11d9639d488c8e7117be3842984d30925d236042928be11d954ba66fe8e050bfa39d46f3912315c24ba464182231e063ccc6d08e7d224a400c65b8f9d0e5e4872801cdfd1c0a17f473a911920062b8459e8dfd1c0a17f473a8de722462c0c57e8f331b423b0c5678c83044639f489292f7248a337452d500397be3842984cae1167a2d3c5a884151bfa38142fe8be11d964c2466e8ae1167a39d46f391191bb62b047998da1082a25bc5d18e1119a239c456792450a4a320c8928cf31cfa46f42c48f191a06342c6da83e91d3a254c8108d9520061d9c029886925ce425c6b18b2f0ed63f4c6c1911f1e823d0c6f08de31a7e1a9c6a78d9d1c8e0bf48525309a612446473a8cd117be3842984d3090a4a3602984c4151bfa38142fe8be11d9639d46f3930522314c1e56184151bfa38142fe8e751bce3b4c8918f811e66368470f93072612446420a8dfd1c0a17f473a8be11d96149497c8d5102ea2cf420a8dfd1c0a17f473a8de72232376c5ba8b731e66368497f8d131a2e342c7088db507d23a740af8d95224a21a473e909712aa358c928919b0a2e33dc44a818b1be638747e98d830a02370c5978f39190612942e084df25fa38da97fcd511bce105497f8f331b423e0c8368d5102ea10548928e7d1df2255497d919b089e145c74d88950316261470e8fd31b064a8c6e19047190619b46de8ec91cd2210497e530997c23b2c292930910ba250c35d8e7d1906329c7799182a61305d459e8dfd1c0a17f473a8de72232376c5ba8b73169e2d4c7998da11fee4c246898d171a1638446da83e91d3a057c0ac8d95224a3fa44348e7d212e25546b192512336145c67b8895031637cc70e8fd31b0614046e18b2f1e72320c25284df194e4c046d2530982ea379c7998da11f064bfc8928e7d25f6466c22785171d36261495191211d2d4c1e6fe8e050bfa39d4570911917c23b2c7388bdf1c2143865f18ef4a53f0fa494f90e0a5d3329c9745305a60a33745708b3d1e66368420a8dfd159e4914641912519e639f48de8f2d0b1233dc6818a4f0a2e443c5d790bb206a394c981530597be3842981cde31e8146f60c58df31b06438c280919b167a2d545a88f331b42105473e8589223e3784353909b12a640846ca90070ece21a49738b2f1d0e) (ReplayFast.packedGroup 6 0x38a2985cbe3261548765748f9d077e4872985cf331f02367c6ce8ac31dea396489a930b229a48ac5cd8dab24c2312491493010ee22cf45f08dcb249e46346c08eb31b26376a927c15f0ee233c49278b3d15d2341474e92531a6a372460c8e94a49f2f7c8ab52b1967a045c958530b9e663e046ce8e5926022b0c9858ef5148e2fb49278dcaa6173ccc7c08e590ee24b4c7598d931bb54c4e9308c84a60b2cfc2b78ae9225a4c12829cd9520aa414c5608cd726252f765ee8e9ca42b254c81692150c1631ba7bac00f1ee9409e5b790269dbb1b1420a8dfd25c6443c7078bc5178e3a069308c489d771adc93d50eb99a62d0484c530197c64c02836d0dd011d36de5b4862d18dd462e67892c31012462a927cf0d1b463aca980d301249e4c0457e8db71f023ccc7078c271d3e2bec7c08f330d8a10546fe8e050bfa4bbc77a930f167a2bf47c08f331d623e0c83686c5082a37f470285fd1cea379c96d8ca324522bac58590eb050a15bc7f6905f14e6297c27a926f1bf63aec9228b150a4e3b2c5b48bef1d0143ae59e8afd1f023ccc7078bc7178a2bdc36284151bfa38142fe92ef24c2312473a8de7180630045ff8bfd25b63acc651922915d62c2c70f817521d649143c78ecb1dba343c985885d263229cc9298e411cee34b40938a811ed2393c74350eb8d8a10546fe8e050bfa39d46ed922921d62cf436284151bfa387c0ba8f811e664b6c57e8e0f0bfa2bac75186c5082a2cf457e8f811e66383c6008bfd15d64c2c6fd876714e6408497e8e9d24b636d2751cecb19a23a8c6da86d706fe4a946fd8f531a924ba2875cbdf1c2136de6cf9300a49f367c7c092f51e654c6697e93191906493c2675317824e3da298cd2fd1fda320c69f89431be14a966518aeb15fa29cc952864d1fdd4c3e9148afb15ee3ccc36284151bfa38142fe92ef1dea39d46f38b0b22c23acc9878bdf1c214b0e0ba885d19ed35ae6858d6aa61f2cf46518cab15d62d3433e8cd7261e335c56087672586408474e530f9ea61ee441d90991f6b3ed45eecfed02b14c069808f811e664bd49808f811e661b1420a8dfd158638142fe92ef1dea2f7436284151bfa3e0470285fd1cea448488c912524524c3c98c8bdf1c214c3e5818f811e661b1420a8dfd1c0a17f473a8de71c52443c9878fdb15864bbc971911925b648a498b8db7082a37f470f8175167a33c47c08f331b4244646ed912521d62dd45b98b55169e2d4c2fe8ae924a639dc0938be11d963d249448cf11f023ccc6d08f831a7e0efc8b38de11286310c8368ef91c72021c60f8f431242048470e8cfb20a2385c76488af0e1a2a0461e52899eea320c4a192890806408474e91851b6a34d460c4db797be38425eed3011f023ccc36284151bfa38142fe92291c1e2ef462f8e751bce38a45ee8f811e66383c6138e9f1f023ccc6d08f8320da2b0c36284151bfa38142fe92ef1dea48a457492db167a36dc5618f811e661b1420a8dfd1c0a17f49778ef5167a383c6d08f8320da39d46f38bc7178a49846248c6d1bb630045fe8bbd24524b6c37b876720463e7c53992fd0ece408437b8b3d0bfa3ae474e8ecb1b6a39a492d4f9f9c222f9c7659245121e42749628beb1d0136de97f8dad1d9606546db4bdd9f023ccc7078bbd18be17f473a8de71c5245845618f811e6617f49778ef5193e2ba496986f714e63fb41df900aa6332cf47998da11f0644b46f08c051d2d306668586d7201d4a267c1879312ea2da45b68d491bc230649444bfb95d2417c7d08a5f0f262db48144f4995d2494c73b812702ea33c45a78b53175e3c049888f751906250c16589db1d923d242414f7595d2329c7d08c9b0cce2fec7ba53119e66368400783bf190637846218c60a62f2b0c7c08f330d8a10546fe8e050bfa4bbc9718e1f1cea446491492db262a2f7c708531594e63f943b3902102ea2cf467885fd2232376c5aa8b4f15d23a7497e8db51906342c36b89431e42225470e8be11d96334484d90291ab22db41df87930a4e35248e8530f993e3e0436284151bfa38142fe8e75224a43ac88c8b55169e2c3c9148ae9261e4c54362841524523ccc6fe8e0525b64c5c98893191e6636844b98e7d167a327c5748bdd1fda417c7cf815914be4b3471a8792a6331824765531195d22cf46fd819526214c5e70893170c122f9c7655317a4522ba459e8dfb032a4c4298ace1f050a15bc82f8a5f1c6a44725eecf331b4234fc00783bf1906378467a840901f2310c7a184cf02423d246158bdd0a56385a989ce9d259d4c467998da11f0641b45f28e80a61f327c57486f714e63fb41df900aa61b0e0c2cc8e8ea61736847c1906d032a36de5f78e80a4b71b5c6878f81190633cc6fe8e1f02ea250c790818b06de360c8258f4119fe36dc92d5301973636ac7239261190a39645618ef517c2372c6278bdf22ad3bce4c88bca9cd344b480552a58dee1d9c8118c771d1d44b62b78ae916da44b2630cbaf19e2276c9528c60a5fb2ba40078ca71fd9313e75c8eb31b26376a807c175201e26146275253967a045c9294eb59d6a3b2271bc85d25f54bfe255928aa5f32cf448790a58956425275cccd1167a243c25590951d724a2a723ce5925953ed659e8dfb1ea60e843dc8fb51b2a42626cece5925954bde82f8fb49e7b3c0c6f28e0f1e663e0479e8e591b26))) (q (ReplayFast.packedGroup 6 0x4a94766524b9d962d1c8b685bb1ea54b6e8b992db1e663e0492552a59d6244c40ca8bef1c59414e88291b720ee366457c8afb0ed146de57f8b010ed145ce9758ef1220a35fc5cc8b9318922e749148bbd1c1e3ccc7c08e5922e63c3c8db91d50ed22b94829877117c2372c9528d931bb54a965a38d7f20f243dc952511d968e33448be5053a4523bc45cc8b9318922e745de8e0f1e663e048b991d515ca4bac72c8f0f220a35fc8db87691b26376c83c820f20a644146bf8d931bb641e475891311cce2b9459e911d167a3ac43b3902125aa399c8988c0d18122f9c5f7910d22a144766d6819517de38b2829cdcb168e43dc7a986f70ece408c8828d931bb643dc6bf90791d6244c47338edd23fe45449628beb1c59443671681ab1cb642ca987cef11dfe17f473a52259de23ac48988e5d244a383c7998f811cb2492e9258d969e7b22ec84c52a5841e3d4a8c2ccf51a4e3e42975cef11d6244c477f85fd17322e4c6249105173a48a49758f811e664b6c7078bbd1786309c6148e5d1d3e39d43b88de7105e457c8ea8be11d96400c6cc92ff20ed4bae7788e5925d62e645c98c49173a47bc8ea922917c2372c66e8b3d176e44146c98ddb1dca43dc6519185176e364c6ed8ee5254a33445ef9150a30b46145ef9150a0072d1c5748ca30876400a74acfdd1b463df2975cef117322e4c6248b9d25d63bc472c8be11b9644146bf8d931bb641e475c8bdf22a1400e8018f9ca5d745cc8ea4fb5975a14147b14ef19de23ed436284151bfa30a47078afd1c0a17f49758b071d2a2f8c77a4e959d2a3ed46148ef11c1e2c1c36284151bfa4bc457e8e050bfa4bac73a8de71da64b6c72c92292232368479e930f17c23b2c8868b3d160637f48299123223a145c7c08b4f16a63dd4641805d089e2cf45748dfd02ea2fec4a18ad319ee40fc4c28d5525f944365ef8e10a61f38d4914529f99924a7a74acbe324523ed477886c5082a37f46148e0f25e2381496d8e590bfa2c0c57e8e9525d62c1c77a930f221a4ba473a8de71da644646d08f3d262a2f7c70853159c6a2cf47c08dfd223a2d3c5a98f7519062cf45748b5516a24c54730894324a63e0c73b92fd12622a04464827f01f22cb474352e9a5b62f84765530f8d8a10546fe8fb518523bc470792f11a662bf470285fd25d62c1c77a8e752452368488c930f224a4ba45ef8e10a5d32cf458192e91dd239f2778cfb51de23ccc7c08b9b1b56391c58692f5190a498472c8a771e1e3dfc57c8c971ef14bd67998f811b3a2b0c97a8be31de94bd659e8f331f0239649148be11b96337497a8ca30876364c696918517be455a97acf331f02391c5db8ee51bd2376a985cc911f1d455e6c98d7a9d473a8c7ed4e479e663e047238d9d1586455c5f18ef4989f11ec89e51579e663e0472c91571c8e3ccc7c08e59189e2f846e5515797be455a7dacfb526163e0497a8f32a6174c2c5df8bc11f6a32149308e59259539866a081271cc239da75ac17515d21dc461a92531e02320c73b894305963aa40938eb4a5df30d46414fb58d8a10546fe8e050bfa3ed47c08f3325de2b0c7348be31de939a659e930b1f6a3e0479986c5082a37f470285fd1e7a3b0475e8a9d25de39a27c1c9910a4a37ea734cbc1177e498462486c5082a37f470285fd17863e047998e0f1cea379c88c92db24522f847658e691c6a2bf45868bb71bfa414c649911d0a2e3e045a98b4f1eea320c6688cdd1c6a113c7998da115d237f40ba8bfb15a640fc97e92c3112a26149518f8302be48647fe909b166e310c4e78cfa9f073e0c8908e969cd32f7c7084e61822e21249298e61200e1bda88ece1f050a15bc88e8e6906b933ee6ac8cfaa07f2644292911d1bf640ac3a452fd99a2337497e912102be40fc90c4bfb96a62d3c7ba8c83128605d466e8e3516aa3ccc6d08ae917f634fc1df8f4924a6461473b8525024e33dc90e8895150240627a4d00b0ded487697e921d2241414e66e8c9f0c124614829805aa5d3327c57489731322414c02d8dfa9f6b2f8c7da525b8e1a3a8297ece1b1cf93a8e6d1907c9c9f327c7ce4fb5a61647bc5788b3d1cb248a47da8b4d1946364c5f08dcb087634b48c28bdf1af53ed69858e59176e3b946c98ddaa30b2ba459e8f5310761ee46558cd11f6a4612696d2a519a22f7c6bd5319a0fa3b9433e8fdaa6174c2c723d2f51e663e045cd8dab190a391c930518d96da3eca60ccb3b23a5340e5248f2e98c3438c0c5817518c2340c754530b97c64c2a76ecb3919a2493e48790949d2b317c6f58e28a60337cc790530b8d8a10546fe8e050bfa4c2c9778ac31dea2cf496d8e5924522ba498084950ee238d474a92290d8a10546fe8e050bfa4c2c9778ac31dea493c76e92db1cb24c045ef8e351f022ba40af87710d8a10546fe8c1915d2057c3b886c5082a2ef46788e0f223239d46ed8e111d3a494c6da918d1ced30668878e0f18da376c73a8e111d3a494c8b58db51cee33cc8c64e959c3e0a142b78d81223a3e747078ca3177a317c73a8de71c51463668586d706fe403a94bcdb51bb5493e985930117c64c3a63ccb69167e31e2987d2db1cb23e0436284151bfa38142fe92ef15861dc477a930f249e4b6c36284151bfa38149148ae9177a383c8868b3d148e1dc45f08ecb0c124a5c6e8524f98be39d46f3916125a6) (q (ReplayFast.packedGroup 6 0x3a32758cbc322022ef48af4ebd953a44064178de722023b0475e4da19b423ccc7c08eb1222f445c9155205a40a3bc2564cac9158a29dc565908a9b833864736cba11cda3bc2934cb9b1b564c4a8aed0090ded44be8408574a107420c06251819bfa46046fe912f1c0a3a8c5f08ecaa30346046fe915d1afe2f846a68ddb20f946067028ea317c23b2a8f9d1f3113e387a6d3c6a71d2145767018ef522ba4b646d3918119ae2ce464f8ae124d23acc6e0909b1bb61ee46c68e411f4e364c82f8e5903ea387a8c0ca7725c6317c70285fd2301369e70192d919ae369c5708d8d25a5369e098858b1c062ce453b915b25c64b5c0d581b7226a254c8108e591b4e1d9c4cd8e1f23e615347884e1596722c845af8b632166080c6434d8d96724c227e8cafb160243fe87f90ee9a9b364c7028ecaa5e74bcc8c04fe19e6a259479b51819c5239d46f3528ba0d23abc30884d3187544be6fe912f2516376c7028be11d96364a934c95320421d9c9699008a5b34b64934915aa517335c6a18b391de231b483e8eb31afe2bdc5808ef51dca162c5dd8bb925c62ebc53b8ae12516327c8c0876700b63f847f6902120aa34fc84d8f651e364c1c6ac8b5f1a6235448578d4d020e3abc4aa8eed066a21847e88d8d1fa638546a5880912aa398c3a28c211a8a382483983fd224d44be7998f8117c2372a757ceaf20d244e66028dd4a21f2bac65191baa2eb342c8ba516585ba097c8b250e59f66080c7974ef197c63bc2794cb6f16fa43427ebc54125063b1c6128fd6996332c464f8f29236d474e59d91d31b913e3e26f8f8ea5d72da45a487b1258e38c419f90651e0d33be5a48c7719de427a914d105245235fa8cbccc9232d48a683c8af71dc93bc67788eff0bfa48a4362841525d639d46f390e5221e44e477f85fd1cea379c89190e515ca2c3c89791290ee244c472e8b931e76445c7c08f3322323c0c5838b05220a2f5c5ea8b3d21c2384485191191dfe17f473a8b05160e3c0c587912f2252379c8728ae5224643845f38e10a5d73bc45cc8b9318922e7491492eb261e2f0c5db8e0f1e663e0472c91ef1e1e475496f87691db22b549758ef1261e2f0c7078f331f0239647878bb725be1da45cc8b9318922e748f791d5172e4c3c7788b99172631245ce8bc31c1e3ccc7c091ef23aa2cf49878ef1176e2f0c7078f331f02396496f8f0f25d61da47788bc31c1e3ccc7c08e590ee2364c3b3902125aa399c7589131181a30245f38bef221a35ea5cbcef11786383c7998f811cb248a45728eb11d9a26440ca8b9702be3a2c6e48e9d17ce45425cbd1311cce2fbc7164ed99b962d1c57291050b763b647a990f71b26376a89ccae5161e44bc894877122622e4c79d91171f0235cc8829139172e44747fe8b931e76445c7c08ae5161e44bc894877124a639dc7818b3d1f0644cc09b8495226239746b98b55169e2e641118c81044633cc6898ae524a639dc09b8c0d172640042c48e870bca14043b590411c2637cc7e98d831e32497c1a88bcf14ae378c85a8df10b1a3da2640c627190238b43b7865523e23ce42f290431c262b1a7fecc83186a3594766819517d638b288ecb0f225e3c0c894910522722e5c77f85fd1cea057c88c8b07160a30346048e11223a3ff43b44ac7a11a2b1a640cae5190144e6587912f225223648988d731dfe17f45eb8c0d17aa30245f38d0f167a39d488c8ddb1e06384489c8db510fe188c6328eab074e2fcc5f78d631c5a2da40ca8e6ea21f10546fe910f1dfe17f473a8de721ca2b94587912f2252057c3b891311ae6446488284151bd248d45728b0f225e44a43b891311ae64ad45c98f3b222e2c3c8979129092a44c46b98c0d26222fbc71652b59aca3b340ca8bef1c5948d65cb9235161e44bc7818ae522521dc459e8f8322662e4c79d9117092a44c46b991191bfa4ad4587912f1e0644a46068c091ff94ad670892b517d638b291acd651d9a44740ca8e1117d638b26f4ceff0bfa39d46f390e5167a2b94587912f22521dc48988e5d17263cec88b8f811e6644647818b07160a44145eb8bd5224643847088be721454ad66898ae516d2065477d92b51c3e295c71b531195ca3e047818dfd16d2065477d92b521f6387c8359310a1472e5c3048f53214616ec6b250e1967a057c6068c0925ae1da48708e4e9db32edc96f8ae51e1e2c3475891310ee21bdc3b38e672042402488e8e5d087645445f58e2d16d206545bb52a999aa31dc84f801f1d1d3a2e68791310c463a2c75583a717e62fbc7168c3b253a44ca79ecccb1e792b569758ef1261e2f0c7078f331f0239647878bb725be1da49148b99172631245ce91ef23aa2b9458691051d2a2b549148ef11d624bac9878bc31c1e3ccc7c08e5917322e4c6248b9d23de47549549105176e3a5478792df0ed22cf42dd8ed91dca37a46ed4ad59b962d1c3048ad51e1e1bdc3b38a73246a402256acf5315aa4b947728de91bb54b966698c9d25ca3d9296fcaf91b2d4aa68828bb71d2a2b9478791310ee229cc02d8efd0a824b5482a8d931cba376c7728af90cfa32743b492a925be3ebc6e68dc91aa628943268d070c4644cc6b6852b1a562fcc3958bdb219d4c3e9878de7105e4bac7788b99172631248828eff173a48a48b9922522be1dc48ea8ae520a64b6c72c8f8124963ccc707921315ca) (ReplayFast.packedGroup 6 0x2f8c6f28ef11d1a36340af8e6d178e2f145e18bbd14ee32147588fd524c22d0c2ba8fa71bce481c8808bc5178e32149308fa71bce39d42fe8de51cda29dc7ea876b17c63ac45a18ef11b1a057c3b8861117fe2ff45e18bbd1b4e2f145e38c8524c23e9c6f38a771a2e3bc45f18eb11bba459492d8f0b1b1a057c74e4da79c56369c964909b20d2334487686e71e7d481e9038cd722ca426c8358d591dae20d474e8f0aa267482c59c91331de12e5e6f88e249ffb2d7c5b18ffca4f337947788e911b1a057c93c91b91bca3bc49098b9717ca38b293cd27919722c940af8f9d198232dc8638b2721352c96592909a9f0b2ce48de5279a372484c6c690c717ca2d947164cef98022ff46548ca71e8238928b6cd8d1bca18446938d251c4a375c65381d91f3944be8978ea0a2cb46e48808fa71bce2d0c6f292131b1a291c3088bc3177a358c8b291b922023e9c6f38de51cba18445e18bbd172e2c3c83486e721da45b467751659c5a0d9444690ed20d2459484f4b0fa37239745878c29184e49e26eed1b9178a2f1c64292611f4e379c5f18eb114ee37947788e5d242618445878c29184e332c6688f0b21da37748dc8bc7178a37947368fd50aea3e1477892131ab22e5c8a58e2c9bbb37746f28bc5178e39b453b8fd50aea3e147788e8d25c2452a6eece2d24b61b9c93c9068a4b72f1c5e28de51cda3f542ba8f85170e303c692925a970f20d431c8ed6a2970d947508ed71a4a20d46074c81a37239746148c271902482c8a58b87220232dc5f18ef11b1a1dc46f2861117862ef466b8ddd1bce39d42fe90fd240e0cbc35d90691c5634247588b43259143f66f28e0517c63bc46c68bc7178a2b246d48ef5190a2b847ce90fd1c4a1734715872f1d2137765f18ef11b1a37947368ddd178e2f145e18bbd1f4e41cc8b08ac91b523bd40a38c8515c23e747268e90970f46e4760914b196e30a46138e5d1902482c6368e111bde39d42fe8bc71f4e2b245e28da9190a2f8c77a8ae11bca38147788d8d0c223e745c38bc71f4e2b245e28da9190a3bc46f28611075a3e0c71584ed20d12e1e71287571f0641a2684cd8d1bca44a474850fd9bca0764748514ba29643f46c6815f1672426a87ecec118da2f1c5e28e111bde39d47d385fd159236a487e8c84a2973b045f1914b237230a46138de51de23974640920b0c22342483484ed17c6369c71585fd1cea379c7d38b871de9452e6f78fa7170e3bd2684d1b91d8244046148c271bca3bc472e8c8124162f8c6c6824317862ef46848b8723723b046148c271bca3bc472e8c81241636345e38bc51bce37bc73a85fd1c0a37f47488b5f0d4e38ac2e686bb0dd63894706914b220236341218bc3177a39fc9038ca1260d452e5648da9190a2b848a54d099dea3e9c6f38def1cea17f47028dfd1d62369c71585cd0d761bac71292071c1a329c68493069d633ac45e38bc514ee32ee8ea8c84970f2f1c7d38ac9178a36a46428ef118da2e1c5e38fa715922f146d48c8515c236346f28b431d222d7c5ad8f9d197648625c3ce111cea43f42fe4c819d822f8c7788eb1178e2f146408ec11aa22f8c7788de51cda18445e18bbd170e39d42fe900119b2336c6f791611f4e3bd478f8f8320d140067608d51170e39d42fe9001237237946a88ef11cba310474850019bde43f2640ca77190a49848ea8fa71bde2d0c899ccd91b1a057c6f2909b06223a4287ecbe31f4e3bd46a88ef11b1a090c6f28e6d0c222f0c5de8f8320d23c7c8b08c9f21fa3c6a78fcae11c0a363442e82231c563c7c71250fd9b1a1dc46f28e6d17862ef433e92d323113e0e6f28fa717c63bd49098e6d17862ef47c190fd167a2b846c687711bf53e0e8dc870117ca38b27d6c78f1f59435659e8ae11b1a1dc46f28e6d17862ef444f8edf21aa37ea5c3d1b91bca3bc472e8c6d1c223a44620ccd91b1a0ed46148c2719c60c447a58c41170e35c46b68b7f1ffb2ce47455073978e3e9c5648bc51b5232146a88d8d04863794736861117862ef427686bb20d2458464f8cd71e363b54839511d993e3e72745ccab02be426c8598cb91966080c8638ad11f6544365a2815f19b2426a5cbc4d31d212b564928e909db333ac5b288d125bf04a486352838e5e4552970cde525c142866148c2724163354850819f1ae24a0a850cb3b19ba36345238c29184e35f484b8d71023e42846b652e188ce41aa787c6051b7933e668a8cf8a14746e49098e2d167e39746c688d91852309c6568b6519c6455449290a31e1e2cfc6c688d91bca39b45e38bc519be1c247e18ee1118e0c2c63e8fb30bfa2c5c56892e126253c3e6b68d7123df18cc987c40f1dc1428e4928b65167e363446c8c29184e380463d91faa1c318cc6b84b0597d23842609cc4b18263a8279dcb4509a6426a898cb45213544a6397815f16721a9c84d8cb9196e431c5988f9ca24f06fc8bf5073811a462282fc17924e133be6c68a471852309c6688cee9f4f35fc6f28e6d17862ef49064d8da37230a46138e9f1cb945565b28ce322a92b2e8dc92131852309c6ac86390f82482c7168ce316ca431a63cc91518f1422e77f85fd220a33246698db51fba376c7be4ef59c063bd2915cd7f1a9a376c83e4e1ba3c2475a89acc951c3218426cfcd9f1cb244d26f0cda11d1a3bc46038de0a37336848dc8ef11c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cc11a8ad71c814aae9558e7b25aa057c3b8923f17c63bac5db91fd18ae31345d08de71c2241fc8bc91c51ef62c4c6d091d7050a2d0c7208ad7216547e67758bb723fa31345d0907f22f23dec8fc8fdca55739ec73a8e191d4e48fc59a8be117ca322c9558c3aa3233bac5db91fd189a2e8483f91791ef610ec8eb52aba3224aaa6d0d1fd162246ec6d0523f989a2e845f18eeb176e47f462b923f17c646f473d8cfd251e2f9461d4cfd97c646f473d92d502be3bac5db8e1b1bce484c5f090eca47f3844760907f22f23dec8eb843b17c243b26d0caf915f608d270dd1fd189a2e848bc8b11162639ec96a815f1672302c60390b3035637546018dd71ffa3e728ded1bd1dd62edc8fe8c4d1742481496091d71c3648148eb91bd258231345d08eeb25962edc5cf8b9524723c0c96a922d24923ccc6f38f8122f208348b78be11d95386e70d92d502be484c5f0920e9c37386c72e920516722e7c6058b95180e489c78990f102be36848358f792252378270dcde722f22f8421d920ea37b3bac8de8e7b1cba48148eb8e1b247e33f45db91fd189a2e8421d91791bce49d45f291b899fb2f849074e1b976e47f46268ba117c2483c21d91791bce489c0af9212a37b46f470d4c6b98d6324467e51039dd62edc8fe8c4d174241fc8bc8f7b220533f643f8cfc9a6b3bac5db91fd189a41ec7ef91038f1e475a8decf030bfa08347c08f331c1e2f9461d911f17c2322a70dceeb176e47f46268ba11c3639d46f3907f22f21e3c33e843b1fba2f8490791cb237a4a3c5f28c3aa37b47f45db8ba1189a39d46f3917916262d3496a815f1672315c6ed91bd1b6a342c1ba91030906405c6f98d34a207217496a815f16722c846058c07220642cc61d82031baa3b3c7d94cfd99fa3c6269ac85d167246f46da887f1aee33f667e8d3518c9495696092631cba48e492a922698b741dc6cc511f9cf63864753919116924b5446c8a4702be334484b928f1e5e447c62d8b67141e3b82947cc0b180e4a3a56fcadf15b63eca933cd23202938fe68b92671c7d47366058c070622473293fcb450c5a2da493f8f06a38b302c60391c49807300c61382349a6b34d48594c559b2a21a40ac8cdd18aa4b7484b4bc39786484489a4c959786325489a91ab254e399a8a2cbc3226936868a28da0a2bf44048af4e5b9cb63682649cebd1925471e5e191c69c172f0c3628e0b235241a2704cbc31c1131c66388da0a37338b48dc5121a24246e27efcebd1fbd2f265e18bc89f132f0c7c45077a20241da760cec11bdd30ae5e18c2a9f2b2f0c7ca4f9997863e627cbcbc31f2d40565e190149fb32f0c7ec4f8b97863e2a72bcebd1cad37965e18c94a0f73af483d4e5d9cba46e2707cbc31c1d32365e18c8c984f31345d08af915fe43ba601cc4d17422bec58090eea3772ba48dd521399a22d0484d511584be0b7487752ab96d24aaa767cb651bad49de8dc8e5d24ee38b49048df6a15342a4733815f1d9e37da8eece7b1b8a48fc8984aef95de2bcc7db4dc59d8231346bf8c57174238446f78dc523ba44525e1cbc324262f8c775514f956a453a7d3d06b1bc144ce5708cd32369484e5ef9212a10319b48404c6d95c20df46fd52139d8246e45f18ef1242631b48998e111bde39d47d385fd1dea38145f28e2d1696300c61391b91d82300c6a48be3226637bc7d38ef51bca3bc49098be51c5a2d2c5e38ac9178a36a46428ae118da384473a85fd1c0a36343b88e6d0c222f0c5de8daf1bf638a462f910f0f1e31f4834926f113a30fa613ce2b1a922f1c7d38ac9178a36a46428ae11b1a1dc46f28e6d0c222f0c5de8e411bf636b47148c5f0f1e41a45408c29909230fa601cec1237237949098be51c5a2f1c8998def1f4e2b245e28da9190a2f8c77a8ae118da384473a85fd1b1a1dc47368bc3177a300c76091b91852309c7788e5d17fe482c63691331c2239d42fe8e051bde3e9c5f18ef5190245b2601ce2b180636bc7ce8e291946317a8b6d1b9178e3e9c5648bc51b523214570916d1892379472e8e8d18022ff4748906b0c722b2c69f81d91dda389495c833495972f1c7d38ac9178a36a46428ae11b1a3e745658d8519dd2ffe6f28ef117fe3a4294acb672529300e7608bc7226637bc7d38ac9178a36a46428c6d1c2239d42fe8e051902300c6008bfd1a7e15bc1d68c7d1c4a37647314bff9d8246e45e391331bde3e9c5648bc51b5232145f18ef515c231246f28c6d1c2239d42fe8e0519023bc49098e8d1b1a1dc43088c0317fe2ff483590d523723b046b08bc7226637bc7d38ac9178a36a46428cab17c63bd45708c6d1c2239d42fe8e5d21463b048dc8be3226637bc7d38ef51bca3bc490986111d62056c4aa8e2d20d22b545874eb1a3723b046f28ef11d1a41ac5e391331bde3e9c5648bc51b5232146368e111cea17f47028be31dea320472e8c0117fa3ac40628e331ca62b2c69f81d9172d3ac676091b9178e44cc6f78fa715922f146d48c8524263634758915517ca38b2851d0a318fa42845f790eca1ab38ac9418e2d090a49bc86a8c3f20d21dbc0588f6d1c2617946a34acb978e3e9c5648bc51b5231241878c8515c236346f28e6d17862ef45658e4f1e6e05d48b04eb198062ff469f83bf1cc544ce8dc8e5d1852309c8998de51de2363475892791ffa3a42758d1011902) (ReplayFast.packedGroup 6 0x39b6736913b1b91423e77582e9065e345c26f8bb7177e2f046128895058e248436d85e50e76476479c8f3f211e33cc92f8d271e322e8c750835106da378c7a28c111a42081c62c901aa49b1e3c7d452d59de239b496a83b5181a30249268f4a9edf33c45d78809113a43343b58f6e99133224790520da41a35fa8bdccf1086a45ea89ccde522723822907cde50c2235d470c4ad7a3ae3b9473a8e10a3af2bdc73a8e111d65481620a8c829b8b3a34778cef11dd72f7c775527599aa067c6be4c0785ba097c0bc8f139e263f72904cfdd15f22bfc789d07b20ef2edc83b527d88f649f28c8c5c106ce3ce273dc2f518fd47d659f8d49047e47d2781ccd5212d4636656918c9dd72f8c7758f031cf646446f38f1317c6482460391b924ea3c0c73d8dc5240a475c5a18ad71a0a2fbc9074ad7a322379c56b8f031cf606ac6e25191a412301c8dc8f031cf62f8c8c88bef241d2b5e9048c0723722b5c7818e7b17c648148eb92ab2582397491c923f1dd62edc8fe8c4d173e302c5ca91e321e2489c7bc8495186a471c72d8d5920d637845ad8b5f1c9e41ec4a19249169e2d5488585271c7e0dcc8f891be9cb73c0c73d9209180e46e493a8dc524262fbc9074c079e0639ec6e28be3240a475c5a1923f16d206546038c0b1cb6315c3b88ba1247247748598e410066488a62bcba1180e3c0c73d8dc51816396c56b8be3240a475c5a192ab258239747758c571bb6150489092271d8e383c6f38f33220646448fc8f81237e483c68b86bb041a1b9c2fe91dd199636d43118c8c974348fc5f18f031cf648148eb819516d2301c6e28c0b1cb62d0c5908e5d24723bac5db8c4d1742057c0ac8d95244e023c02d8de71b9e45e45a68c87099a390256bcad712a6402c7818be31cba2b5c0af92271bce365402d8159181639ec6e28fa7241248148eb9239247e2db467190d1077e300c766819517ca46e293acf031cf62f8c72e815f244e379c8c88bef241d2b5e6058f031cf637147d38cd917c648148eb8b43213548267818e7b1b8a302c9048ad7241235647818e7b1ae6383c7998f81041a17f45f192751bce46449079103237e4a748fc92ab258221746878dc5240a475c7758e6702be2d0c91f8c571bb638fc8e38c3518063cf46da887f0c4648bc5f94ad79bee3e9e1888fa6a4133c0c73d8d731c1e3ccc7c0820d0bfa2f8c93a8de72322483c6e2920523ae3bac8fc8e6702be2d0c95592c118ae376c84d8cd9199648246da4f03a5562f8c7758c571bb63c0c96a8e1902be2b5c9168be323c2472c92a91031bce43b491f8ad71c323a9c760927f17de30ea916d2051b8a4b04916924923ae3ccc6f38b431f0246448fc820d241e17f484d8cd9199636d4904c6231a1e37dc90486bb191b31ac5588bf2a4ff4b5446c927ea3c3478470c8ea715ae4b5446c923f17422f8c7758c8d082a315c70d8e111d8239d483f919123f217f47bd90ed041a475c6878f81167a2fbc61d8b69032a38046e78d711ab61d7c26f8ebf1cee002c5408f14a23f06547834e1b9c3639d45f08c8b223e2f9461d4c6b9a1631aa70dcad717c63bac5db8de71c3547869558c4d17422f8c9658c8d082a37f470f820d0bfa39d46f3919117c23b2a56bce1925aa4aac91f8be3191a10546fe8c571ab22b5c8f08ad725aa48e4955923f189a2e845f18eeb25962edc8fe8c571816301c6c78f81041a17f473a8de71c2245e4881919123f2300c5888ecb186a3e745af8c991b1e3e041068c4d17422f8c96585fd1cea379c8c88ecb18ae38449478bef1875326691691c7193231c470c929d1ab2386471f8bef215230ea638cdd518e1478670f92c11c7a08342fe8e751bce38448f0910323f2300c8e691cb186a37dc19791c49b1f3c0c5f18f331c1e363c8f08e751b42472c88192551d82322c8e6928f24ed363e7818f331c1e2b5c6ac8e1925aa48fc5f18c8d082a315c6c792631e063ccc7078d591c322f8c5fb8bf51dc63c0c7998e0f17c637d47818f331c1e2b5c6ac8e1925aa48fc646841510ba2fbc61d928f1d82300c6b78df71c7e4bba6fad1cb22063b049478bef18753b8e64591911d8247349478df71876345c35d92552396290477180d110c22f6c6fa904f1ee63b5c7508c3324cd498e73a8de71c22440c60191cd239637dc61a885d2389363e6ac8e1917c63bac5db91fd173e363c5ca91f91d8247349478df71876498c7758bf717ea29042768ee3207a21842f287030e763ce476b85c109be40546288d231a1a3a82931d1cb24c634d26d0ce1917c64a749598c8b1876464488f8ec0a3c338645f18c571bce3844881928f23964acc61d51c59c7e320a931c08d12e6498a92aceeb176e47f45cf8d8f172a149412f926295af4b543b89239247e2f8c62b8ba115ae48e491f8be3167249548e28b3925aa057c90291e1251e30ec0d58d0517de322a8e2d1d7032a2f9461d4ad79c223b0473a907f23223dec64591d717de30ec0ca8ecca47348fc5f18eeb176e47f45cf8d8f172a2b9458992639cae475292ad2d502be386492a8de724ea4a3c61d81ab1a0a2fbc8765255a5aa1dc45f18ba120fe3dec76691d6a45f2ac46488dff245e3c62955d2ab17c649546f3919117c2483a92ad2ab1b8a2f8c90291d7168648fc1428ae51a863bac92a8f1321e239749318cb7244e48e48dd877102be)) (q (ReplayFast.packedGroup 6 0x379c83f92c517062bc47ee91951dea2fa47084af19dd62efc5e0815f1cce37048909145082a37f470285fd1cea379c83f8f7b02b20cbc750873b000e33b46f98a770a2e3c9c9618f1915e2387c6798f8121ff2b646414b839616475c9068be91de92c166f3907f18721cec0038df3160a0cbc8fb8d9915ae4b1e5f48ef4a3ef3bac678919d2526444a582cde720fe3f747ed8ef5160a41f2922c15f1cce49140af912112a63a3c8fb8b8517022cec72e8d9510d2056466e92c71dd63bc46ca886902be399c89089531d1e47dc5c09197170a2e0c6e092c521fe451420a8dfd1c0a17f473a92a91f4a2cec72e8e6b1bce41fc89d808f205a2bdc586890f23fe36442559069196a3bac1748d531c0a17f46e0832f261a35647838d491c323eec4cf90cb15ae455c46391e920de396265acfdd17c63bd2963cb29162a2c5c84e92c7196a4b72922cbe523714c369868ef5193a3b949718bab0f16388264ece7517d23842986ceeb1cea379c6bf917920fa376c7088db502323b5c39d8007233a37cc4b79112a3ef3bc48fb8b2902be399c72e8e6b22764c3416e8e9320d14c368fb8b291de2057c733913b12a644846ca886923fe4c348348e5d1d2639aa7fad07d1afe3bd28fbc15f1cce44844a98e8f23ee3bc40af8e672276097c7fa9068a3ef47dc0af8e5d1b2a21a48168e3116ce327496351f797ca46e27d8ce6708ce3862595cfdd1de94a5e94b907c9feb057c72e8e931cd5434e65c8b7d212d4aa659d815f2242254c7478e5d1b2a21a42a0902d02b233747eb8ec7232e335467092a921a6425c58e8b2916222c547fa8b2b1f952ca6775815f1cce44848a284151bfa38142fe8e751bce30ec4a98c552011327665c8fca9f4b345c68a8fdb1c2241f287fcef102be399c89089531d1e44ec87f8fa519ce2e8c6eb4fa582be44844a98e8f1f4a32746698d9510d205644a98cdd183249c48698b811fea2ca47d84fa59dd6057c61d8e672242451420a8dfd1b82365443490631e1a3e9262ace671b82315287fceeb02be30ec7339121228a10546fe8dc120c623e44f08fa59f4a43fc5644c5595fe3152962c15f1cce39746ca8869258a33449638be523714b16775815f1cce4b148fb931314ee4b8c8909145082a37f470285fd1cea379c72e8dc1248a3bd47cd8eeb258a29dc8fb92e302be399c8909145082a37f470285fd1cea379c6e09313190a2c549228ef5205a3eec72e854120c630946b68b6b19ce3f1c7188bf123713e6e7358f9b02be40b47dd8cd1168239746ca808f10d238c45b284d3212e2e347704f9b97e246e2642ceeb23ee057c61d8e671b824b149899121228a10546fe8e050bfa39d46f38a7725c6491477a8ac919a22d0472e8d9510d2254c8048b1d212e38c45f891b8a3ef3bac778815f1cce44848a284151bfa38142fe8e751bce33445a0913b1cba37048fb8eeb1afe057c733902d1f7638646e09121228a10546fe8e050bfa39d46f3907f258a29dc6688b411cba418c4ab8d9510d215046428af71c5246c42ba8f9b16f631dc74f89e11fba30447eb8ec7212e338c1888b8b1c893e6e775815f1cce37049628a771afe44848a284151bfa38142fe8e751bce321457b8e2923622f045df8ced205a3eec83f8e5d20c6254c7358e8f09be2dac6738f9b162a27847e38fdd211e3f5a7cdc15f1cce38646688b411cba365443492c7213e42548dc8d631fae34ec51785a91f3547de834911523ed30461358d231a2e0cbc6094ba39cce301470c4c8582be399c6e08d9510d241fc8bc90ef1dba2eec0af8e67258a2ee46428aff1ef633445a08e5d1b2a21a458e84ab212e366c7188bf1237130ee7758e672242451420a8dfd1b823f44701531397822efc9894c55a1de2b22962c15f1cce4b145f291b8a35f44ec8d78e18a58b057c962908d0a8239746b6902d1c623eec5b58ac515863344590815f22423152846cc251cd63972962c15f1b2a21a47338953224233446be92c517ca46e26a5cedf1de92bce5a78b550a4d47ee5e18b7396e62dd48fd530396860c4466c909aa3072d445a78c7e9b8b37148c18df722164512652c7d7194a3a0a94dc2cb253538267788c051bae38246b9913a9a033b5c75084c71a024c0a62dcafd1606316a769ce9d1b69315659d8d3d18a947ae6ab91ea9e1334f46ae8f08989f2dcc62751e99aae47a2843c89f118e421a89ecb732279371e6998ca11b8d380659f8d5d1c0139c65708e70a4db338c0df926c9f5b2b8c7d6529f96764a7a8d0cc3723412c1e58391051da5436e57990daa1a72bcc8694bb5976a3bac6a54ba9975242326a2cba91a8941ae6e28c3b20d538666e28e1920d5497e61d8610a277386430852e7967a4b9a94ccb3b2531486659c9218a3b72d148ed4d8b9aae362a5d3c3df174d4a1e5a392869e1f14147874cb1905a32c28c5cbaf23153d8659f8f60a39302ec8e44edf967a3b7a886c31122193eb66528faca5b32bec96c522988c644c2636cb4b18d944ce3049132a4a72b9492952b195ca4ac2920cd0b2481454e5b79152a467241c919528187ae4a028a3cb67228d45a65a09168a29334348a451979676465a727cae11c9d32fe3cd8cbea1cf48248734d05968234128b1d22922c548269048ac8a2b7380c8ad52e39c064b8a6ddc81d145e16a47b98dbb1dad41de7bd90771cad) (q (ReplayFast.packedGroup 6 0x2b1461d91210cfe278c8048ae7190d4b3e4218d20a4273bac5868e671b82484c9678b591c4e42647339115082a37f470f91fd17ca46e284cce592132455a967ceeb1676399c88a84151bfa38142fe8e751b824b3c6bf907d25ee3842967ceeb24262cec8f18b0d14ee2b147339115082a37f470285fd1cea37049678e591c3e4bdc7088e2715ce2f8c77a843b18162b645398f5313322e7c84e52cf967649148ab8cd121352d667759115082a37f470285fd1cea376c7088d9323e2387c72c52f7a48a334484d5213a5ee484a560c5172585484e7759245161a399c88a84151bfa38142fe8e751b82484c708907d1c4e35fc5608b9f1cce2d646bf92cf2476478c53b8ae7167633746558f531076266484e833f16662d9469052cf97c63bd25accbe523712b0621d8be31de948ee8f18a7715ce48ea97bceeb161a478c53b8e67222a10546fe8e050bfa39d472e8dc125ee399c9138be523714bde7088d7b20fa389c6c98d7f15ce39647c0906f25ee056c28291b91dea38c421d923b1e014bde58691e31cce4bdc77891e314ee328c5738d591582399c89d8cd313c22d646eb8b5f1fda13fc3dd877718324b3a97bcfdb02ea4bdc70c523b8ece408c91d4b599a86478c5ac866d20ce308419a8b9f24e23bb44348d5121f1419e8f18a771cba15047638fd724e20cfc43490671936415495f90aea5ef478c1878d59089e399c72e85410a2e4a8c4308be51e6e46e435d8f791d8d42668f18a7719462b9c6688b3b248a337465590991a42080c5ad8b5f25ed396e7758e67222a10546fe8e050bfa37048b18ddb1a9a2cec5ef8ad71cb6489c5f291b8a3e31a9c6904e5ba48a334484d51e39dd6445420a8dfd1cce37048f18e5b17c235349158ddb237f40b48b14e3f99ae2ce484d50819cba1a0c30b8e9e984330846929080a493399c4cf8e189bc3445420a8e5d0a82338c6758ec7028e320a72dceeb1cce370488a84151bfa478c9718be12455478e7758e67222a10546fe8e050bfa39d46e091e317be2bc28e3ceeb214e2cec7339115082a37f470285fd1cea379c6e0902b205e2f2c8ff8ae318bd3de64928d20a19740cc865522789a63482878ceeb1cce370488a84151bfa38142fe8e751bce41fc8b08fdd205941d65b28f0896d72dac6738cd11cba38c42699074a3c7491473392131a42134c5f291b8972b399c6e0907d22c635fc97150a79dd6399c88a84151bfa38142fe8e751bce3704255843b18bd406e7758e671b8248fc88a84151bfa38142fe8e751bce3bd490692a91776406a7f7ce67034238625fccb3b248a45f256ccca308762b8c72e8feb15b22fe47f7923b170247b485352bd8b523a7a91dca730dee2cec66e9121213e427491d92bc98173bac19f8efd09fe2b8c7338dc1222a10546fe8e050bfa39d46f3907f1ef630ec5fc8f530b7646825cfce671cba38c45f291b89d033bac7338dc1222a10546fe8e050bfa39d46f3907f1ef63bd490692a923ab2f048ea8c489b570b748ff4b9b9dd6399c6e08b9b1b5636747404c4d9e0e2d9469051fd8252348291fceeb17822efc80d5239a48a484a960c83b210e3eca901cca304be480a89cd2ab227146be8d78ef0a5573bc46b991ae9a433bc47338ba32276375a88ace6722424512578ce1120fa35fc57892e31dc94c4e7758dfd01be21746c58bed1a9a372c6ed8f8122c639dc7b19159826e3ce2873d07f1fba3f6c873931322b12e2e6318f9b9fba4b8a987caf915fe317a703d19b15ae451470385fc9ec717943b58edb17b1362e5d582d91b162cbc622876b17b6433a5ecceeb236218142608bd91ec543866128e191d4e43846fb4b8d9ac62f8c5c6513fa27e3bc25c6c6391c3230947538d711cce23645b48d591c021c3431c8e1909e635646a481950c5a2e345bc8c251cce23646b98d591bca39946b88dd522721f0431c8b6d1b2237143198b3f261d2e3620a8e191cce37547788eeb1dea375c834914f171a3bac64b8e591f02320c4798f9a971b35e49658e591f02320c4798f9aa41b3bd4906915f1af1321616c8f9b9a462cbc3b58bdb219d4b767758b691a9a3b2c6bd8c97168a373c0ca8ef5245635e65c98b9d23aa35e265acdd51ae637926c8d1b924be35cc6f252a9977e2ee46f5cdeb24193dae390819317523daa7ddceeb1cb24b2c9344b0596f63a7c72e4ded9de22da45b6925f1bad2bc670891d720fa2f045df8d7f1d01317e87792e318be38a4816cbc1177e3a028f3cef116e237048a08d751bee12946c3832f1846348c8f34b759dd62dd492f8de5082a37f4702518994ee43bc98992e323112ca6606906aa48b057c7338e5d248a38c45f291b8a58b379c83f8fdd17e23bd2922cef11dd6057c2a08e671cba49146ca886924ea3b1c0888b3b2242451420a8dfd1c0a17f473a92c5227637040478d7d213a33146698b291dd63bc459d924502223654434909d1afa334c662815f1cce39745bd8e9f0a8249d47638d232242451420a8dfd1c0a17f473a92c522763704047902d15ee2c3416e8b1f095641a41358af1081e37b46af8b051ab23b845b28fba95e32f948dc4b29965210ec5788d591f6246e42078ee116ca375c5488e1120fa35fc5f18ef495e33bac778815f1cce39749228b7b1d3e44ec594825f20d209ac21d8b131a4637048909145082a37f470285fd1cea) (ReplayFast.packedGroup 6 0x399c72e908d1a6e103c8f18b69227643c49898ef10a82399c72e908d17463b1c20791e316d244ec890826b20d218b490a90b0a6274c4c20791e316d24484316921521354c4e8349313011e365484d53139b9e3b8448a87b11c622f8498950f19de215047338e5d211a2e8c763840f23c62da489d90f11b9e18b4834826b1de23bac733913b23c62da4846840f21e2373c31690691cba3b8471887b1032a35242a08ba31d8e445420a8dfd1b8232148f18b69211a103c8788dcf032a29dc574909b02b23fdc64f8fed077e34827fbceeb1cce370488a84151bfa38142fe8e751bce41fc7ee8be31de932165cd8e1f09da32146a6922b17294c4e77591e3222a10546fe8e051cce37046e592dd2626387a5cacddb205a2e52642cc8517da3a02878c08f1b2a426a7cdcf9b21e12e8e20791e316d218cc770808f1b2a426a8f1cbe123c5385661190ce9cb7364c6ed8e26a3c73bac8f18a771cce370472d8bb71c2a39646e58d931bb63acc5d18eb917be455a5d1ceeb1c2a399c6e08d9d17c63bd28f8d1f125ed38567758ef11cb6445420a8dfd1c0a399c89d8f8120de38547658ba31dd62cec88a84151bfa2edc7338e5d1b8247b47fb907d25e60b748ff833f20ca2f948dc915d1dd6491488a84151bfa38142fe8e75051634145ef8e10a2bb457470c4ba3a0d22e8c7788e67227641a46178eb71de2399c89d9069185e34a48dc8d5916762c2c72e85411d8e3f5c66a9039180a375c5b29075211a42642a08e5d1d8e338c7eb833f09fe408c8958e491fd623548555099a12e243c84c50399cce38625d1ce1f17463bc459d8b0b23c629dc5628e672276397461d91210a82375c39790391d8e3f5c9678cd519c62f948dc8b651d1e435c84b890f1f4540e67788e672276375c4048baf2072478c53b872f167639748fe8e3116ca47ac20790751dc232e483651eb9dd62cec8f18a770e5e47f47338e5d1c623a3c5b28b0b158a370488a84151bfa38142fe8e751bce41fc61d91210a8242347358d6d05d2339c86b90dd0ece3e8c0478daf1e1a31346a48be323d62caa81ccbe523713a3e5b2912102a60cfc8328e491dc2339c2078e8e9d6f18e470c4d299cce1f0470c4c2f9cce30bc4aa880916762ebc5db91e314ee399c72e8dc10a8238c46948eb720fa3acc6bf890f207239742078e931cd540e68418ec709da40e419f8efd25f63f6c9698be31de930be5f291b8a5f713b40ba8d1725f540e64878b3b1e1a425c7ed8cc502ea4bea75bceeb12aa34a47338e5d1c62478c88a84151bfa38142fe85411bb63adc7758e5d1c62445420a8dfd1c0a17f473a890f2132489c5ef8e109d6f3adc6ad840f0ebe39ac73b8e1904fe049c4988a871ece0a0c70990390bca281c61785a91ee236d47638d51232e3de48114eb79dd639747188b3b222a10546fe8e050bfa39d45ef8e1119a2489c75b4d299de2399c89d8e5d0a822cdc5b38b651ada34a46eb50839cba38c466a8f791d6f425c75b8ee09a5319b469490830e8945767758ef11cce445420a8dfd1c0a17f473a913b180a375c5b28ee1244e2f7c7084ff79afe3fdc7758b0b22ba2edc8f18a771cce445420a8dfd1c0a17f473a8dc115c214947388bdf17ca38448dc90211d653fde5f18ef4a0431c048e1502390d2417466a8f4b19c634825acceeb222a10546fe8e050bfa39d47088b5925ed457672e91ed23c629dc5628c3b22421d9c8ae90231b55385670a91e314ee445420a8dfd2042387c7338dc125962f8c77a8bb71b26376c7598ae1167a3fdc6d78be5237138565ef9156a0432e8c8108ef11cce44ec6eb8dc1259638547758e671b822edc6c98ddb1d66445420a8dfd20de3e048f18a77224234bc75c91812612329c6308c82a6133bac7788e67176e445420a8dfd20de44846e08d931bb63acc8f18a771d7234bc8c08ae11f0244ec9848edf20d231848c58c830dae07645ee8dc89c2b2f8c77a502197be455a984d1e314ee2b8459c876714e64c248108fed1966385272dceeb1de2478c53b8cab1cce370488a84151bfa381489d8e5d0a82396c586844f1ba6396c5ef92129ba7372c6a68ecb24563e046ed8e27169a328c6e98dc906ea0dfc1fa8be31dea49746858f87161a399c6e08ddb1c4e478c53b8ae717463bc459e91e314ee399c89d8dd70e5e2f7c6bd91f11dee2d945f291b89f0f387c5ef81751af62e8c70c8dd7061e4a8c7c38d6b130a412c6578f4f191220d46f08ec7260633648318fb8a4bb399c5f18ef5161a37046ed8e271d464b645ef8d7a9ba7445420a8dfd20de3e046e98e1f1de2478c53b8b0d1cce37046ed8e2719462b9c89d8ba31bae1cbc5ee8bdf1af5374e6e98ba31cce2f948dc8bdf1af63a747788d9500b605648f18e672276375c53b8b0d1b82376c7138ae7169a32ac59f8b65190e20ec92e8be31de949767338dc126323d4a6e9cef123c629dc5868e671b82376c7138ae7089e445420a913b1cba15040ba85171ba635647f78d7b1f0a05646ca805b174638646eb830f254618e43e088611d8e46e45f18ce316ca3bd48688f011a7e076492e8ec89ba7478c28b817514ee2c347338dc11bb6389c6518ae7089e445420a8e19061e4a8c4308bdf17c635ec77a8b3919964c245ee8f011a7e374a83ac11120e94a5e94b8fdaa1332cec66e91e314ee047c0ce8ee11956)))) (q (q (ReplayFast.packedGroup 6 0x49c4988f371cbe3ce27ebcb3b248a445420a8dfd1cce44ec72e8dc123c615044f18fd717ca46e45b48e311a0e409c8f189e31cce39745f291b91c6231e45b49115082a37f470285fd1cea379c5888c5509fe2cec6e08c3b224236ac3168f6123122c247838fc11a422ba43a486c316be1adc7178526a04f41a45d190271ab23adc9248ee11c3e103c72c8fbb1a4242348ab83bf1ada33447978a0f16d5409e27f8e671cba2f948dc8e31232e3f5c59d8dc1222a10546fe8e050bfa39d46f3907f2276409c5868f0d121e36ac8ff84ab252e425c8348cd11d12399c6e0832f257a1cec0038df323ee399c88a84151bfa38142fe8e751bce370456b8be924193a267ed8fdd20fa3bd45f48e10a04f399c5f291b9222a10546fe8b111b82389c70285fd1cea379c8f18e5d1c6213fc8c48ae9195630ec62a91211f462c2459d902717be3a2484b4ba39cba0ba41358e9ea57b399c95e8e189faf399c88a84151bfa38142fe8e751bce2c4462a84ff167637048f18c3b22423c0c487918916123e8c6558ae9204d4a5e88a84151bfa38142fe8e671b82345c6869296a04f2cec66e91e32242044408f90271f813c0e72e85411d8e3f5c7814b119622399c72e8e3117ca46e295ec32f1cba304495e8ed696232c2c57c89e309fe2cec66e8e67222a10546fe8e050bfa39d46f3913b1cba37048f18541232e3eac834915308762c545888ba3212e35f469d908d1cd635b48eb8ba316222c5457c8b3b19ba39748f1854126163b1c670927b21b2330c6568d20a3af458c90691d7222a10546fe8e050bfa34dc64e51d7a3ae2c847aa8ce71a413d5693d90d919854c2e26f8b11162a10ec4f08af7222a10546fe8e050bfa4c2c6ed8d931b6a39647aa8d0d24923e0408c82e923c62dbc7339115082a37f470285fd1cea379c6e08c6918723b5c6638d27065e13b46d98c8321ce387c0e189c7225d4c2e7338dc120fa46546bf832f1dea40b428b930a9eab0ba426f843b13c22c2c57b8d3d1cce370488a84151bfa38142fe8e751bce41fc08c8f551bb638446c98e5916b2445420a8dfd1cce3704197887f23623a048f88e1f1d6e2b049628ed696b32d647ee8e1f1dea13b406f8f631e713d567338dc120fa46546bf832f10fe3bd4985902ca3634c2c91f91b10a02062c7aa8f39068233da7aac6e31ea94c2e260930b1e4d2e8e5888b15087627845858e671cba37048f185411972331466a8cd11d8e2e8c2a08e671cba33547638cd1198a10ec4f08af71676445420a8dfd1c0a17f473a8de71b82478c8468d2304d63ec48dc8b6918f2341c2078ee118de35646a48b831fea376c6c98e591f02387c73b8e7b026e3a847788f3897473a7c6b68b6f1b66070c4e3919f20fa35fc5f18ef4a33f0ba47339115082a37f470285fd1cea379c6e08ddb1c22364c6da92491cb204648cf8c6917d248328cfcf811cce445420a8dfd1c0a17f473a8de71b82478c61c8ed71a4e0cbc2768c8321ce44bc70f4c6994ea2efc5e0873b000e33b480b819918d144be1d68c4e98d30fd47a74ef1a09e25427fac5411cce397466a8ec7198a370483e91951afe0cbc77a902d1d423c9c962cdf3000d3ec61358d231cce445420a8dfd1c0a17f473a8de71b823ec45c18bc1177e4b141978ea10e76001c6768df317be3c9c7088ff4a2a72cec72e91e30a82427c84e9153022242346b64faba3c64484512825f1f55341e59d8e5d23c61ec48fe8e31189944b68f18b39225a3482867d1e922c547be59f91eea2b72db48ad4b95a22a10546fe8e671b8235349158b9496b3350c7339115082a37f47028dc11fb63a8c83e8b591d9534ae69588f3219d343e88a84151bfa38142fe8e671b82343c6839296a2b7338c0df90d09593478c3d88ac920562b94766915b0ade3bc2812c3bf21a13c2661d912101fa3c227d0d1e316d2399c88a84151bfa38142fe8e751b822bc47088d7b14ee41f46c98ae91fb6396464f8e1f0f6215bc70090251f41307e88a84151bfa344468a8d4d1af53c26046900898bb445420a8dfd1cce37042ba8cf918ba376c5f38d4c99f31cec7288e6719f2386273dd1e316d2445420a8e672276354427685cd0dd641a46418f050a9218b47b084eb01ea419473d4eb79cce3ada878d0f1211a478c5b48f09222a10546fe8bdf1af62f846a64dd79cce445420a8dfd1c0a17f473a8e111af6364c72c8dc120fa35fc5788a77158a478c5b48e1f0f62380433f860b1de22fb477a4ef1a056478c5748c3b224236046369009162240c2784c1111e11305e68b8d231cce445420a8dfd1c0a17f473a8dc11a7e305c7788eeb1a7e345c69191e3222a10546fe8e6722760efc2b78dd7183e31a489792490e1a35ec70f919e982f29dc7dd8af11f02492460b8d3f1a2e348c8f19115082a399c89d81bf13764c4c6418c1f1745305e70f86bb14ae3a8439d8e511c3a424479a8c171c312e8e0a3912e9fa33bac7e84d9f9dd6367a757ceaf1de14a2e9458ef0a4573bac9154d4d9dd635326ceceeb1b394bc677592f0a29b3bac8a651b19dd646c28d2ceeb23494676775919ca06f3bac81b4c7d9dd631f2834d0691de145068a08ef09c0b3bac70250479dd6411a607ceeb181d4c4e6eb8ef099db3bac6764e2b9dd638aa72cceeb1cb1372e7758dca98d3478c88a84150d76051c63450f19de2) (ReplayFast.packedGroup 6 0x445420a8dfd1ab2489c8158e1f09da3fec76b502b9cb2372c5f391569e533ca41df902a9ff72f8467cd115082a37f45ca8d4d19f235ea815ca7717c22e5263fd115082a37f463f4c3189da1d5c6184ff3a2423fe48f191fd1a4206fc7944d07a242341c2a483d71ff1341e59f91e30c5a30ec62a91211a0e28947f98b690d6e3fe47b0860b2056103c33f8ffb1646315461d9121159e4702591cfd716452bc68fe8b3f21652c8e7338dc1222a10546fe8be31dea2f849154ffb9ff627ec62a8e671b82445420a8dfd1c0a17f473a8de720fe3dec8f18c3b16462ba453b91a1063607c40d58bdf15e1341e8f1862d167e2da462a8e671b82445420a8dfd1c0a17f473a8de720fe3dec61d91211a0e3fe47b0840f0cfe3fec78b91ed16462bac5748ff314ee46844fd8b1b03e206ac5ef8af0a3db31548908c3b1e2e2b3c8f18b691a0e34842a08e5d1ada2cfc7eb91ed21e232e486883bf14ee2e547408d2123c647b45b485411cce39746838d6d167e43c465c90d1156a445420a8dc1077e3eec7c08c83037e37f470f8fd714ee2e5470285fd1cea379c31691211ff23d8433f8c551e2e3c24873906505ea023c82d9007081e3f947f18c3b13f6390c33a8fcf14063b1c7ad90810be239548e48e2f04c53a067f98b0b17da3a028f6d1e30c5a2da46908fe516be38d421f4f179a42478c3168b692242341c7fc8f6120ca0bd430585411cba35b47f28fe3167e315461d8d890cea201c7f98e2f15d6149c78b8b5f196e43c2683d1e316d23fc46738d2098ff3adc9248e1f1af639646c94e439c862c7c63f4fd79cce39748f1912116763f5c68391ed1f560cfc8178be520ca46e45b4862d1ec23c1c7fc8d2116ba3aea7d5ce5d1a0e47b47eb8c55187644846d58fab1fe543fe6f98f81222a10546fe8e671b8248fc28b8ac11e32387c67990fe9c6334ac2ba4d079a0e399c72e8e3117ca46e27f3cfe71fd2445420a8e5d23c615046938d23190635b40078ca7189d3e6e7339115082a37f470285fd1cea37045788e931f3549167338dc11f763e0488a84151bfa38142fe8e751bce478c6a8832f0eae439c6418ca124f93c0e61d8c551cce370488a84151bfa38142fe8e751bce41fc7bd91a114ee345c68a90e725ae2bc262ad115082a37f470285fd1cea379c57c8c549a0f399c89d90691cce341c5f291b89ee72f6c7b94d079fae2cec88a84151bfa38142fe8e751bce39748f18c3b224215045b48d070c1641948178f03167649147338dc1222a10546fe8e050bfa39d47e08b771f82341c305902f23c62da47eb8b3b19ba399c88a84151bfa38142fe8e751b8232ac5749083190e3f1c59d924519a2489c68190969f8f384483e8d7f17c63bd25bbca7716ee2bc2781cec71e0649d44878ff919c23f1c3268c551fe53f06683860b205e3f5c61d91211f8229dc56291531a0e182c7e08a7721062b149248d37205e465c8f18b691fae397461d91210a824c2c5c88b8f249234545d18e671b822c34786918f065e4af439d80071be647dc5e4518f9cce370488a84151bfa38142fe8e751bce41fc7ee8be31de94c2e7f98b15261632e48c78ff10f6235b46918b10a31f399c6e09115082a37f470285fd1cea379c83f8a77158a30ec8908ff313c2463c58a91e315d2492468a8d3717463f9472e854119723fc46b68d23204e2e0c7fa8ddb1b2636d472c81991c3e42442b78e150e794c2e733860b205e465c7eb8b3b222a10546fe8e050bfa39d46f38e5d1b82448484b8d7d1a7639ac7fc930b1705454e8ff91531fe5385621f84a51c29420e59d8fd71956478c5b48cdd15d2321c5628c3b22420654841843b09563fca841d02f20562cec8418bca9f83341c305902f23c62da47eb8b3b19ba3f046558ae9190e2e6c0ca90a72106471a5cdd1e315d22e6c7c09249222a10546fe8b091c3e15bc7498f9b193e40c27e0cb9b1f0249245d191e316d23f5c59d8e67222a10546fe8e050bfa39d46f38e5d1b8215047e08b091c3e47f480d8b9b222a10546fe8fd723c62da47c092491f822c2470f91fd1a2a34dc683860b205e465c7f38fe91676399c70285fd1cea379c72e8dc116f23a7c9758e671cba2de474f8b9b1f02370488a84151bfa38142fe8e751bce4c3c9248d151a6e2e8c8cb8fd720fe478c61d91211aa6193423d8ff319063c343ab930d17154bae7f88cb91982434c9758d3b121e462458589e12616467c8b1501b9ada43c4669901b21cd420e2d8909c9f37399c6e09115082a37f470285fd1cea379c83f8f9a9d2749245d1901ba57a001c5f4901a9a0f341c8f18c7916d22cec7339115082a37f470285fd1cea39746e085411d262c14088840f21063b846378ec71ab2489c6a481951746348c5888e111af641f46c98d7f1cb23bd47c08e1f1cee13b46c5916322b23bac7608f631c0d3a4e72e8e931cd52c26584902696ef334491390b09f8330ec7338dc1222a10546fe8e050bfa39d46f3907f1ef629dc98791a1167639748f18ae5032a429c2dd8fc116d22dda7e0c76717952c2688a84151cba478c2a08cc71a4e348c6418d6d08f63fc2588d115082a37f47338dc1204e387c6ce8be91de9409e68a8ba309da3a840038cf917d2406a72fcba31cce445420a8dfd1c0a17f473a8dc11c2235ec578907d1b2635fc72c8ef51f02387c3028e7709da)) (q (ReplayFast.packedGroup 6 0x3b9c7338e5d1d3e39ac5398159167e3f5c6e08fbb21ba397474f8e6b13c62cfc8f18b691fae445420a8dfd1f02387c2768eb71a0e35245408e770ebe373c7e48be118b9341e88a84151bfa437470f8eb709da3e0472e8e9f1cd6278c59f91e316d23f5c6839115082a37f486e8e1f1d6e13b45d18e671cba3a7c6358e5d1d3e24c42768ba3209e254479c4c6b9dae16a470c4d079cee24543af8dcf1f922f8462e4fbb9cb2372c6888fbb00162ac46488d07244e38fc7c28ea31b920cbc4c58c6b23ee367a7ddce671cb2364c6ed91e31b823eec5748d9d1d7e2fb47598ef5032a36b2773d0690c5a3b9c1eb875f1f963f146d98d21244e3ffc8028403138e2d7c7178c4f0a4e329c5728a771c462e527e4cba31cce3f2476b50dd8a8239746b6912119d2478c23d8e6b13c6056459f8b6918761ec48fe89bb1b9e1d7c69090dd2192392452f84f51ffe199c717913d0a4e32dc6538ca115ca29dc8588f9aa24315047338e5d1ada3a7c73589e302b22cfc8f18b69222a105489d8dc1187644846b183d716fa2e0438490691d8e38f46b19115082a399c6ac91fd186240cc7eb8be118b938f671e87b11b9e1d7c6908e19037e43747248a5f09ea199c71790f30a4e2ba47dd8f03248a3e046418e771a4e1624498889d18263bc47b84e3d9cd6278c59f91e316d23f5c71e8dcf1a92065448a8c7f23c62cfc73589e316d238f46e78915032a352488a8415186205647eb8dfd1c7e3e1494b8ef71f02387c6418e771d6e349c4988ea1209e254479c4c7f98fe397c8049115082a37f47c08e1f1906349c81350099a0e372a890c5411cba35b47e591fd23c639ac4f18c790a82399c72e8d6d1d3e12ec5b48fd718aa445420a8dfd2276370461d91211ab23de47639009244e150472e8f791d8e307c88a841517c2372c62e8f811bf2349c6415009a0d218b435b8d211c32339c5af85a91f8a36cc80284031c5e43cc2938aeb15d2402453b8fbb1c862e547c08e1f1aa21a0c6418e770a763b5c491929b0e753bde7338dc11b9636745f68ef49c7b445420a8c311cd6056459f91e316d23f5c7338d5b0ebe348470c85a91c7a1cec82790431c26254477b8dfd1f02387c6418e7712622a044918f6d23662ea277bcdcb1a0e399c6e091e31f762ba41df8ef69c7b3f5c88a84151bfa3b5c75b8c7f1c7a387c71f8f851906372c6878d27182540ce76b8fc98b5238627e5ccdf1cd6278c59f91e316d23c1c7708d21195a339c9248fcb1f924374392830b206549266568b69167e3c1c92483cd118e432a94dce1d2535341e72c8d069cd72f847354d0797ce455a735ce6b1a0e2cfc8f18b691fae445420a8dfd1cba15045ca8d4d14ee32ac5748fe71d8e3de48ad8c870a8239747f38ec71ef2478c7eb8b9514ee2cfc5b48ff1198a43c46b68ce1204a34827f8cfd71b96445420a8dfd22b6387c2a08e671cba3f9c7638f7923c62e547028ecb2276341c8348b3f16d23fc47f785211cce370466d8ccf1d46372436b81992122394444a8e9a9fe343c46b68a771cce44ec8f18ce11fe2301481293129fe3399c70c4c879af633648788d6d19be33846438ff108f649240478d9520b6417471f8e451e961a7c7ab5249967e2da41858ee0a2b7150472e8fe71d8e3de48f1915b1a413f9e7eb8dcb1f022e5453b9115082a37f47338d4d2276341c8348e5d17463f9c9248fd71b96445420a8dfd19963fcc66580071be61cec5828e672276341c83491e31fae2e5453b8ae9222a10546fe8d4d1bb6372c7028ecb167e37048788f291c3e13b467c8cd721fe3a8a924ce9f2492399c7eb9115082a37f46a68ddb172a29dc6e58e051d9639ac89d8d0720d2370439d80071c3a31747d08fd718ba2e5453b9115082a37f47338dc12456353459f91e30f62313433f860b15923bd48968be91af53e8670f84ed1d6e33e47d091e314ee2ba47358b3f16d238fc64f8d951fda023c69f8f071a923bb27d0cea31a2e37cc8f18ae91cce370487f5249a492399c89d8d0720d22e8c2768eb71dae16a470c52499c3e44b460f8d7b249230e42d48e1898bb372c88a84151bfa3fce91391fd1fe543fe87f91f722c5332e5828e671fae2e5453b8dcb1f023f9c89d8d0720d22e8c88a84151bfa37e47948e1f09da3adc7504df99746445420a8dfd1ab247f46fc8ea0960b2cfc7eb8cc5183e489c8784e6b9cce44ec68390691fae445420a8dfd1cba15046b18e6b160a18cc7638d231996356491391fd183e2f846a68dcb1af6387c2768c5d1d41332e2a08e671cba39ac3198ec717122c146b18b3f23c62da462a8dc1222a10546fe8e050bfa39d46f3907f1ef630ec8788cb71996350c3d88dcf011e36547948bdf1f424c145784ccb9cd62c1459f90f10a82399c72e86331d8e358c89d8d0720d23f5c88a84151bfa332c95e8be11fe6372a578caf1035646827d0cb05167e3e8460b8dd69e532cfc8788cb71fae445420a8dfd23c62e546a68a77260a2f7c6bd4ff399f2387a95ecc7f160a2cfc8788cc51a464af475084ed17be3e82665ccc5222a10546fe8ccb19ae3fe470f8be11b953fe66918d63222a10546fe8e051cce37048f18b8d09da3a840038df317c22e547658dc91d461b5c0ba8cf69cd7358c733913b1a0e41a47eb8e5d23c644842a08e6b1ff21c247638ff31a423ca47338e190b52) (q (ReplayFast.packedGroup 6 0xbfc6af8b0b1cce291c74291051e0a2f9c96a90971f9a334c7894be79d0a41647bc8bd5052a2f5c6868b9d173237047c4928d17663d4417f8f05082a46146418d8718ca1be47ca8df91652348c16c90bf166e308c6af8be71cce198c6fe91051afe3bfc6a68dcb1d96376c64b913720f22c6458f8fdd0b1635e483788a51eee31642768e1f24b214548db4c599ef237046c3873b0bca399c46c8e85082a3a845978d5923e945367c08dcb229a4b546699096a51b3de46868d1917ae2f4c6788b111f22348c7ca505997ce2e745cc8f891d0a10546fe91051afe3bfc82c8f791dfe17f48828d7f1a2e34549468c59252241e2946cf791a2a3bfc7658e6ca0b341645ce8b991b823e2444a8f791cce291c77f85fd16764a342558b1b251a12ac6e08e67148e3c345ce8b991f123de46c38df91f2a32c45f18d7896372ca496a9197163a36d48458cd11bb60cbc6bd8f7d22263dec4418d78a0b335346e58ecb1bb6325c83c9059192e162c7368be91af1416682c8b1b112a3de41979113110639b258dcd79167a44146bf8ddb20f22c6c6e08dc9173a2e647c48d191ef2361c2f288950c76399c0af8e85082a37f45eb8bd31726162c74e90591af60cbc67891131e323e4452b90b91a46387c7ca926f042a476483751859a323de45eb8bd3230937e669182d91bf132c65ce8b991b823e247bc8d870e76225431d8eff0bfa2e4c7bd8fdf1efa0cbc6788f1921724a4448b81f71dad4a366e08e67148e44146bf8eff0bfa41e46ed8db5232e4a4496a8beb16514b566e08ea703e6229c8834c599b823bfc2fe8e67148e44147868fdd25223df25f3cf7917ce33146868d15249d2f9e5ce8b991b823e2468c8f791b0e179444a863b1d0a10546fe8bd717a62e4c5f3832f19e2444c7c88f191a463e5458890b918b23a1420a8dfd1dfe17f496a8dc11cce1dc48828d7f1bb63df483c8f7b1b6e220c9468d7898b308548ec906f18b12f9e6e08e670da2090c8828d7f1dfe2f9c6ed8f7d20f23f749138ecb196244146bf8be71bb641e47be8fdd244e372c7c08b9d173237047c48d19052a3de473382431d0a10545eb8bd317aa319437c8f951a463e4467a8c8317663d4417f8f05114a23347884cb19b9233342b68cb11ec9493e6e08e67148e44146bf8eff0bfa39b49488ecb20f22cec9274b11852a47f26dbcdc11cce291c77f8e6d1af63b747654bb39ef2370463286f91f2a348c6c3873b0c762e4c01e8bb3111e312a632c2950c763de45eb8bd5172631925f3c2950c763de474284151bfa3bfc2fe8bd717aa2e4c6a68c19167636d46328b9d173237047c48f791b0e399c5238ea71a76427437c8d711f2a229c69182d91bf22ca2632ce4b18ca0bfc5d94df9983642fa62ecf791b82399c5238ea71dfe17f460c8b3b246236d484e8d3b022245246b84cf999f2450296acdb51832353262cce591b9630646e44f2b9efa37046128d751ef2399c8828b9d17323e24772908f243e3f728fecf790df24522670ccd5168e427a5c6cb8d240933e659e8dc11cce1dc43c78cf8a42f193467092169ef32f947bc4c479f02370473387711d0a10543f38d7915ca311a910cdc11cce1dc4766910f0ed143868708f80a51b2b9494650e18fce370473387711d0a10547be8ee51ef62bac6238d78a4df2b946e08e670ee20a147204ae395c649ba7bccdc11bee30345948f7921c248827bccdc11bee2ca47bc8e6711b23a9c8fe8be117be3cac62c8f791b82399c46c8c0d181247bc5b28dd5262531666b88c2518b235d48a08ce116ce4a5496a80bf1e0d47f659f8b289ef330346048dd5124a4c4a7fccd0d1a2a39b27aecdc11cce291c9188cd11af940166ea9312a40b41e45db8ee49bdb370473388d9181237b47008b289b4743b46f391791b323bfc7be8ecb1b454b4e8f1877114ee2e4c83e8eb31afe4b4c7ed4f599c163d649024e2fa3c612545748cab15863ecc21f8793040617547978e2f079640140ae8f5c9c7f05d46a74cf995ca26446fd517d967a45f25c6c80f238542464b788a121212c7658e909e9b37345c0a38ea0963b2c7484b4c499b363122969d2d31de946fe570880f25194b8e83e8d7f25c646fa766cae5050a3b32779cae5101e3bca77bc5a905d23b5a913d1e3148e3c32582cdd51bc94a466ed91e302be39d49484fd79a1a046461c4ec797822efc676526d996a386288ad115227249b46e24cbb94ee2f045df8cbaa11b379473291ab1ae1315631c8cb51c3139ae73a91e302be376c7088f851b6930668f18a471831429666482012149478e73391e317ca46e28f1ce5d23c615045b48e6b13c631548468ec71cce3154846840f1cd6278c0ac8b3f23c62da47eb9115082a37f489d8d23160a489c7008ee10c5a1ec46b190691dee387c5c684ed1d4233e471f8f851ff133e67eb8be119f13bde8f18c55211a2da473589e3244e38040ca8fd71ded3b1e7638f7923dd489e62a8b051a46399c8468fd72276489c8fe854920d231746fc8e591b962f9c8ab51fda3fa489c6ac8c55160a348c733908d081e39ac4f18b3f23c62da489d8c6f1b6e06548348c5d1bf23964588915698bb3f5c5f08c5c98ab39ac4f18b3f23c62da47eb8c551cce370488a84151bfa38142fe8e751bce41fc7bd913b1cba30ec2a08d6d224211ec6748ee70e123de47e54ee79d8e) (ReplayFast.packedGroup 6 0x45046ed906f1b923df48988cd71fba0cbc8ba90cea2633704733900502be44c296ecee1051642ca64bd2491b82399c5238b711aea325c66892dc992f3de46918d4917c23a1420a8dfd1b823bfc6e58ecb20de325c6118be31af21c041be91411c3e361c25284ed1c2e254459752dda5aa35f2924cdc11cce401459c8d3717c2236474284151bfa3bfc92492d5118a2f8c96e524996d2370473388d91d4e30346048ee1081e35c46ea8c25262635d46738cdf24923f0a72ecb731cb947ee8fd8e5c9d1b3a34907849515e53a363628e8d0a8244947324e739ce639726b6cd6d1cb944268848e5ca217442c72e51079b823a9c2a483d7220d40166068c0909a6401262ecbe118ba417c6bd8b391bb641648a08eff1f2236dc77292bb1d9639b295dcdc11cce291c918825f257536de82f8c5d1bb641648a091051afe3bfc58592051cda36dc16e8ecaa0bf31746ed8f7d1ef63de482f8d1720b2450444a863b1b82399c3b88e85082a37f48828d7f17263e4467c8c5d1bb63df47bd8b8d17d235e267cccf91f0241bc5f48d79167a2e7458590f5240a295c40791f2973b3de482f8d1720b2450449082c7112a37047338e85082a2e745cc8f891dca3eb46418d27028e3c6267cd059228237047338a471cb2372c94f8dc8971b41648a08dc11cce1dc48828d7f13222b945c6905919f13e467bc905f1a2e0a545eb8b9d17a62e6492091fd1f123e5468c8cf11a463e4262ed05922820a5477f85fd1b8239d47338a471d0a10546fe91051afe353494f923118ba36d46d5825f0a4a41dc9028d79180e41648a08dc124622cec14a8f791cce291c7538cd11eba425c6b88d3b2291301e5f48e10a0bf41648a082951d0a10546fe910520be2f846a68c0718b9417e5f091051bb63df47ee905f1dfe493c6e58ecb1f023d146668dc9220a3df47ee905922820a547bc8dc11cce090c74284151afe2f5c5ea918520b2450414a8dc11cce090c8828d7f1d0a2bdc0469079230e34c42db8f0515163c428c2cee5240a46148a18c83020e3d447884f45a49e376c7a290592282370473382431d0a10548828d7f1b8e3704733815f25ae416496891409b8f3b949029185244e371c9214f4597be35ea7a8cd31119a3d4282fd059228237047338a472462417a7a8cf0505fe3d42921d2431b95493e6ed905922823de46e08e6702be33146868d151af64b5c9689059228244146bf8ee5240a2edc07e924ea5a32be457b8afb011a4b443b44f1999e63c641a88de31e8a14447a0505997c23de46e08d870e761c0c2f28095058e0a5444a8e6701c63a1420a8dfd1d4e2f5c5e98c0d20b22c4468d8c251a4631946b88bd11a2e49041978f911d42312c6798d591cf22ed48c883510b823cc46a48cf71a820bbc6f68e591f0241bc70f8c83137631d26f6cd591ef2370473388d90ee23a1420a8dfd192e39b444181f71af22ca46f68db120de4b546e54bd19ef237046c38b111a46309468d9059176e1cec38185e5052a2f5c5e98c0d17a237047538b11184a35c47bc8d231a3641645868bb71b0e399c5238eff0bfa2f5c5e98ecb167604449048cd31ba235f48ca92d51652306c85f88f317623e446868d15252148267bc8b111a46346c82c8bb71dfe17f48828bd717a63f747be92090eae2ec47c88d0d1a2a4a42904cfdf0e763de45888d231b823a9c6128d711cb23bfc7658d8718ca3a1420a8dfd20de482482c8b0d220a3c4c7ee8f7d1e7e2bec0888b3b1ef237046c38eff0bfa39d47338a471d0a10546fe843b244249ac84a92b71c3e30c46628e1112123a8279fcd791a362edc38185e51cce291c2fe8bd717a6303479f88f317623e446628d0d1a2a35f473592d51ab22ca476b87e71cf2170479c4f3f9ef237046c38b1118ca3a1420a8dfd1cb241bc7c08eff1d96348c2f28e6711b242fc79f8b2f183628045948e7725aa31e25e8cbd11ff23de25e8cf9117621d5c4798c4b1e7e17045e891871cf12c4682c8b0d176e3de46e082950c763a1420a8dfd1cce441477f8b9d172635d47ca84df211e2c446a8875709da223c8ec8f8124fa387c64191fd00ba424c7c686270d2e39dc8e98ecb211645bc6e08e6704863bfc2fe8ca120f62784768507b9dca395c6ed8d7920f636d28b7cf131fbe45ba8e9cdc11cce1dc48828c9723a635e45718da2a3b339648e98dca96233de46e08d8720b23e5484784df1aea2edc39d85e50c76399c46c8e85082a37f48828eff17262c448ec8f3900ba3a542f28f791b82361c82c8f9509be476479c8b11211e2c345db82951cce291c74284151bfa3bfc2fe91d31cb241bc6748ddb1b6a30648cb92d516521f9c5208e1f188e278430492591cae32ea623cfdf188d33a67bc908f161a2edc6744e959a9a372c7658da31bb63e048378c971d2a43847958b6f0cfa2ca46bc91f50d2e35647c68ed7122e424a8b7d16f1af141ee3048c18a3a737046c98ddb1cce291c8ca91fd23a533a68ca8f2aa4fb370473382bf1d0a10546fe91051f02387c64189bb24fa33a46528ca120f531966918c23094a42fa946cdc11cce291c5a492d5163941665ce8b991b823e247bc8d871cce291c82c8d0d251a319437c8f951bf22ca459f8d3b229a3de482c8d0d173a2e646e08f89251a319469d8ea70df235c46c38f951bf22ca42078b3f17aa0a545eb8bb31ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x303a779d0871de53e067c08e58a1cb48c441091b89b2f478c57483bf1f3a328c6cb5177a3c633745a491769dab3b5489d4f1da0161c2c78e4b61a3c62e9c5b08b5d21c93efe5d391e319563ef47df90db1f6e49a47978b5704062d847d9526996ba2d5a72ccbe31cb249a45ef9156a4d340148438ba724d2367477a8b3d25962b847a987b91a0a2f846e54d99a3fa425484e8cd5251a41a41c1859922114b2e8028d9d1cb24b2c5f08dcaa5832e9c9768cd9235e3abc1978df6a597401477a843b0956389c6c98ddaa4d349a48028e59259537ee84391e319462b9c7ce8cab169a1e3c7d48b3d1bf64b047a951e781be181479b4f25a00a345c68a8ec1223535e66bc8dfd187e10546f28b5116aa3c92946cdf722754a168028afd160643ba7b9d2b314823dca746d1e316da358c8fd82e91b22382c3168e8d19ce4a12582d1e3160a4554704524da3c62b845128ca32499396e49291389627421c5a581951b593c6e88791e29dab3a9c751cb291ae131765a68d969bd740146f55117a35e44ec39d9117222240148f191af227635443ab832f17be317472c92cb1d4649a464f91571ffa335c88e8ed51e362c4c72d51179dee445c68a91411f29445e39d8ef7222e09ac7ca5117a22e1cec77b928d0e7638147ca8dfd1822479c20a528d8bfa4b5494684d317ca46e2725c8351c954b7e8f18b650e5e4b7a8a0cd2304d63a828f3cd651bc94a365d392d50e763e546918ea1198a2ce485852d594ee4b8c73a8e10a22f1cec77b911704d63e5288bd1170e763bdc96a928d082a37f470f900523c638142fe873b1f2a348c6328ea120de496473a8fa4a51b3df46f291fb169e2d5488c826b1c22319473a85fd18fa2db4838cae9077e1e4a96ad1e30e763bdc8948e2b1c3e17f46fe84151bca47ec88c8d2304d63a846869290a22f445c72c914522ae10546fe90050e763bdc96a91e3174e44a47fe8cd7223a3cec57491b920e222344388c1d18ca36ec7ca52d59f2a30447514c5da3c63e0462e8e4d25aa381470f85fd22524a348f18ed917ca46e2946cc83082a379473a8e11223131768f18f811aca451420a8dfd1906387c76c8be5237135968028ba721d246b46b292d71d814b567128ca721ee37f4712841519d637945a78e82a2a30ed48f14e8591b2478a943c9c323c543de15f91e29af31fb48f14f7d892a478a8feca4723c52e9e0af91e2a223090c8f150878ee2478a971d00525c52e165c29088a3272d3459e87711bf63d4c7d4883b1f66421c8c950a5968e4292923cca715c2491a8dfd1bf1de9462e0ba8baf19e238dc8c5880922222e9a88fcb4b16d2447a664cbaf2175441680280071be61cec763851719ed30666da8d4d08763062733cbb725224c668028cab23c61dc4772907d169a2b9c6bf8ef526322cf47d9883b1ea5370670285fd252149d68f18a471d4e37dc93a8d709dff38142fe4b29984a35d2802d00517ca2ca2802d0051dfe17f46e08e751cce44146648b6923fa2f7c7088f7d1ef62f8c6bc90f715ca06549434cc99992401474284151bfa41bc72c8bdf22a133268028be11d0a10546fe8cc91a9a2f7c6bd4cc999924b545f28b2899932cec6648d59200a3bfc2fe8dc11cea399c46c8a471d4e3174669928d212e35f4708819d1ae22fac6128b291aea2d9c7704c5d97be401477f85fd1b8239d47338a47220a38447be8f7b1fba317457b91ff05ba479c8a08d79068a366262ecdc11cce291c8cb8eff0bfa40146bd8db51cea38446648c5d208a3de48828d7f181a3024902907924823aac80b8985240245046c38e9922ea35dc7cb8c4518464312900cb3b1b82399c5238ea704be427c84e8cb9196e04446b88c25240235d2946cdc11cce291c6998f0d232a49c2664ccc917ca2ca2664cb3517be37047538cc9251a3e146b851fda00a2f8474284151bfa35345ef8d7aa3cf37047338a47095647fa6cccf791b82361c8828fdd1b320cbc8f44cc9998a32e48028be11dfe17f46e08e751cce291c74284151bfa3a9c8828d7f17be38446bd8f7d1a9a334c6648fdd1b6a2f9459492d523ce35c461291fd1aea412c5b38fc31c02354c7be8f7b220a43dc58a8d791dca2eb467890bc9c0347fc84e9205023e2c5c91151e79ef235846e08e67148e44146bf811123ce42746d5825f24094a365f08e85082a37f46e090051af6353477f85fd1cea38447338a47220a35fc96a928d213e465c9028e0104be45027c2cbe3200a2f8477f85fd1b8239d47338a471d0a10546fe91051c2235ec7be8d4d1ef631dc87b8d789c0340147bc8eff0bfa39d48828d7f1c2235ec83c919522ea36d264bcef11dad40168028be5165140166e08e6711b23a9c6068c09200a325c7008c971b82399c0af90051f0a2ce45908be111b23a1420a8dfd1d4e441477f8c0d1812337c5b88b671ae22b7c7838dcf1ac64b548838b7d0ebe35346e58ecb228237546ed8f811b924c4c7be8e77218e3ff457789311ef204646868f811d0a10546fe8dc11cce2f5c5e9832f22ea458c68c8cf11ede45c48378d27229e320a577cfdd25ae335c57787689c0335d46128d711c022d946ea9312992f401459c8dc11cce23640af8ea7192e35c46128d7516ce4b746e08ea7192e35c49248d491cce057c8028f8517c23de474284151bfa441477f8d6325aa25646a68dcb1d96) (ReplayFast.packedGroup 6 0x46747638c5a9827349c3ab8c12a1bf32fc29f8f6116ca44e27b0cb3f1ec23c1c1eb8ed4962f45147538de5167e32fc656928316ca3b648f78ed51ae21c2494a8ee10616325458b90df078e42aa893cce7224d32fe09491389b7738ac2fe4dbf8bfa39d46f34bf999a22fe260ec871183a22346df8dbb1dae47ec2ba84a5197d36fe233926c9ca3394439d8dbf22823e5c77b926c9a23331453b8ae11a224be45d38f25253134466888d0d1a2a345c6628a771a5e322c7d2929125da44e49698b5b1ccd3e966888c8b21da343468a8d1714ee34bc7088fa525a6393c7338b6322713c9621d86091e492e9e66e8ae1247248645ad91389eb31e6c40e91fa9b572c0c6d551c3a232389c6d5d145246236aa5c2cb8517ca36425c2ca771c1635745c290e517c21c046fd8ae1238643b471391391d162f7c7085117816235e25c2d13914ee2b847058701167a2d9463785471c8131b61df917e9ea7336497683112271478e9819138a387203c8e14b4d99463e745a68b3d1956387c6a6872f248e10ec8f18fa91ea631b41e3883b170a3eca6b9cef5244e43ba62eccdd1d963172676ca7700be30dc67650f7a1ee319439d85e524da44e488c8d73222e31544cf84671b222d1496a8ec11c2239d42fe8e051c561cbc96f8ed9198e38942c487571896345c8438345165d445e39d911709da3b5a87bd26d18ca16a48fd5271a10e37949388e8583e6229c76a5271967649c477a8e4f1d0a32dc6518b1d223549c683f8fdd244e49c44f090ee9d0b2b847ce5087a2464a147278ef4a32f43b48cb8f0a95a32d9459f8cab22aa24945688ee106163eca8fec31119b24bb28c9cce3124a1c248a851e3a326478a852d1fd2149491e92391e2a37f421c8df511f9d0a447a670d1fd19c13e067c090f71eb12c768fe8b1ca2fb2e9c8be5273a10e49ca8fbd00523ed38be5d38e2e9d8f40147634ecda10e3b3284dcba721354bb65d392eca3df3a148f75197a3fa465a954d00525512f668028bd89ec740147b14ed3974e3b4a91fd005247d329687b8ca4a61f401498750d3a3fa434a6a5d0871a954a5694a91e298bf401462f4e27a00a389a8c4d00523113e968028fa49e772e9c79d5183a50e460a6d5d1fd1b55480e90191e2a6072e9c981518da31a478a56fcadf23c5439e80290e6a23b44748f15129a252478a8bfd17f23c5453e8a791e2a5074a0c8f1510da21a478a8aad15523c53b6676c91e2a21f443c8f14ffd9ffa478a8e7d005239d48a65d39228a24f449c8f15003a006478a636d08718d944ce89991e2a5cf3e0484392e698f33a1463c529fa3fa4a7a875cba721d53a765d38e9ca37746ec8f152f1a00a4bc297cd1fd25f14bfe84392fe9b03421c6c05253a10e494a780cf81210e3c028b0d00522c1393e72791e2a55b4ab48f14ec39d86478a75acf811d6a478a877d00521dd4ac684392b09dbb47f476e5299a532478a8dad1b523c54b5e5d392d6a5434a848f14d69974e35a2911d22323c5486690c91e2a4af495c8f15259a4b2478a7b0ce851ec12bd68438af4a33347f48cc5233a466478a95bd1fd256d469680291a4a3b7476c8f151a3a346478a8ffd1fd23fd4a0694091e2a387421c8e1526ba4d6478a8cdd00523354676802919ca4e347f4938521fa43e478a682cba71a0939365d38e9ca06f401481b4f9d9f3a478a61acc3523c5431e86391e2a28f451c8f14fa99f52478a72cce4d1cb138ee71d8f809907320c7c05169a2d2478a6bed1fd1af931de8fe8c76a1d34014874506fa0de3962639cc731cb13ace8028eb2a08f40148234c0fa00a303a676d00519d939de73b8f809c3f387c72c4e29a00a38a283ed00520f941fe802907ea2f340148bc511ba00a446a87dcf7d21f53ede7db91e29f873f0c8f14fb39f66478a8b5ce5922d6478a76fd0871dbd36b68438dac98f73a1463d4f2f974e3cba77dcf7d1df542ce5d390b2a1632e9c8584c8fa3fa323a84fd1fd213d42768fe909c9ea7421c7a94f4d974e426a888d1111e9945468a88f4aa12f47f484b5095a3fa4252879cf7d21e539168a88e449d0743dc7414da5a1ee3692637ce8518dd3c1e7428f069b134a1c6c44ee19d0a3b82720d0871c8136be8438dae979b43dc7028e2b1c4a2f3465383ad241e2e04752521b9d1644e296ad005174e2cfc96a8b6522714b5696a81f3241e43a4760921719a242c296ad2d5168a44e296ad00523c647f48cb8a7725c62cfc76092d51c2243a42fe8f0b228a2f0c9078e0518fa486c8fe90050df22cfc6a98dcf23122c747868cd521ce371419782e90232325c6ad875f187e22744988c52a4374a547e1921b1b8a434c71282e9023206743ab8589192f3a146378ee11a92356464b8b2e9b9f47f48f18b17162a427484f811f2445324e8f18e051dee13b43ab8c929ebf3a148fe91e3167633746568ee1033a0c2c84b8fb319722b448634b07a50a2c1a838cf7d16aa2d3c83850ad9d0a2cfc20788a71dc1415e44a873b1e5a31146094adb95b6415c8564adb95b6294c7af4b45974e2d142698cd1216148de5d39236992738ac76c8e24a42f134c89c4d61a3c6358493a8b29003e485a64fd1e3161a2edc53b81751f3a327c6518c929d17478c5b28b3f09a63a2a65eccb9197a2d825c4ce851e0e2e246e74d9d9d96455a934d00323c5436e80286390e1a)) (q (ReplayFast.packedGroup 6 0x4a326c0cffd1d5d306696c92e314ee31245db8ee519462b9c83e8d7f1832387c5f18ef51f3a37ec3978eae98332f8c83e8d7f25c63bd49568fdb02ea306496c8c49176e3b949718a7720fa35fc77a8dfb1c1610546c08ae71e024b8c53b8c49176e3b9483e8d7f1dea2f0496c8ca315ce3e746fd8d3f227e0c3c0358ec90906113c80e4c19a0fa35fc77a92d925c629dc6248bb71dca328c5738e050bfa30646bd8f9d1bf63ff475752ad9b0231245db8ee525c629dc9568c7aa5b336049718c49089e4b6428b8ec312aa05d442e8ac106de2614825904d25462d1c685837506fe40447a7906109be42dc6de8c0e968f41f46bf8c4925b24b8c6c08ec310ba2f8c77a8b471582225470e817512aa29dc5db8ee519462b9c70285fd183235ec74e92a11b9233447654ec39c0a31245db8c5d25c629dc7728ae71d86387c6c092d91ad23b2c7268d7b20fa35fc5f18b4d1de9393659d92e314ee44a497b8d0519a2118c0569219201642145bf90969ad34b8c53b8bb71dca328c573907d1afe455c59c91291ad23e7472683ad1b9244e48d78be3082a37dc77a92e719060cbc6c38cf30b122cbc6ef8d76a5b341f46bf8ec31fb631ec5f18ef498f731245db8ee520fa35fc9718a7722664b6463d4ec39b024b8c53b8c49176e3b946518ae720fa35fc76191bb1c3e3ed49718a7718922edc7728ca31c0a2c1476591572376387c6c08ec315ce41f46bf817510ba2b0444a818b1db638747e98d8317b2370c77a8b47186a3e749508c831a7e367420a8c6718aa37127dacfdb255a447477a8c35077e13043028bad1f6a3c8c3998ab7201a360c6e18c8322721052582cc49176e3b946c08ec325c629dc83e8d7f160a2edc7728ec320fa35fc9718a7724d22edc77292e3221e29da934ce1f24d213b49718a77176e3b946518ae7161a44642608605175a3ed47918f630e662adc008900d1b0632446e18f27232a3ea49358d5319062cbc20a8d87228949a69348ef4960b400c77a8b05221e387a582cbad25c6130453b8bb71dca328c5738b0d223218147da8f230e662adc008900d1b0632446e18ac1232a3ea49358813190610546f28dc5160a2fc492f5003a5c629dc6248bb720063b92761d2e314ee255478d8e1e9b034b8c53b8c49176e3b948378d81221e387a6c0d2e320fa35fc6248bb71dca41bc53b8d811fb63b0c5f18ef49b034b8c0ba8c490a2e113c6c08ac1130a4a8c5d480df150237549294ba9989236049718ac1112a410c5d481750a2e113c4c292a31c263b6c0c58bd9262e3754929d07d1afe3bd483791191bca10549298e76a62f04dc98b4d81a0fa35fc6c0906f1c0a31245db8ee525c629dc92690031d9549369718a771dca49346cb8eae9b032f8c77a4c499c0a17f483e8d7f25c63acc8b18c4919e22f8c77a8b471b024b8c53b907d1afe2f8c77a8ae122c631246788eb31c0a2ebc9238f971892458c9718eb512aa462a75acc4925c605d475a8f9720fa35fc5f18ef5168e29dc57091631d6638142fe8b85082a46fc76584ab25f2429475c9273121e47fc6628d9d1af636646b18d4b1b6a1aec44a836f0dae0dfc957904f1cee2e1c502913ea37f2ebc9718a7720fa35fc77a8ae119e2455c72691bf1b5a3c046e48d0b0dae0dfc6308e3f201e320c44a8e77194e40ec82180a51f3a351492f8d3f1ddd491e70f924725fe3b7c76591571c9a44a46e48eaf2272342c4048cc9082a3b146488c83044647da6c0d06f026236047798e1f15ea4b8c83e8d7f1dea29dc58992ff1d952c4e42e92e302ea29dc83e8d7f1dea2b8467891571c9a30d46d68b1324a637246a48d0b0dae0dfc6a7900f1be639dc71d8501082a03e459791e31b8a22346c84af5970a41a420a8af525c605d453b8ae10956429475c9273256235ec6a481951cee36d492f827f024e195436b837f203a3daa57acecb22ae39349298dc91cee342c36b837f201d3ad67cb907d1afe2f8c77a8b4725c629dc5708c4922c63acc7028d811c3e3ad4759907d1afe2f8c77a8b4702623bcc62492e314ee360470f817515ea3e5c5708d3322c6381488c92f924e632e46628cb71b3a35240f38e371a963e0444a8e1d23a13ad676591571c9a36b46e48d491a163ad48c58b85082946fe9718a7720fa35fc77a8ae1237e36b48348d4923152d1e5a38b4318f533862558ce118ee007c76a4f979c0a3acc5f18d591f2e33146ce9163189241f46bf8ef5196e4b0470f8d4b031638147598be31ab23e5c6ce8cc5197241f46bf8ef525c631248b18baf14ee33c4866917b21c6354c4048b85082a320c9238e1f02ea39cc57086bb251a3b7c8344e739e5a0dbc86d928d1bee39cc834914717ca46e2960cb3d25c629dc5708f9d25fe3b7c6d6872f1d9635248ab92c1235e3abc8f48d871bed352e759907d1afe2f8c77a92e314ee2b848b18c4902ea38dc88986bb251a352c8344f97a0fa35fc77a8b3d25f23b2c7a691569ecf3d9c6a250df9bca364486f8e0aa6274c4c602906a98f735346bd4bbfa1ca41a4742925e98932f8c96992e2978341f46bf8ef525c629dc70285fd176e145c1fa8ee51fb63b0c96c8c191af5367666c8cd51b392c5e58b8bc1177e312258bd20d17762ee4624511596ca379465f8dc5222a2cfc86f91ef162e3b541be8c7aa15743a48588ec09cbb14ac2208e5ca33b) (q (ReplayFast.packedGroup 6 0x4b4e9698b0b22be2bf460c91191bfa10548a28d611b8a2bac7638cd316f2487c5e1908f1fbd334e585915f15d63b1c39d91191bfa105460c8afd228a35846e28b3b1bca4b4c9078ed519a63f7c6088dd495d744646fe841515fa30647bd907f1bca2bac53b8ca318ee29dc65192d3223237f420a8afd228a30646b08dc51b0e3dec83f8de71cea17f4585915f13c23f7c68b832f237638ac62a8ac102ea0dbc8828c2b1d4234946074c779f52193476a92b717be3b0290fc9e1243d334e66989e118ed44665988f7a98333dec60c911913c23f7c58a92d31616457c7bd8afd228a379483f8de71cea17f463e919916f62f0c93a8bdb094a09ac91e8575182237528cccea71a7a3b546b884df00ba46640f98be51b2146668cc919710fe3f0c91f844f203d3f0e0038be51b222d9c94a8fc31b8a331c6c3832f1895306620a8dfd20fe379c73a8e050bf92cc670285fd1cea379c83f4c4b8232312a88ccf7b15fa44645988dfd082a379483f8de71cea17f460c88a717ca2dd260cced503e62f946c84b319ef641fc6f38e751c0a17f288ccb3b1ef6427c668907f17be3b02969cafd25a6446420a91451bca382c12f923116762cc288ccf7b20fe379c73a85fd1bfa3812598d09f213a32e465b81111daa03247d48b311f854b4e7bd8be121da379c83f4eff9dfe379a6edcddb25b13bfe77f8e74980b389470f52d997c24b646fe8415180a2f8c9699138980b301488c92d91bfa10546f28c191c4e38ac7288e0b227241f48ab92e316da18b42698f60a5c72fc492f5157a2ae4b8c53b92032385455e7658be922ad41f696c8dfd082a3944971907d1afe2e1477a4e519832446496c8dfd082a37949718a771ca24acc68b928d1bf644e2959ce5125b237f420a9119228a379460c907d1afe2f8c77a92b325c629dc6ea9139077e45fc8a78ce319ce3894946920f18262f6c7184e51a2324b646fe84151bca39445f2925e9ca3356496c8dfd082a44646f292171cb64a346ea8d17065e4b646fe84151ca241f46bf8be31dea30640ca8b4b223237946028e271c564b8c64a909122ae3a147654c959bfa10545b492e314ee2ba488c91451d4e32ac637840f1ae20c2c64a52b39ac6361c959928d24be396c88f4e2798324b646fe841520fa35fc7138ef5227244646fe84151bca2db45f8925f0f6232fc8938ed5166a2e22713cc1925c629dc5748f1b050a389c59a8dac9833301483e8d7f25c629dc60c8c7318fa2f7c5f18ef515c23904894872f22ae3e747658cb7189246d2720d2d91bfa44e420a4c1997be301496c8c191c5644646fe84151bca41f46bf92e31c822c2c6788baf1c4e478c4048cc91d8a32445f18ef5167a4a341978d1123ed478e96c8dfd082a41f46bf92e3170a2f8c77a4b3d967a446496c8dfd082a37948f18d9d23be455a720d2d91bfa105483e8d7f25c6390483e8d7f20864b8c53b8ee519462b9c60292d91bfa10547ce91630446396489c5163a5b23b948b192e3089e145c6fe841514ee4464743916325c629dc7728ca315ce145c60292d91bfa105488c8c91206a394c67b8f9d1a7e352426f85c11786378c2528df11851352696c92e314ee2b9c6a48ca31f3a34fc5d2844f180a37f420a903b2272162472c4e87818a159411c8e87094a2f0c02e8f8e9d0f2b9c6a48e871a3e04dc6a24d1f99462b9c7ce8d491a3d410e5f18ef49c832e145f18ef49853396489c4d49967a352444e8c291c8140ee74385e50a0240ec8218e13203e398c40d8f66983337f420a92e314ee30645858e27223237f420a8de520fa35fc9718a7717c63bd46d78be524bd30667728ae719463e743979138980b446496c8dfd082a379483e8d7f25c6301489c926d061e2f8c77a8c19150e2e1459e92d302ea217479a928d2606338c5668eb322c633c488992d91bfa1054602913917c641f46bf8ef518324b4c971926d061e2a1c5c2817510ba2b348b18cf119222f7c7278bb718f9444e67b91131c7e293c6628d131c1a33846bd8e4f191636d463e87cf12aa47a48c58d631ab239125dbc8091991393e83e8d7f17c63bd496c8dfd082a301489c91191bca4b4c79a928d2606455c971926d061e2a1c5c2817510ba2b347598b3d1b3a477e6708eca959b145c2278acd23bd4b4e83e8d7f1dea4b8c53b8fdb25a6393c5db8b6326313cd69718dfd082a2e1488c91451b0e3444276926d0c720c3c0ba8f3498334b8c6fe8415170a41f49718a771bfa105489c83bf1c9e3f6c88c8de524da306494686bb1a2e18e40ba830f228a361c79acf350d76345c31c92e302ea0c3c7f08e1d20ad3cd6615836f07de034479a8ea91a3930ae8278ef7182230aa60ccc1925c641f453b83bf1c9e3f6c6fe8415170a37fc71992e302ea0c3c88c8de514ee2174956928d0c72304477b8bc2983324e49718a77077e44646fe84151bca4514671915518da497c6ac8c19090a3dca60ccdfd082a2e149714f378c721aec79b52ad877e338c8aa8c6d24be35645208f36a0072db467386b71f85301688c92d91bfa10546f28c051ba936065c28ef4a5b32f7c96c4dfb99c631b2624c43b0956389a96ccbe320fa35fc77a92d925c629dc6248bb71dca328c5738f9d1bf636046bd8d4d200631245db8ee520fa353421d92d925c629dc6fd9069255a3f6c60c8ae71c0a2d3435d91b51b3a) (ReplayFast.packedGroup 6 0x4b6469e8bdf234e3344797921b1afa0a2c8558e83211938d671a8c36991f10ec62f52759b8a396c93a4b3b9676323c12f8cb9213a4a046754d81960e4a146c04c3797c22f946c88c3716ca44e261bd2d9186e31f48638c8b19aa371489c90c7191630dc5f28d9116d23a146f2907117be3b025b4cfdb218e17f47158c5524da38145b48be51b2231e461f8f070ace248c8cb88350e0a34348098f932092071461c90171a46392c7ca4c7d98fa17f473a8bdf1c2142b67428b3f215a3b847b08ed5033a434c8a386412139476e2b38923202533565f28d911cb63352863ce7525b230dc5ef8e109e0f4b6461b8bdf1c2130de6ed8be51b22364c7ed9217186e38ac5f092391d9530de5f28d91186e2d9489c4c3797ca364490b8b3f186e44e47838cb917ca364490b90c71ffa476c9368f07198a44346e28c5517ca364490b8b3f12b2382c27691a5035642ca61bcee1051642ca8fdd26d1dae3a842d48d2323f5469653b91a500be30dc00390371dee45047cc4f0797ca364490b92eca21b2f946c8910d227141c683890e8a0072ce490b913921662d9414591db12b23b825b4d13916a2382c5f28d911ac62da43169003167e3c1a5a8cd5704d60ba48fd500397ca364459f8d6317ca36443168b6918de2d7c2698d5920062d447468de5081e3b525a8cd6317ca36443168b6918de2d446f2840f1da92d4653b8be51b2218b49368d571ac63f6c5a88b4f16aa4bc4874918321f636248798de71d8235440578aed15ca39d468a91ad0bfa38ac52b8f471fb6379c73a85fd1c56295c6ab8d1524da2f946c88d63185a38849638a57124614ec79b848317d248fc62d52c798f230fa7a3d1fb0b523d1c8ce92c69e8f225439d8f2d188a3d1a8c4cd931bb536ee57c8dfd082a3f6c6dd8ac495f32b1470285fc958b2bfc73a8de695ff2bfc5628af923114b4e9698e56a00b3f442fe8e031bfa10547ed8e2a9fa32bec73a8de69c07380c8028fd095f72b0c57d4e8d95d2355c5f28d91077e43ec746862d04d6382a6abcd571bca45145f28d911b8a47f494e8e0b252a2d9489c51fd9b8a355c8a28be51b22396c93a90ed25b244e48fe8bdf1c214a565f28d91167e396c6b18fdb1e0e47bc89c87011daa4a54919885b017e45548c95275a4ea33545b38b289aaf2f946c88dc51aae382c72e8b531bce43b472d8cd516ca44e25a9d2d91aae382c72e8be51b2243a45a98dc521d22f946c88d6319ba2b4489c4b53a1da2f7c90d8e109aaf37146ab8be51b222cfc5a98d631cb644e46718b6522a23c1c2a9909f17c243b26abd2d91aae37146f38b07250a43045c28ef517d238425a9d1391ac62f946c88e5b16a62bf47ed8b65167e45543808f06a2ab2d948aa8cb3167e3c1c770862d06162b4456d922296a72d3c5a98ce51206369465b9150a183336489c831125d942c666c8b3922720c448584fdb9fb62f946c84fdba5b23f6c5ef8be121da430465f8b690f62469c5c48f0703e63b546f28efb215643a46688ec098b7316c77a4fdb9bce41fc7bd8fdb14ee4c3c8608afb23423b345f18b169fb743047ed8d9124da382496f8cc124ad3f6e96c8fdb17d638427edd12922712e2e83f8b8b1fba3f6c57b902d1c512bee57d8b012311430689c8be51b2243046f391151bb64b648608de717ca364459f9139197e2d945f08d93169243a48a290df1d4e361c6568c251ae242b47658c7d17be31947088b9119d932b696c90c11bce44e45a490e917ca29dc987907f1ef6364459f8cbf16ca32b49078cdf15be468491b8bdf1c2144566e29115250643a2860cbe51b2232fc89c8b6517c249b465690ed19ba42b466a8dc52182267c60981f31daa379457e8b03168a2f945f090ed1b2244e45b28cbf19aa37147328e750bfa304c8728e0b215a07cc76a8de51db23814712926d2182267c5ed8d2b0aea30446b2921b0e5e3b045f19086968b2d148618ec121de2f8c77a8ae106fa468a609cbe517c243b489c926d1b222d9465f8cd51b8a43044cf8bdb1cca3b6473a85fd1c0a389459f91971e0e3d7c686853f2186382c69585751825335659f8cd50212425c0ce8ee0a18344e45f28d911db239d42fe8e051c4a31f45f090ed1a4e43045f28be121da364465f913916ca2f7c91e8d631eb23d7c861523da27249b45ef8be51b223b6473a85fd1c0a389463e8be121da32fc5b2923d23f62d142d481b31d82350c0e290c31ebe07cc8d5920f160e4a145438be32026445c77a4d43a2722f946c88cbf17c243b473a85fd18fa3b647028e2524da2f7c91e91fb202e349c6a18c931b362f346b290dea183001c73290c11cea17f49368c931fae4a7c70550c1a3f62f6c860529fa53e3c2a732cbe51b222cfc65f913916ca358c7ac8f0723f614fc1748e0aa18744e45f28d91168a3b0487492d521bd48f66938d9116ca42b49368c2516f22f6c33c8d71247a430c7328575206a394c6cd8d011aca1d5c7af90e51c152f3673a85fd21da49b48fd85a91c963b5c78591971aa24a7c5e687571c15392e3828fd71a1a1be467f8e4a972306ac8594d7d914e35f2741c1f316ce3b82675c1111da92d2696c913922522f7c7084f59a272358c7ac826b1b22382c5a48b65197e14fc7834ca7994e07646758e82971f2e3c5c88f8aa2bf13b477b4eff9dfe41fa969d2d31ef641fc6f38be121d9)))) (q (q (ReplayFast.packedGroup 6 0x38ac8948e1f0c0a43ac9808d170d7632ac6ac8eb91e4e3cb45c78c4524c932ae6558a76a603475453b8e2b2252387c96990eb25ae2ba49808b411c0a2f8462e918d16da3ff49068d2f0bfa39d46f38eff19a2458463184c124062c845ae8ca5212a134c6ac8a772252387c3028bad0a0a2fc49458f2323ce0c3c8355095823e425c84a8b151c5d4bde6fb8cab09a62fc48dc4b21995629da715ce2b241a2c843c590eb23aa4c045a08a771a6e345c97b92d91ab230d436b8cf319052c8653b8eff23aa43ac59092d3237642c2590d1d5260243ac5908cd11e3a4bb2590ca7715d22d046688b2122ee35f45ab81f3023e425a6cdcd17247230d46ac8c831b364b14754520da60229dc8758ae9241a29dc8ea90eb15d2496468b8b0d22523ff470f86bb02ea3ae46ed8f2119523e72586ce050bfa39d46f391d514ee4c0458690eb221e4a6498091d51e76334478e92eca41b38ac5b691d519a238145f08c5d2431376e70285fd0dae376a75cd1291c3e1aec68b889503160dbc8278cab1ab23a82586cb0d1d72483292cd29925a629dc77f91d526022d048758ae919a2496479d8f4d1ffa4b5c7ce8ca318c53cee6688d7d03e63cec5abcb5725563ef294cd30122d247527a6cf1d1e99443e955910ea1d72f8c70285fd1cea379c53b8eff2602475469b8be118ba43ac94c8b7f23aa29dc9808eff1c0a17f473a8de721d64a6469b8be118ba442c57092851bd645e496c8a7719462b9c5a085171a2e38142fe8e751bce33445908d3906ea3efc80591291ffa2d8470f8c9f1f6e1aec6578cf71d5a2b72885d1d526022d046689097015a34125bfcb7f15c237ac8bc92d914ee328c573910b1bee4a3469c837f1f7e4adc3a190691c5644a47fe8e191c3e327c5664b7fa3aa2d046689097015a3412566c30f10ba2b32805ccd1201648645bf9084a56f2d046688b21256e42547d480ad023e2e047978fb31f7a2d6c8444fbf99462b9c5a08cd11afa07cc7df4ae199a23bd4570923924322dfc5ad87232016421294cccd118c63f745738ef508764a62875cb4119a243ac89980ad1dea42544f09178a6032f846a651d597be40a2954d2d31c0a17f477a8deb25524752679cd9b028e33cc9808006a4b3496478d8c62a5af4b5c574911ca377496496bd2d71c0544761df911c96732ce48dd8b911c053bfe6fe8efe966337f45984b1795f22c5a96cd2d91bfa3702948d29125b1376e7698dda9a9b37f46a68dda99073f6c641506f9bfa41ba702cdfd1c09384670892d89c3f37f470f4e039c062be48d0516b9fb645aa814cdfd25b238142fe8e751c2144ee89d9068971737f470285fd171639d46f34ca59fb6354435d85cd194a318a887ce0315f2443c8148fa29b37349c6cd4ea19d423b5c6918d251fb216a482351bba37632dc84d4ca5994a320a655cb3915d232ac65e8c6c9c5737dc8d750b1a21e318a57ccdfd15f1380e7018dfd9bfa3f6e20a92d91fb642c471585fd1cea35746e28bdf1ea63842858d0b11aba37145f28d911cb62f7c59f9145160e3b0466c921b2155451696c8be51b222cfc6ae8dc51cb62f7c8a291ef24ea379457d8aff20fe3dec8d08ed51c222f848764ed599b206ac7974de59bca3b5459f8d5d1b8a396c5ef8ec124da33647978e0905162d9477050b197c62f946c88a77216247bc581919b16162f7c90d8ec121de35746ab8c371dea3604928912322662f848764ed59aba371438486331da9466e5f18be51b2229dc8f78bdf24363b048cd9285235242c473a85fd1c0a35746ab8c3719be360428b8ef512aa21749618d791be604dc2808f3899bf2f946c88a7723de42c494291231dea44cc5f090eca3df35746e28e5b1bca49b47048b6523de3b5466f870915a142c696c8d5d1b8a2f7c8588e109abb4b646ae8be121da2f7c70891391c162f948018d90a2734b646ae8bdf227238445f090eca27344e46028e8b17ca3642602cddb25b230146ae8bdf1b263f6c5f08ecb21da322c7158de71fa22b1462a907f21d23dec8a291a11b0e40148fd873b1b72469c65a8c55180a30dc60e8c151ee5469e6c891a7242e06ac8595005a5b22f7c6869290980b4b645ef8fdb1aa20cbc44784ed180a40146dd8e1f1c5637f42fe8e0d1cea379c708907f1ef6439c96c8ddb09da35746c98fdb1c563b2c5ef85fd1cea384489c8e8b17de3642873d0e72342335c6508729222130163ab84ed180935766ae8be51b2135765ef8d5d211a485c7608b5f1c1636ac8728e3516be42345ef92171d822e145f18d5d1c1643946d58ef51b022cec8774e35960e317c59dcb3b1bc92d7e96c908d22722d7c9368fdb17be485c7088e750bfa38ac7608d591c6a30dc2768b511a7a3a146f28b0721d243dc1878e1d1fc134f696c8b511fb62f7c84692171c2239d42fe8e2b09da44e45af8b6524da38147608d591a7a469c61b9197106a1c145c3873b038a38748ed8c3f0ebe31bc052927114ee0c3c7f05271a0fe3dec57f8be3162d3f868f38fe102ea49c2846d13925b22f7c71a908d1d823a0c6f290e9160e3f6c7088e750bfa38ac62a8d5d186e2d949368f5f061e358c8728e0b21ee25542768e1d1fc23bb45f181751a7e49c2741ce3517be3a14741840f22723b545b28f5f16f242b496a8e0a9d074b6469e8bdf234e3a147708b652271323e2558c8ea11b) (q (ReplayFast.packedGroup 4 0x379c8e78b0b1a2e05d466e8e1e9a2f3a9c5858d1719e245a45d78a771a9e359c0c5904f190643346a88d53194e3aba949ccd116822f8484b8d0597c22f7c0568d0499bb44a47575169a2d22f8469b8cdd19a22f7c8378a7715d24a4c70285fd1ac648c47518df724724a448b592191ab234346938b3716de2db46ba8eaf1a561d5c8f2529394ee41bc57491ae96173a9c6788d17065e413c9498b0aa09f33445a08bdf112a062c1b7904f1d42356484d516997c245a45ef4d4f9d4e34dc6788d4f25b146be66e8cd117be48645b691ae96173a9c69b8cf11a9e4b625a0cbdf16822f82668cbdf19a22f8269bcd3717bd36fe5858dbe97bf2f7c8144dbf9c0a36fc62f5251a4a244ea5dfcbbf17c1473e5858be11c0a17f48e791331fba446c97f8ef4a2672f8458591331ae5337666e8be197c23532585cb0b1d4d2ee65dc8ea697772eec753cbe51d4e4b4c7088cd925d93a9e70892d301660c44989d25f262538465ef8e050bfa39d47084ea3803e067c7518ea6a5a74b4c9068d6323aa33445a09097015a3412969cbe11a992ce659c92d325ae2e2c1ab8d9aa5a72fe47014b399c3e1a9c59c520da41a4b4c8ea8e0517c2462476585fd1cea379c8be8be3255145f6668917d191e39c4701520da41a475453b90eb1c564bdc90691d514ee) (ReplayFast.packedGroup 3 0x1d0c5f04bab97563a9a5ddc8091d4d33c66788ea6977346e45dc8bbb206d46e66688b4117c246e46829096a3732f8475391b917ca45a453b8ea3177e37dc4048b0b068a2f8469b8bdf177e358c70285fd1e764a44989906b2252387c2768b2f1de22e1a585cbe123723a8c6fb8be521ca2c2a8dccbe119a22d048dc8d05212d46e65ef8cd117c23a9c5f291b92452387c8e791690a0a358c87288a7021207cc89d9109101213b47878d8b165e35b42f2823912a235c48238dff21b6457a8e7ccd117be29dc5f291b92452387c8b48e050bfa39d46f391cf25262f847538d6321ca4942585cbdf1ac629dc70285fd1cea))) (q (ReplayFast.packedGroup 2 0x2c5c5d58bb919a240dc6b1906f15d23a8c6fb8b3922d63abc07c8ea695d341bc57491ae9b7f46e46df4b8ba3722e2a751cea317c12ce65f091b916722f7a913d22717c12c5e8dc8b169d0b3a145f04cd197c233445a08b1c97f32f7c5fc8be0a5f3334497c8be09dbb2f7c76e8be097733a9c5dc90baa06f) (q (ReplayFast.packedGroup 1 0x36fc9138b8b19e23bfc7bd8cd11dba4be481b8b1717562ee46b18bbb20d23a145f8925e9ac736fc76e9227171633c470285fd1cea379c77f8f7b25f2) (ReplayFast.packedGroup 0 0xe0516623dec5fc8e029c0b38142fe8e751bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040280010000000000040440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040280010000000000040440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,114,160,175,177,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b87,b88,b93,b117,b121]) rfl
