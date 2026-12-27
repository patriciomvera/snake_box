import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473271)) (leaf 85214231748619)) (.fork (.fork (leaf 4538769) (leaf 4325653)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1030033819615609698665949691936)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 140204578660475) (leaf 4473257)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 846815668756404478836625522758)) (leaf 141304358985975)) (.fork (.fork (leaf 4276503) (leaf 99509896421429)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4325757) (leaf 438945358537)) (leaf 931005867666333555936184696888)) (.fork (leaf 4276535) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 50467438656)) (leaf 72019286728707)) (.fork (.fork (leaf 31339772813353) (leaf 141304358904033)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 40266702889)) (leaf 4260161)) (.fork (leaf 4489725) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4391293)) (leaf 128104447402121)) (.fork (.fork (leaf 4276505) (leaf 54499815)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141304224686305)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 140203907735759)) (leaf 437603017411)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 411695833851)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4489629) (leaf 133605898084451)) (leaf 439079592649)) (.fork (leaf 57105189) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 132504104607917)) (leaf 569)) (.fork (.fork (leaf 4210971) (leaf 70927023824991)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4456857) (leaf 4325753)) (leaf 653673446877058986333161201670)) (.fork (leaf 100617059360903) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 141304358969585)) (leaf 4309361)) (.fork (.fork (leaf 56548065) (leaf 4211031)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 470893077275) (leaf 443375084243)) (leaf 436126442177)) (.fork (leaf 4432411) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 123709085573325)) (leaf 52822711)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 103916265447477)) (leaf 53957525620))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1124114240803434059977488121926)) (leaf 56138415)) (.fork (leaf 4555201) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC false 18 36 9 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 472235418401)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1247920940039705221737177874552)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 708149458509379421723259224078)) (leaf 62129454227497)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 53205321) (leaf 125909316690019)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 107212249784323)) (leaf 85214231765019)) (.fork (leaf 123709622509721) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4407687)) (leaf 4522421)) (.fork (.fork (leaf 132503030849709) (leaf 4366867)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 42817151055) (leaf 57072417)) (leaf 1158785629363639204299945443412)) (.fork (leaf 31339638497305) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 1025081454921766890906921844766)) (leaf 98416693764227)) (.fork (.fork (leaf 4276537) (leaf 85218258296859)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 123709622460577)) (leaf 91819355463811)) (.fork (leaf 4424105) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4211027)) (leaf 69826572574767)) (.fork (.fork (leaf 69827243728991) (leaf 4505991)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 673) (leaf 139105067032699)) (leaf 955748349207967563039883952259)) (.fork (leaf 4325729) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54712833)) (leaf 464718308107)) (.fork (.fork (leaf 113811198697607) (leaf 141303419248833)) (leaf 5021748))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 42334217674757)) (leaf 48588161060)) (.fork (leaf 136901614297269) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4292961)) (leaf 54303183)) (.fork (.fork (leaf 4276601) (leaf 4440525)) (leaf 891386950410734484999266435112))) (.fork (.fork (.fork (leaf 4227393) (leaf 50616333)) (leaf 4358529)) (.fork (leaf 4309329) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 85214097530899)) (leaf 123710025179351)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4276581)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4292987) (leaf 861672762837914890463374573596)) (leaf 4456865)) (.fork (leaf 138003407855771) (leaf 403910255337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 11 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC false 13 27 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 66528440148023)) (leaf 665)) (.fork (.fork (leaf 40132468775) (leaf 55040553)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4391291) (leaf 762606125262424593148619816980)) (leaf 4440573)) (.fork (leaf 50601672770) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 455858856691)) (leaf 136905372803303)) (.fork (.fork (leaf 42334217707533) (leaf 29139004465157)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 42145980485) (leaf 97318390276241)) (leaf 140204578889919)) (.fork (leaf 4407711) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 134702322327605)) (leaf 51138609226)) (.fork (.fork (leaf 397735486167) (leaf 68726792429613)) (leaf 4391281))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 35736342749209)) (leaf 58384685)) (.fork (leaf 66527500738601) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 92919001391241)) (leaf 4440531)) (.fork (.fork (leaf 457201197817) (leaf 105015105872015)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4555241)) (leaf 4260105)) (.fork (leaf 48856629288) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 114909770817673)) (leaf 106114751783085)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 23641312026627)) (leaf 54680061))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4473337)) (leaf 123705863954577)) (.fork (leaf 4407767) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4211043)) (leaf 426730054437)) (.fork (.fork (leaf 106115691372719) (leaf 437468783299)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4587983) (leaf 72019286745091)) (leaf 131407143362735)) (.fork (leaf 140204578824383) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 85218258280459)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 7194383321030331514884) (leaf 119311441272983)) (leaf 4391255))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57990033)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 926053502972490749277473914934)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 478275953455)) (leaf 4522397)) (.fork (.fork (leaf 464852542219) (leaf 52631811)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 649)) (leaf 69823350956087)) (.fork (leaf 101716973494325) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(incC false 28 57 11 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 99513654517813)) (leaf 100615985488007)) (.fork (.fork (leaf 70926889525313) (leaf 97318390292525)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 601) (leaf 466060649233)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53008689) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 1138976170883411369896697168012)) (leaf 123705863938193)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 836910939368709853920291733522)) (leaf 4309291))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 14844950634499)) (leaf 653)) (.fork (leaf 1188499817268455153417153937504) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 112706183602245)) (leaf 139103053652125)) (.fork (.fork (leaf 107211712913411) (leaf 53331750412305)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4325665) (leaf 56154801)) (leaf 454248047345)) (.fork (leaf 88521223381137) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4374811)) (leaf 53332690001951)) (.fork (.fork (leaf 106113677861009) (leaf 657)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 58219437)) (leaf 4424093)) (.fork (leaf 841863304062539150880236142612) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4243797)) (leaf 4309265)) (.fork (.fork (leaf 118208171532423) (leaf 48158433)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 802244385921482852506127581188)) (leaf 45631544647683)) (.fork (leaf 1143928535577249675705230868558) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 58384687)) (leaf 4210987)) (.fork (.fork (leaf 141304358985951) (leaf 87421711769627)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 53221707)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1143923699357457876775989264462)) (leaf 58186665)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 57629541)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 58384681) (leaf 55630449)) (leaf 140200686117039)) (.fork (leaf 1158785629363652716749034520660) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 43891023967)) (leaf 45501833335)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 95115071037483)) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4391269) (leaf 52271319)) (leaf 4473301)) (.fork (leaf 47797941) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 29140078338053)) (leaf 101716973658265)) (.fork (.fork (leaf 134702591025205) (leaf 64328745918563)) (leaf 5218380))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 861672761804897222335639683100)) (leaf 58006419)) (.fork (leaf 70926889607261) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 945862961526514563876414799934)) (leaf 127008023044231)) (.fork (.fork (leaf 4473317) (leaf 140203907735783)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 55450203) (leaf 4489713)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 452637237995)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 53565813) (leaf 4473303)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 109411541508227)) (leaf 4276521)) (.fork (leaf 4211071) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 135805324288227)) (leaf 98)) (.fork (.fork (leaf 132506789404841) (leaf 127005338427527)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4292891)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 65427317923927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 47782756376)) (leaf 68727329169461)) (.fork (.fork (leaf 35738356211743) (leaf 134705544192197)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 451026428647)) (leaf 1138976170883411369896697167948)) (.fork (leaf 141304358969569) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4407683)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 118207768879239)) (leaf 50735906884))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 141303956299993)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 4391257))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 70926084087873)) (leaf 35737416605737)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 61027123585063)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 62127843434573)) (leaf 67627683438675)) (.fork (leaf 29138736029701) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4456951)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 47421063) (leaf 585)) (leaf 55777923))) (.fork (.fork (.fork (leaf 122) (leaf 136904835915945)) (leaf 871577492225609516479488393296)) (.fork (leaf 4473315) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440499)) (leaf 69827243729007)) (.fork (.fork (leaf 66526426882073) (leaf 58384737)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 4309257) (leaf 140203773255855)) (leaf 1005271996146377638875499642902)) (.fork (leaf 65424633258023) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 140202699579599)) (leaf 4506061)) (.fork (.fork (leaf 4358513) (leaf 737863646672391243276268879882)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4407727) (leaf 4211019)) (leaf 101717107974313)) (.fork (leaf 18143888236565) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53328528793617)) (leaf 615)) (.fork (.fork (leaf 4325683) (leaf 69823216607263)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4522495)) (leaf 131407277777123)) (.fork (leaf 48731943) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 136904298930391)) (leaf 4342025)) (.fork (.fork (leaf 55528894341157) (leaf 106115288703129)) (leaf 66528440295513))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 53331750395921)) (leaf 911196409186092209084383756336)) (.fork (leaf 130) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 58384719)) (leaf 86322065793051)) (.fork (.fork (leaf 53017886822) (leaf 35736342732825)) (leaf 4407803))) (.fork (.fork (.fork (leaf 54139323) (leaf 124807791796355)) (leaf 906244044492244896076461097006)) (.fork (leaf 69823216672815) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 132506252353741)) (leaf 4391267)) (.fork (.fork (leaf 100617059377319) (leaf 51129505521691)) (leaf 53002939))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 767577834835439091427274276902)) (leaf 4391251)) (.fork (leaf 112711552868493) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 34638307647519)) (leaf 135805189939383)) (.fork (.fork (leaf 58384665) (leaf 138005287166179)) (leaf 55827081))) (.fork (.fork (.fork (leaf 54696447) (leaf 53286355050)) (leaf 4473241)) (.fork (leaf 130303739076653) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 55974555)) (leaf 119307280490633)) (.fork (.fork (leaf 137997233119323) (leaf 4407779)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 141303956119769)) (leaf 74225826193411)) (.fork (leaf 6425) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 139104933028021)) (leaf 141302345244833)) (.fork (.fork (leaf 112706183635021) (leaf 137996964618331)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 78624276406403)) (leaf 69827243532351)) (.fork (leaf 99516339658901) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 411830067963) (leaf 1084492905179650891422031331382)) (leaf 457066963705)) (.fork (.fork (leaf 623) (leaf 47380054034)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1267728283084220674327277469824)) (leaf 70927023743073)) (.fork (leaf 4227417) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4972590)) (leaf 55401045)) (.fork (.fork (leaf 88521357598865) (leaf 1010224360840251973481320742936)) (leaf 57269049))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 112705378295821)) (leaf 65427317907539)) (.fork (leaf 1005271995260933923337441165334) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 67627683438643)) (leaf 124808194449539)) (.fork (.fork (leaf 70925010313297) (leaf 1262776220732490710621275799678)) (leaf 681))) (.fork (.fork (.fork (leaf 861672762837928402911926779932) (leaf 673482905652448238364382052364)) (leaf 599)) (.fork (leaf 935920755438411884356153589818) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 18 36 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4243755)) (leaf 4243763)) (.fork (.fork (leaf 96210421899303) (leaf 5021876)) (leaf 4301323))) (.fork (.fork (.fork (leaf 460020114175) (leaf 58384753)) (leaf 53332555767885)) (.fork (leaf 68727060930605) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4292929)) (leaf 47235773)) (.fork (.fork (leaf 42686259806) (leaf 1228113899115955198962762645616)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4358445)) (leaf 30238650343447)) (.fork (leaf 16079734143533146123) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1208304440340565946931072008296)) (leaf 5014110)) (.fork (.fork (leaf 54663675) (leaf 66524279119897)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1257824460501553204927940493436)) (leaf 4456879)) (.fork (leaf 123709085556881) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 140204578824415)) (leaf 105015105675311)) (.fork (.fork (leaf 64328477483107) (leaf 56924943)) (leaf 4424141))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 30239724216359)) (leaf 53331750412365)) (.fork (leaf 593) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 17044242358287)) (leaf 635)) (.fork (.fork (leaf 136905372803241) (leaf 97318389293101)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 881482221023039860632889884708)) (leaf 35737953542169)) (.fork (leaf 911196409186092210184164016208) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 123708011454623)) (leaf 4407731)) (.fork (.fork (leaf 141304224751841) (leaf 141304224768237)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4325659) (leaf 4538849)) (leaf 53942691)) (.fork (leaf 931005867408065628105368862776) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 467671458581)) (leaf 35736342732817)) (.fork (.fork (leaf 130307497500845) (leaf 58039191)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4506097) (leaf 35738356146207)) (leaf 629)) (.fork (leaf 132503030833297) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4522393)) (leaf 139103322218701)) (.fork (.fork (leaf 4473267) (leaf 53975463)) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 4374827) (leaf 53332287348821)) (leaf 70926889394241)) (.fork (leaf 4243835) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 70926889607277)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 17043571204103) (leaf 12644987756547)) (leaf 55433817))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4276489)) (leaf 133605897429091)) (.fork (leaf 58022805) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 4555259)) (leaf 48934106603603)) (.fork (.fork (leaf 4391295) (leaf 4260113)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 67627817787491)) (leaf 95115071070253)) (.fork (leaf 101716972740661) (leaf 831958574674831012416107118608))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4571553)) (leaf 105015105904807)) (.fork (.fork (leaf 134704738771141) (leaf 53332555702301)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 4374829) (leaf 66524279136309)) (leaf 985462536780692576485103419406)) (.fork (leaf 95117218521101) (leaf 390084141765)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 441898509007)) (leaf 87420906365063)) (.fork (.fork (leaf 58384725) (leaf 841863304062557166928214392852)) (leaf 56711925))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 112706183602251)) (leaf 807196751205625974773244248070)) (.fork (leaf 4432411) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 43354087511)) (leaf 4358505)) (.fork (.fork (leaf 4227337) (leaf 1109271653573455062323789299776)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 154) (leaf 57809787)) (leaf 70926621139049)) (.fork (.fork (leaf 95115071037453) (leaf 58384767)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4465183)) (leaf 50796579)) (.fork (.fork (leaf 51407077454) (leaf 4465183)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 51809779796) (leaf 1138976170440675999679115264076)) (leaf 127005875314855)) (.fork (leaf 437334549187) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 116008879808643)) (leaf 4227373)) (.fork (.fork (leaf 140202833862871) (leaf 62125695688749)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4538837) (leaf 139103322218709)) (leaf 4588001)) (.fork (leaf 96214716899371) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 50436087)) (leaf 58384717)) (.fork (.fork (leaf 4391239) (leaf 931005867666333557036501762104)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53926305) (leaf 62126769446957)) (leaf 49930502200)) (.fork (leaf 88521223397517) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(monoC false 19 9 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 683387635040034771392100712452)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 44964896879) (leaf 4243781)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 467537224469) (leaf 990405230067978467210733617168)) (leaf 4342049)) (.fork (leaf 131403384741935) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 68725987057749)) (leaf 99509627953173)) (.fork (.fork (leaf 4473321) (leaf 135805726941411)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 56367819) (leaf 406997639919)) (leaf 579)) (.fork (leaf 58399683) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 26941189365801)) (leaf 141304358772929)) (.fork (.fork (leaf 4374801) (leaf 4555261)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 727958917284696616160911966214)) (leaf 53330676293649)) (.fork (leaf 464449839883) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 931005867666333557035696324664)) (leaf 35736342749201)) (.fork (.fork (leaf 4530727) (leaf 4243805)) (leaf 4506087))) (.fork (.fork (.fork (leaf 58384741) (leaf 15971647750865510403)) (leaf 136901614280857)) (.fork (leaf 55530505150469) (leaf 51517563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC false 15 30 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 22541666230281)) (leaf 4424149)) (.fork (.fork (leaf 57056031) (leaf 1049843277800703140339202981928)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4506059)) (leaf 53554823278)) (.fork (leaf 53332689936415) (leaf 65426781003799)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 53330676293661) (leaf 54843921)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 57285435) (leaf 425119245087)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 432904823479)) (leaf 69825364418591)) (.fork (.fork (leaf 67626206978075) (leaf 46173003905)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66526963769429)) (leaf 51944013910)) (.fork (leaf 123709890896077) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 141303956250849)) (leaf 55253571)) (.fork (.fork (leaf 53795217) (leaf 136904835899561)) (leaf 4210983))) (.fork (.fork (.fork (leaf 4440523) (leaf 445120127705)) (leaf 18144022437905)) (.fork (leaf 58384761) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(incC false 27 54 10 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1247918824308831417896466317432)) (leaf 132507057627309)) (.fork (.fork (leaf 48930482233353) (leaf 53025075)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4358523)) (leaf 425253479199)) (.fork (leaf 45636067449) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4309289)) (leaf 46732801122309)) (.fork (.fork (leaf 444985893593) (leaf 99517815234611)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 625)) (leaf 55056939)) (.fork (leaf 655) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 679)) (leaf 4407759)) (.fork (.fork (leaf 136905775554777) (leaf 69827109511223)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4563499) (leaf 66528037642341)) (leaf 4342043)) (.fork (leaf 58384693) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 16084238292916330507)) (leaf 70926620958785)) (.fork (.fork (leaf 4292907) (leaf 55531042086981)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 50075595) (leaf 577)) (leaf 473980461859)) (.fork (leaf 91818818592899) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 17 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 827006209981051255601953849358)) (leaf 35738356211759)) (.fork (.fork (leaf 138003407790235) (leaf 4358443)) (leaf 4456945))) (.fork (.fork (.fork (leaf 688339999733990169691568619526) (leaf 4473305)) (leaf 4587989)) (.fork (leaf 134706081079523) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 43433863553039)) (leaf 4407703)) (.fork (.fork (leaf 4571573) (leaf 4309347)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 67626072694811)) (leaf 96214716899343)) (.fork (leaf 4506031) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 69825498701903)) (leaf 4309317)) (.fork (.fork (leaf 4424177) (leaf 1208304440598833875863278780520)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 455724622579) (leaf 911196409186092210183895384112)) (leaf 130304007577645)) (.fork (leaf 53823291506) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 53385567)) (leaf 70926889607285)) (.fork (.fork (leaf 4522423) (leaf 53332287348761)) (leaf 4342113))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 461630923525)) (leaf 103915996749877)) (.fork (leaf 55073325) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 54893079)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4440501)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1049828770395719859609753681960)) (leaf 106114751766673)) (.fork (leaf 51353703) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 46977351692)) (leaf 52229017165851)) (.fork (.fork (leaf 124802288099427) (leaf 66528305913909)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4440571)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 62129722662957)) (leaf 139100905971885)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 643)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 76424849481731)) (leaf 469282267927)) (.fork (leaf 4358441) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 7147429601283)) (leaf 57088803)) (.fork (.fork (leaf 99515801968661) (leaf 112705378295877)) (leaf 53746059))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 85221748859011)) (leaf 4391287)) (.fork (leaf 4325725) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC false 24 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4505987)) (leaf 455456154355)) (.fork (.fork (leaf 51173457) (leaf 138005018534011)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 52828443) (leaf 1109252612881106658073752371264)) (leaf 639)) (.fork (leaf 53330676293663) (leaf 50452473)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4555249)) (leaf 57645927)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 58384705)) (leaf 4276563))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 46574649350)) (leaf 111610833232003)) (.fork (leaf 132505178595533) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4538781)) (leaf 434515632827)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 140204310323383)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 45099130993)) (leaf 663578176264681548157429039108)) (.fork (leaf 22541129293829) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4391277)) (leaf 40669405231)) (.fork (.fork (leaf 57662313) (leaf 33538661785629)) (leaf 4522493))) (.fork (.fork (.fork (leaf 450892194535) (leaf 105015105904783)) (leaf 96218475782191)) (.fork (leaf 140204713140347) (leaf 1064700371882249584611865968686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC false 19 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95115071168557)) (leaf 80814775779332)) (.fork (.fork (leaf 55614063) (leaf 112707257475149)) (leaf 4506085))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 85222151577731)) (leaf 4407743)) (.fork (leaf 136905775308983) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 72019286777859)) (leaf 137997233119347)) (.fork (.fork (leaf 96214716899367) (leaf 56515293)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 130306155323469)) (leaf 250)) (.fork (leaf 583) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136905775440055)) (leaf 4301323)) (.fork (.fork (leaf 4292909) (leaf 22541666164741)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4489723) (leaf 1084509830141125496230477217846)) (leaf 1188499817268446144018875940960)) (.fork (leaf 52212482138) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 95118293082253)) (leaf 69823350956063)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 140204577906811)) (leaf 4440451))) (.fork (.fork (.fork (leaf 49796268086) (leaf 34636696870927)) (leaf 69827243728959)) (.fork (leaf 1223161534459014884902752075886) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4538829)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4342109) (leaf 990414902064898750246649167888)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 39058595863)) (leaf 4555181)) (.fork (leaf 688339998553290462583100424198) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 53689057392)) (leaf 54494462076)) (.fork (.fork (leaf 453979579121) (leaf 464584073995)) (leaf 4538755))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 22541666164743)) (leaf 105015105904687)) (.fork (leaf 1228113899115946189564484649072) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4374793)) (leaf 4210967)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 86322064891931)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 52642485)) (leaf 407131874031)) (.fork (leaf 693292364427837485998026178580) (leaf 405521064685)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 42280214599)) (leaf 140204578857083)) (.fork (.fork (leaf 4473239) (leaf 7129)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 400822870753) (leaf 16084304263614980227)) (leaf 452368769771)) (.fork (leaf 4424129) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC false 15 30 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 133606166782051)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 49108821) (leaf 117110136348821)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 51133264076869)) (leaf 4530727)) (.fork (leaf 35737416622125) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 461496689413) (leaf 4292877)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 54352341) (leaf 58384671)) (leaf 52231030431771)) (.fork (leaf 96218744217647) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 51337317)) (leaf 68726792233005)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 118211393151111)) (leaf 4342019))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 140204444672215)) (leaf 396124676821)) (.fork (leaf 4522431) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 127004935774343)) (leaf 47978187)) (.fork (.fork (leaf 140203907735727) (leaf 138003542139035)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4571561) (leaf 457335431929)) (leaf 671)) (.fork (leaf 4506001) (leaf 4456937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 38521659407)) (leaf 52883652708)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 72018481422339)) (leaf 4358451))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 88521223397525)) (leaf 43432789811215)) (.fork (leaf 139103322218653) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 53614971)) (leaf 138005018599603)) (.fork (.fork (leaf 469013799703) (leaf 137997098901595)) (leaf 55024167))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 87421577420827)) (leaf 53332287299617)) (.fork (leaf 4538777) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 911196409186092210184164016176)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 123709622493337) (leaf 443777786579)) (leaf 51533949))) (.fork (.fork (.fork (leaf 53598585) (leaf 70926621089889)) (leaf 87421443301511)) (.fork (leaf 4588017) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 51697809)) (leaf 134702322458677)) (.fork (.fork (leaf 4587981) (leaf 871577492225609516479219892256)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 48453926946) (leaf 127005338443943)) (leaf 112707257376845)) (.fork (leaf 4555177) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 226)) (leaf 56531679)) (.fork (.fork (leaf 135805190037703) (leaf 4260209)) (leaf 4309293))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 50064736314)) (leaf 120407194820635)) (.fork (leaf 443643552467) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 137997233135739)) (leaf 54876693)) (.fork (.fork (leaf 58203051) (leaf 132507057823917)) (leaf 4227441))) (.fork (.fork (.fork (leaf 50976825) (leaf 92919001325703)) (leaf 4456953)) (.fork (leaf 53959077) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 96216999387271)) (leaf 99517413531813)) (.fork (.fork (leaf 130303739125805) (leaf 123705863938201)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4260137) (leaf 118209782145159)) (leaf 461765157637)) (.fork (leaf 4588027) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 101717107974297)) (leaf 56171187)) (.fork (.fork (leaf 408608449269) (leaf 4456849)) (leaf 4555265))) (.fork (.fork (.fork (leaf 4571585) (leaf 4563499)) (leaf 4440493)) (.fork (leaf 70926084153425) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(incC false 16 33 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 123708011454621)) (leaf 473846227747)) (.fork (.fork (leaf 4407791) (leaf 408742683381)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 50198970428) (leaf 52451565)) (leaf 50632719)) (.fork (leaf 14844279480323) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 70925010329689)) (leaf 645)) (.fork (.fork (leaf 92918464454791) (leaf 4374849)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4374835)) (leaf 50993211)) (.fork (leaf 141303956250817) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 123709890863261)) (leaf 24740152582149)) (.fork (.fork (leaf 22541129293831) (leaf 106115557138605)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4440477)) (leaf 4522491)) (.fork (leaf 641) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53332555735117)) (leaf 50333204542)) (.fork (.fork (leaf 647) (leaf 70926889590881)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 38790127635) (leaf 2163392811492445440261135065858036871672676356)) (leaf 123709890928845)) (.fork (leaf 4497955) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC false 16 33 9 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(monoC false 20 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 132506252353681)) (leaf 80823433846787)) (.fork (.fork (leaf 4440533) (leaf 121510330736797)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 4227425) (leaf 26)) (leaf 99509896388659)) (.fork (leaf 56187573) (leaf 51714195)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 127008962797667)) (leaf 132507192058031)) (.fork (.fork (leaf 70927023349823) (leaf 4276569)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 476933612333) (leaf 454113813233)) (leaf 1109271653573455062324326301760)) (.fork (leaf 132506789388457) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 460154348287)) (leaf 96217938911367)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53762445)) (leaf 4325657))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 69827243663455)) (leaf 141304224555201)) (.fork (leaf 137997098901619) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 70927023743041)) (leaf 4588031)) (.fork (.fork (leaf 127008828317795) (leaf 4489665)) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 139104664461493)) (leaf 140204444672231)) (.fork (leaf 4276533) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC false 26 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1134023806189564056888371396682)) (leaf 35737953558581)) (.fork (.fork (leaf 136901614280873) (leaf 68727732084829)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 48722395174)) (leaf 140202833862815)) (.fork (leaf 4571549) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 13745036271621)) (leaf 68725718556749)) (.fork (.fork (leaf 62125695672361) (leaf 1158785629363652716749034913876)) (leaf 172))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4227369)) (leaf 926053502972486242928262037558)) (.fork (leaf 405386830573) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 131404458745903)) (leaf 114912724033613)) (.fork (.fork (leaf 120407060602907) (leaf 4268551)) (leaf 54335955))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 123710025179345)) (leaf 4210999)) (.fork (leaf 136904298930329) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1188499817268455151218130681952)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 575) (leaf 473711993635)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4424185) (leaf 70927023808609)) (leaf 85218258313243)) (.fork (leaf 50059209) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 124808731320451)) (leaf 54532587)) (.fork (.fork (leaf 42682916941) (leaf 1064700371882249584611597336622)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4506029) (leaf 53332690001999)) (leaf 46843117578)) (.fork (leaf 4235779) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1158785629216065251710269030484)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 50812965) (leaf 1105924)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 43756789853) (leaf 469148033815)) (leaf 4325755)) (.fork (leaf 83022322917507) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4571565)) (leaf 4276567)) (.fork (.fork (leaf 4243837) (leaf 4588033)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 140202833862863)) (leaf 445254361817)) (.fork (leaf 631) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1238016210762704572061983604852)) (leaf 443509318355)) (.fork (.fork (leaf 44) (leaf 4555257)) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4506083) (leaf 56875785)) (leaf 455590388467)) (.fork (leaf 70926889525345) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x344614b82349a1f2544686c9bf046934266668ac717962f1c15b81af0e9a334a685cb4b1a162d246108c251a121a4a685cc231519342667f8767052229bc3048aa89a0f331c4a38abf169a2d2c03d843b133614fc5468853084226e422d4d059692124401e8cf896472c8c1374d038c9a183c24d8ba10082103c16d834b02c231dc2b582349a0327cc34182f099ff28cc67f8b05160e266c29f809b09c133fe66389470236214c04d899b161614fa67ecccd158e0adc0d7874d19b133ee6798cfb0b3a29bc30488fd19b62aa4148809b184a14fa67dccf311fa2d1c67ccc210d2533ce375824519ef232c1488a3319ea33dc5838b0b19e533de67b83190fa6232c1c18291151a026c5fc853e99ef046c2708947198e2c144cd8bf317ea14fc54686b507061f4a67acb09161a33ce55f8cc7133633c6429894699df0cf4207849a99db15ac42e4ceb92a219344df885d19c933a622d853e99cf064c27586b90ad6339620b8c710469338e149807c99c328b466e4cdf8d6233763f6846c99b7336c5a28c231519336e610869299b3328c6538cd7890e2f0c3fe4cd5978a2f24669c48719421ff2668ca5d199f2764666cac70745332e0778cc993f2243c1fa8ae8998f1cec3114cc58eaa16ea661c3a90b75330647685ba997f16242dd4cbd836216ea65dc66b0b7532e615c85ba996f1fec2dd4cb5890216ea659c0450b7532c654e85ba995f1c542dd4cad84f216ea655c5bb14360792654c5bb06020792653c5bb098e0792652c5bb12620792651c5bb03d60792650c5bb07b6079264fc5bb092e20da64ec5bb01c220da64dc5bb14ea20da64cc5bb0de220da64bc6190d3d325612e869e992710cc34f4c9180e21a7a647cab70d3d323611b88369917013c41b4c89954620da643c8c5106d32162aa88369907289441b4c818d4e20da63fc30b106d31f63c3883698f720dc49084c498f320dc17784c498ef20dc41384c498eb20dc54884c498e720dc38384c498e320dc45784c498df16ec105810298db16ec1f8810298d716ec00f810298d316ec573810298cf20dc41f83d498cb20dc26683d498c720dc08683d498c320dc49a83d498bf293c34f4c5d86ba1a7a62dc8a10d3d3166295869e98af058c34f4c5593121a7a629c6110d3d3146128869e989f1e8c34f4c4d88521a7a625c0650d3d3126208869e988f1a7c02182fe988b1a7c1ba82fe98871a7c2a582fe98831a7c31982fe987f1a7c13b82fe987b1a7c3e182fe98771a7c04382fe98731a7c50c82fe986f192c0814c35804a040a619c77f020530c61e18102985f245c0814c2d820614dc4974c2b8206265c4974c298206186c4974c278206097c4974c25820610d44974c23820601cc4974c2182062ae44974c1f8206210c1ea4c1d820613441ea4c1b820604441ea4c19820624ec1ea4c178eca1a7a60ac3b50d3d304e47d869e98230f542cd8102981f0f540e08102981b0f544f58102981725141ea4c098ba20f52603c3f307a9301601083d498071dec1ea4c01877e0f525ffc90d07a92ff61ea899100012fee1ea825900012fe61ea842f00012fde1ea806d00012fd61ea872d00012fce1ea839300012fc628681e497df05140f24bed92de07925f5c5fb03c92fa611881e497cf10540f24be5809207925f1caa103c92f8638c81e497bf022c0f24bdd943e07925edc6a303c92f6618281e497af20f40f24bd5899607925e9c1e515f616ea5e8c1e50f1a16ea5e7c3cd03c92f360f28a0d0b752f2e0f282f50b752f260f284bb0b752f1e0f28a970b752f160f2836f0b752f0e0f288b70b752f060f288cd09892efe0f2856509892ef60f2819109892eee0f289bd09892ee623382fe976f02ac17f4bb594920bfa5d9c6c505fd2ec619682fe975f21ac17f4bad940a13125d5c69109892ea617684c4974f131429e8836974b131431088369747099c2624ba1898a0aac41b4b9f83ca05944974b9d83ca262c4974b9b83ca184c4974b9983ca094c4974b9795b60bfa5cac19905fd2e4e4e182fe9723195417f4b8f853e0bfa5c6c7df05fd2e2e23282fe9713290c17f4b878d820bfa5c2c32705fd2e0e43182fe97030bfc044869e96ff0bfc50e869e96fb1a8417f4b7b85fe0c0c34f4b7985fe20ec34f4b7785fe041c34f4b7585fe16f434f4b7385fe07b434f4b7185fe002434f4b6f85fe2be434f4b6d85fe03f434f4b6b89260bfa5b4c5a7125d2d9e0e8892e96cb27ec4974b638d1224ba5b0c81d125d2d7e255892e96bb03c44974b5b8f5624ba5accab5125d2d5e398892e96ab0e544974b53925e02a40814b51925e291c0814b4f8d8624ba5a6c92f10d2040a5a5c92f0256040a5a4c92f0bbe040a5a3c92f0802040a5a2c92f0062040a5a1c92f15a2040a5a0c92f11e2040a59fc92f0b22040a59ec92f0a72000259dc92f02da000259cc92f1332000259bc92f0c3e000259ac2ff06fa1a7a599c18705fd2cc64d882fe965f18fc17f4b2d85120bfa595c44f05fd2ca60008a29125d2c9e00086ad125d2c96000830f125d2c8e0508000964328f40004b1f8d76000258ec02900012c6e3a7800096330e940004b1791d6000258ac00112d60f52589c0010bea0f52588c22900012c3e00088bb07a92c3600089a907a92c2e000863107a92c26000844107a92c1e000808507a92c160008a1707a9) (q (ReplayFast.packedGroup 6 0x37be6f7834b194625d43078e9d090d3a9640888869d470cdc3b34ea18306023c2bb82c909ee1d6a636ccab18da0d2a71bc57709ed39fe3ad8e7e9c7b33cc71e8cf71c6e209274fcdeb0c1e3a76332849b0a0a1db274dc79f0fb13a6624d860e9c6738cc5044e979b3e25b271bccf51c6e0f2267acd6f19e93a561fe83289d2705d404089d299bf36f466f4ce1950e2aea5f4cbe917e2337e22b87cf19be059c6704e919ba208aa747caed1d1b0c8467ec1931ccf399c16d8cd18082334467e833c9d17376c3384e898cb6052c27b8e878eb61ffa742c491076e0cdc738ce710cbd3a0e3ad84371d03196c27b4d0f9a1e24640264e7f8592023a667c40f199e033a73ec9f7113539ee32d84f70eb60b240474e798b4a1cca73bca9f1b0a1c5a73ac82b116139ce537859d09fe274c738c081126e05d442285b3096d39be25b8175010132761fe819498db32942438cef92ea3334677860e9c6b38d41594c1f983e319c6368c9d03dd39b609189fe9cd71fbc07d8629158139a642e85aa9ccf05844ba4e65832a0ff41e34e639bbe1392730c6971cbf2a4c136874108e233ca72ecabf1335396e6f484ff0fde2b0431480fb1412044c3e5823b0bfe18f42698845079616cc41584b7116205d421f8081034e197c52b8337007a1d9c2488a6f02ae182466d89b919d22a3455482911c520c2272cc183011e272c2468e5792b223d272ac5a503cd394e1e789849ca3149c0ae4e2b982a38aa727ce1f0c1539366b781e09c970aa4724c93703f621144924e419c822c144cd84e119f613fc3f78ac10c5203ec5048113126d391e5e884449c8b252c5ba831c9c8716e460182fa9c83331c4a3811b19f613fc3f78ac10c5203ec5048113126d38fe6fc8a8c9c7b29bc2ce84ff1c771fbc49b8ac1022618a450480fa9a272c1c58289370226282407d862915821fbc27f8cfb1a261384321899b0d6a38e65f9853e9c6f0acc71acac10c5203ec5048e33822624da713c877051e198c60a8d71075e1c3471381e09c07380c5804e2787ae389c0ec4e319c46261267acd97125533a65878ce919e938be6ab831b10ca10f266dc72108421824537876719b538766e08c4f02be3872716c663125538ae38681d89c532fdc5fd8cfe9c4f27dc1004e0f982a0db47128e0f140d389660a8c9709ba0db444c4e23879e2c02710cc4f182a31946308a071c1e260a70fc88314e138760d2891a9c37057429386269c3308444a78a830f6e15ea70bc7891c2b0ff42394e138c0a3372708c9f707c1383e538888315ed38362d285c49c171c3444c4e09909a3372703c883045d38163db899d150627dc4a783e1042235ec3474e03879e0052700c3e70a4e00326ffcb01079e2bba6fecbfd17f62a345878cf50a7e116c66d89b90ece1c846fdca6f0c1137e6554829099e7075c4b081c319e537de63a8c79082e08d44df81229beb121c1a58ccd1be70cf42074df19bd61ff2676cc7518f233b26f7c2b7067a103c24d860f12e937b62828665090d37ae563874c999b33340d74ccf999e030a6f4c8fd19e533de4c08cf69bcf1cec4e74cdd855a33726f2c0b714a5378e36683329bc321cc27c4ddf8262256a6eec5e70445376e20480389bb32b643b04dd7876623e26eac599037d374e4f486789ba30b3c4014dcf891e036a6e6ca6b0dcd372e1a788909b93146c0a84dc7883a01526e2c37f118d370e2ae81889b8326cc3204dbf851a1f326dec455012d36ee08c89409b7317341044db787da006a6dacae50ee936ce1dd89069b63168c0e74daf93e61a0a6d6c2df102d36ae25080e89b5307246704da793de33826d2c67b19c1368e4068ce09b431cec3e44d9f99c211ac34f4d9d99c202cc34f4c5f98be33826cdc5e319c1366610f8ce09b2f10146704d95806a33826c9cad519c136463ae8ce09b1f0ec46704d8d91ee33826c5c59519c136260dd8ce09b0f0c446704d8599c2212466f4d8399c2135c66f4d8199c2045c66f4d7f99c2172c66f4d7d99c2081466f4d7b99c20fa466f4d7999c2005c66f4d7799c22b8466f4d7599c21dc466f4d7399c20ee466f4d7199c21fd434f4d6f99c211dc34f4d6d944e33826b5c6a919c135a61868ce09acf1cec29883d49acb1e6c66f4d63884a337a6b0c05d19bd357e5558cde9abb1c8c66f4d5b870a337a6acccdf00760bfa5cbcb9719bd355e66f876305fd35565368cde9aa71ba466f4d5186a2337a6a7c89319bd353628e8cde9a97054c66f4d4992fa337a6a3c24119bd351620f8cde9a8733843bb8cde9a8333841de8cde9a7f242466f4d3d99be1a146704d3b99be20646704d3999c2128c66f4d3799be03ac6704d3599be2a046704d3399be1be46704d3199be14bc6704d2f99be2acc6704d2d99be0b5417f4d2b99be201417f4b6b96d6337a694ccdf05d63382693c4b319bd34965448cde9a471bfc66f4d2186ca337a68fca6b0dce03fa68ec7eb12b223d4246808e9a3722241844d19802a345e1e7857499a333446668ac7008217cc19e834b056e06bc3a68cd49a2733cc2ce88fd14de18245548cda9a2b25d437e85ab1a1a31ec63c8c750c1e126c68a8ccd158e334463d8c79056e06bc684874d06f63354258834b078a17cc27582db02c2344a68ac33d0082103c16d834b02c22e84676c41719da08d2689c56b046934364a88c791a19) (ReplayFast.packedGroup 6 0x5d4040865f13a60cdc1e48cf90c122aa4321835b0e05339677a80d511ea25643f58abb1d5a2f4c6728585056e0cf44ba8d0309d60f1475d84370cb613dc3ad82c9011d3ab65e68eac99cb3bd406a88f512b21fac55d8ca91dda33941bd8a8719d616aa669ca5f0f8e2df25abc99f0a8a0cfc23d82a1115a09ac03e8b5d16ae2d3a685c62d0a89339677a80d511ea25643f58abb114e27fc4ba8ca706963d3c2828adf14f21e7c6724ef5926e08ec31e88450b6612dc0ba80810cbe075c19b8e61189a312c6288c4f16fe32a45e98ef51c6a342c42083c90a0a33647a78cd306f625d477f8bf7157e0c242ff87cb1a260d6c3814eff9dfe3bf411d863d1d0a055c66d89b919d22a3471a83c91a962dac6ab8e4119fe1f2c1488f4900a617fc55487030dca0c243048f550b2631e42f080b10e6a0d8c4ff8d110f3e20444438219176201f42a08a5f0f8e3d3429f835b157e33fc74281571e921c0c663894708b6214c127899a9a1724dc11d863d108a16cc25b81750102197c65483371a16312c71a83c9189e2fdc55f83090bfe1f2c689835b0e05342e7208d0b0f960dec02985ff0dca0c242c985e101621cd41b18df713fd3d6e4538aba9eb31fac4ac4f5796d609ba7aac4e319f1333e667834a9caf03543f58e569ea7342c49b83370cbe02040ba84b70b66211431e814b06113b0637e84370cb613dc3ad87ff19522c4c184814b03ae18f472087cb0bfe035447a89590fd62aec543837b1a163b0449b4f519b92318c63283389e9f2f1c5e58cd29e5b36ec7964e0b9926382a7a6cb2516522df27a5cb4719f204d43f78ac10c5203ec5048113126d3d2602b8561031a33a42108a8c9a1b193427583c501ea09840d1832f006619d44bc88890ffe0c243ad8d0d09ee16ac32d86fd086d3d1e08d84e1128e266c5828cc69e8b2e847a1cdef19ab33bc6f84cd999aa33627a0c7d708713cfe2ff82869d83211419b85b31cdf39bc32f4cf994de1d9c67c4de99bd233e2676cced1d82343279ecbb107fe047a6f9cc5f1b82246a684cbcd1a1237cc1a54f3b847618f279ccbf71c82075a79bc0831a76238a66bcca9194a333615b8ccd1bd6335a79ace61126d3cce64e87889e63149c1f34f2f9c0624aa796c8c919e9338e5cb8dc1170a353c2798ce29e5712fc6be8a109e5336ec46483591e3d3c866e08d571e413c9e00682e302ba3c966ef8c9305ce029c5564f239bbe324c1738a4115593c864a48d4d0c493c7e6b7892b1c06340278ec9af10813c6e15b86d89e33317c347816f12353c5e6cf84dd192e25b278ac36115ea31f2789c1a714ad3c466e08c5f123610342d74e83879e24a268dc37b1d1e09840d1832f006619d44bc8d1b0ffe34547414cef9942329c2438cef06953c3e21c87d706d1394e72989289e1b0ff41c44ced98f633b41a54eef989a06947774f0b9b82317c2bc80a705ce16bc5568f099ca20032783c4ff1bd21a4a782cd1715dd339e5d08ce69d87340c7614e9f98a630a461581a51dde0f1c5778361094e22945808d670cc633d2655c9751956183c74f849a9d5b2f147564e93896e3a4c1e44f0387fa035a74fcca91d3e2f0c5e287fd069637ac636c40f056e0cf274fce9f18d93ae64a889bf0fb208d463b897506963ae43cf4f019ac62bf2688cd1104253bf65f98bfb1df93bfe5fa8bfd1dfb3b347204efb8a0a11e433288e919ad37de4ba8c7b18f2084c3b6849b0c1e37da77ccdc704b537de6fb834b15be08d453c8ef78f3e0a5a77ac23b135e0a1c72085ff17ee0c22779c33f00162f3a778c9510b5538263028e089ddf317c6e0860d12353bb666c849b0c1e25d275dc6fd096216ac1bd89511d761f62775cdcf07b13ba65d08ce7078a1bf425885ab06f63a7c6754ee79b9e2bf2772cba3179e1c0431681f09dc716940fb4ee18ab2210276fcd0d0b553a2674483089dbb37843f94edb8cb621bc1414e999d3225d276cc937108a16ca76bc0cf090e333436c4ed59c2a1bb2769c65b09ee1d6c164808e9da317e41e780de9d7732a465587fd069625d4474879f08f23aea767c5050ffa23a423c4cd98b0a0adc19e876d081e14141a584790cca23a466c4ec389d633f4326841718e63b0a75ecdef0c9a13ac1e286fd096216ac1bd89511d7a1f62733c525188e056a759cdcf1d6539862e38e609cbf076c72f4e8d9d1a009a668ccd10cfd33ce1598cf299cf399c6734e8f9d1e0ba267eccfd0d7137f6733856a99a716146694eb59d6a25a26fbcba11bed33b67338ba119d939ce53c8adf069538d611d863d09a60f2c41588b1087e15fc71a8e73066e1f2c30485ff061238a46fc8dfc9d9b0c24765c5ff0f953b261e785f89d8f2374762c52700052f8e6ec875f17c60882761c34b12ea3b062078e989d7f379430a4ebd994a32ac243834b12ea19943cf8ebb8a0a3ae656f8a789d1310dc7444eb791ea123275ac7fd11d21fda759cbbb177e0012758c17307ad307e6e68c1e9c6b38d46794eaf89b6197411f4e9f9792329465484870ffa3a7c4ba4ead914e27fc5d08ce517923ab42d58a8706f6329465484870ffa25d4474879f0fee29e44b4890299cb084c3ec829702463392756ccd50a0a1db424d8ba119d6183c4ba4cd58b0a11e433288e919a93aae2828cd388f219944748cd29d530b8c36d4ea79b8e1eba74ec3cf1489))) (q (q (ReplayFast.packedGroup 6 0x419e36f8994a0cb1b7c22350638dbe20c2830c6df0abd417e36f86d2a0bb18e41ee8bcea0b718e400e8d3e9c8f18e413f8e46a0b318e457150578c7220e282ac6390e49414e31c8a22a0a32094248852099ef20945378cf69e8f2a34381842103193ab654687031d5a3d1a827c883135632b2826c883002631f2825c8831456361a824c8830bee3122823c8830df6359a822c8830991410e44181d2a083220c38e503f857a3dea81ecb031ef540ee4608e46a073060472350378f26391a81ac109179d40ce0f88bcea06316fc5e7502f896a2e8a816c3731a7d40ae13d8b7ca053110c5be50278a922df2812c9a71ef9408e4e28b4ea04306745a7501f8ae62d3a80ec4ef1e19406e4aa8f0ca03305ec656501786ee32b280ac54f1959404e0698146a02311446c3500f80c63f3a806c0991625402e3438d66a013240c53c5007842627fa802c8f501a9400e09a83b6a00312440ab4fff836e120a7fec971118533ce5608cf29ff315847fc4ffb93723fe622d8cc69bef37646fb4e219b5e3882792cc511e493cf66ef8f3c9e03373c7804dd19ba222027fbcdcf00093fd66e984a49fe7377c5564ff19bbe1e727f7cddf0e4d3fb66ef84269fd7376403f4fe99bb20e626e4cdc906713f9e6e485009fcb372443c4fe39ba60b827f0cdaf140d3f7e6d786949fbb36bc4914b35966a156a694cd2910453f6e6a080dc9fb3372c3174fd79b6e108a7eacdd30ca13f4e6e9829a9fa336f40a74fcf96a623427e6cdbd12f53f2e6de86009f93378c2c04fc79b9e15427e2cd9d04213f0e6f188329f83373c45f4fbf9b9e05fa7decdcf06f13eee6ec873e9f73376446f4fb79b6a11a27dacdb5015d3ece6ec857a9f6337440934faf9b6a1b1a589cb1309bd3eb66f18ac29f5736f40c54fa99bc61a727d3cde302013e966db89009f47376456b4fa19b6a0d1a7cfcdd904413e766ec85e49f3737642034f999b9e07a27cbcde307393e566f187449f27350c47f4f919bbe047a7c7cddf0ba93e366f2842a9f1737940334f899bca26327c3cdd90ebd3e166ec80369f07377c42b4f81974a24727bfcdaf13993df65a989109ef72f4c4424f799b92202a7bbcd7101253dd66ef80609ee736ac2d04f719b5e0762786cbd315993da66ab8f689ddf2d4c2ab8d9308de06943068eef11a23c341e34ccd98be333271ecdc11c793d5e6dd8f569e33370478c4be99b7a2fa267acdbb19e939de6e78e769e57378c7954f6f9b6a3d3a723cd591c8d3cde6f18f369c8b377c7224e1d98be3872796cc551e593af67748ebc9a27344c21d4f6d98be364c6664f6b9bbe0e1a707c5291b5e319463086d11c1d3aa60c189cb12b13c5e5e88c6518c2389478b8ea909293da66e0807d055e18927b3cddb10d933e6674860919f20cdc0eb4f659b7a22327b1cc5d0e1a30546804f619b7a1462716cd6f1b760a3c7164f5f9926260a7aecaef1e9b0f3c4004d1192ba2e147904f55909e399a71cc29d064a396a72ec55312b21ec43f54b0b9b9204e27a3c6b5063213847a38b0b160e39727a3ce391e8d3c4e41588b1087e3c4a6fcc033065e335e0d18ce784c23a3e74780f5078a339c19e8cd709d637e43264e619cc224da7a4c3c50961336e39a8b158162346e2f08f358b261b94678ccf1089a3cd2686c1851d973b2c6868f431a3537e67a1837a9d9732ac6864cf180a61f2c20d8cf09c8339043e585ff17fa0c2267dc1d717ea33ea720c1d717ea3902678cf39061133663b68cd90a092fee5fd8ecb19e12fee5fd830897e7075c5f98cfb9e8e13fc67d4cf183ae2fcc7204cc799e2331a774cbc5179a3ba27a5ce851e961822742ce851bf22c545838efc9d0b2c3c6898a8c9dfb2afc67f4d139a263bf408189c707a93bf677e892f11e6040a77ec00113c60f52689cd131dfa000433983d49dfb24bc1d681029a27040c0cf83d49dff378c17c4ce99c520a445fe8bfb0e422aa44dc8ce9151933ae5fb8f4719f613fc0eb4ced9bb6292a709c31b172210f44ae8b69109a37dc7094ccd9b821a3a705cc6518c2382a72dcf390f96014c6138e5b06f625d4666833d19da16ac5438abb0fd6256447a848d011d37de42a89d5006d37ae64982469cb730845e384871e721f2c02986e50b2617840588735179624dc3fe8e5b1bd627fc33285051bed396e6138c251846229c1b18abb06f61fac5a481d712b21a4c47a80d51cb533766098c27184a308c6b78daf1d86337423e8ac912461e2457b83611506229431a85f71ace312463d8cb1195933766dd8d6f1e3e24ac797879113b613b4541884d0bee337462489bb0c093b0e43b86631e5d339e2758ce71d8625d2797cdbb1ade36bc79789229d771aac1e54f43979a2f2c5e38f429a0736f44da4f539bca1f82607cc0d181e193a760cdb5054938f66ab8133170a09aa71acbf7061217fc3e58db503ae38d471e89b707913ae60eb84ff0b3a29bc67b86f31049397e0898e5e9bd330546498c5d0e1a07641c38d059cfa08027a7c7e91af62932672cdb700b13ab655486429deb312c62789371dea035447a89590fd62aec45389ff1d5a3bb468681d7030a1aac1e5882b116210fc0d38a5719ca2d245a58b4d1e9e34146f4850502ae13fc6fb8eb9061216ac37e8ec1086e341c32d84f70eb61ffc0a58f530c7a2fcc5fa88450a7e2a342d986b5096e) (ReplayFast.packedGroup 6 0x2d248cd519fa0a23084873519d97322e6c7cf87971f39466e67b8c211d4546665cf8b99176615a28cbcb4918423c1a738c23b1d9a18f47389174a32b35a47d7518ba31637d28c9d1851692439c67b90511d4633a48c8ce6f1d0e460a8c7cbcb178e463678d8ed7231732846f8518989e621946678ea4a3033b8476c8e6f169237ec756cc211d45461e3798c2119ee3aec5a58b491846461c7378ed91dc2038c78991811d59461e5a48ea297f33ab45fc87030e4206325fccbf517f233fa8c2cebb1e25460e31e8ed8a303439c828517f9fba3464760517d9ad2315460b8cf51e521e44323914ca2f7364487f513394d244ca8bccd9118960ad41549177a1fe37fc6f95175969233e26f3cb4d1696344c1348de6a2e72f2c5e385851d5545c68b88b4918423a8a8b8cb4b1bf645be6128c231c7e3bf270ccb511b3a38627fcc07b0a7e266c546870305a6225c3ca8ff89c2737046ec8e129c0b370462f8e049bcf2afc03d8de69e3f31546dd8f1e9d3f36ec6c88e9e9c4f36bc6dd8e269ff701ec29f899b151a10847fd516d80f614fc4cd870300ae3fe2794cc551b2e3ca28b5cd571b82102c3124f0b9bbe3144785516996da1f5c34c8a949f0334b43168af11f01459e697862d0f4e1caa74bcbd102e6298c74b51659a5e03e44c7872aa2c72db407c81dd152945866978a510c2e1caa8afcb6d14a2282c54a4fc596a2170418f8fc4a2bb327c1fe849d01c9456e69786df00d21caa8accb6d0dbe12e454a51579a5a18e43c28f80a2ab34bc31c842d0e55454e5b68639105a2a528a8cbd11106142474b4f939932220c3b58f92a29f327c441881501c945365a88883129e3f128a5cd2d03f23e028a4cd2d03c63e028a3cd2f04aa1caa8a2cb6d05e62a52694cb37140234a28a1cbd106823a5a8a0cbd1018a3a5a89fcbd10db63a5a89ecc9f0d02039289dcb510bb23f1289ccb5110b63f1289bcb5102423f1289acb5109d23f127a7c24d1b6a1f442ab8f4e9e4722d46288f229837306c6d9834ca267306c6d981489dbb326c76e51319b8a318c0dc512f98c637144f0512d9bba14d2591cb6b1b762c8a717cb931b8238ba895cdc50bf9370e6e189389d4f2e7c7535129973e3be2893cbbd1bc21da2892cb991baa2412891cb991baa0732890cb991baa27c288fcbbd1bc2167a59ccdb316720c1a88ecdb31672042a88dcd571b821ed288ccd571b8201f288bcd571b8210f288acd571b8209aa889cd571b821892888cc1b1b661452887cdb90f7d44366dc8962a21736e409b51099b82317c2d751079b82317c50151059b7e0992881cddd07f544066d68c0d0af943fe6b78dbb125539366dd8e4ca1fb35bc6dd8a129c8736ec6b78e42967b36ec6b782fa98df36ec6b785b89c5731746d78e2a9b8f31946e38c6f103d37366e68b3d153143ee03d853f13361c847fd4d1f967a347a6d0cdc318c23682663cabf133628cc66350f99702236c3f24f77974a149c31d8f76a1ef2e941e782851eed43d608785c30e8e1fc2879c00f044e071a878c91f06aa0922877c5b10ace28e2665c5130e5e332c2994d0d926e07ec68686ab0f15397e49b8e5f03f53aee49b8d0d1d7539d61e48e75087e15fa679c3c919e603ec3144ea383ae3a8c3494f079e0e075a789cf1303ad43b60eb8337076d43ae0eb84ff0b3931b6636834a9e93105c026885d123133f620b837b19fa3d22874c417009a33f43c04e699cd2105a736ce6d082d2c561bd8553162a2a1c03a4e8d86f6013474684b09cc30dec2758f4899c333841bd4cdb99b60d8c1bd4f3583060a0c79a89cb0259346e68d82a7030538de0c18ce71c6d335e66b86c9050537e6184808f1bf2279c0a54f3f8612210479f8e609d0f0c24743814aa1cf00f43494eb59d6a121a78dcf1b019d3a3e747861d0aa543963d885529d6f023c75b8cf0a1c703dc3be84e707f13bde4ba8ef7046933464ba888719a2183a74dce9b12e943864df82349bfb37f411a50df809a13ac3c050dd809a254448c4ecb91560b942564ee19d963b825d1c7d715162e8a5bec7d70c6e2df286dc7d706e143663eb844aa1af1f5c08a50d58fae1182869c7d700bd43463eb88b2a19f18b43808ba29a7f18b41f78d3ea19b18b413850cb8c5a2aba864c62d0d35431e31680d0a18b18b404850c38c5a0e02860c62d017542fe31682c0a17b18b414050bb8c5a24f2656c173117a32b2624c1730a0e312285cc1730ded42de0b98afea16b05cc4e450b382e619da858c5270dc6051a63ec52703fe31f2857c527027e3122589c52714622c4a6b3c5271036359a856c527122542ae293804aa153149c1c550a78a4e1c3a852c5270f71428e2938494a1430f3c1f28c7c9b0f0f3c04a8d86a13f0f3c0768d66a13b0f3c151509b879e242a84cc3cf058d425e07c817d16f92d3e07c88d9169d425607c8a8ea12703e4385509181f2098a847c0f9108d2f3e5288933179d423652889ad16f9422e5288570a1132944201508794a20a52842ca510e09420e528836aa10317041458d86a0ff170443f8c48a0fb170443e4f0d87fa00ac786507b87fa18d46564fcf87fa0e247e7507987fa2144589507787fa083a83ac3fd0eb141ce1fe853aa0e30ff42454f7b8dbe0d147bd506f8dbe22a45d14f7d8dbe0f047be506d8dbe0a845a7506b8dbe00fa834c6df14c1)) (q (ReplayFast.packedGroup 6 0x8ec6138d15086e3a0473f5127974244766fe8e68a35731e48d54f7d99d241448768e6f1db218f411d8c271a2a10dc7408e7ea0cb309c68a84371d0230846748edf21ba39b48328c7b1992401c7398c271a2a10dc7408c211ba63ce46338c611cee3df47389193200a2b2c0528f59231e41a48724f7d984e33847ac8eb6a0cb346c092919320a233848768f591cde469e8028f3b1db1346e68a84371e72346c75491a719c141a66d28e94a1f32d1c5a28bfd17ee41ac5958c458f423fea835cb87029a3dfa736ccc918f231d47364e9588263a540a190b71d92142c6ce8bfd1b2a41ac19d89671cb6194c8a18c4521f141ae6ca8fb11dfe32e43298e5aa1bb332463c90e121b9332679c8f5b19b63d648d34fc798ce31846d48fc6a1f342048aecd2f22b93bde8a68af71fb9401e8038c791ded3dee7408e7e9b8b0ad463750f19a1a39bc8b84fb198ce318c7d850ef985630a482350e398e239a2765d18516962d248b78c2121cd3ba67748cef0c9937be7a1864c9e832e3c5c98ee11d253fae22f8feaa3ab1bd42ee9036a0af366463751dda0a229dc7e2510d8af244226b3cc251846359a8b7d05122dd3d4e4eb8c6e9d1731dc6fe50cf9a82364c6c68ee11a1a2e145b7c40b22293b867708ed8998332dc6608fe8998b331465d8fe89fb330b483d4cfb9a5e327c1e782dd01c92fce6758bf319f6411a845cfa71ca63daa844cc211e0d417e628868d1ee93736628868d1fe5418e477821919a93f4e75b8f59184e33827fbcee71fee3f4c25e838d20c63732891cb2b1722138c3e08e09029a2c6c7bf8a9b12ba445c6a58d451a9e34ec6ab8bd922461dcc10383eb0032417c844908b1fb22dbc867914907ee3a2a7ecd0db1c1222e46958b05204e008c7ec8f5302d6443410b4fd39dce3fdc25e8fd29cb335a44278c171d82345c89b4ea198423c1a673cce703fa3a82678ccf1002239628e3cbfb1d9a3d2c79f91c72372390471f8cff1dfa47747198e6aa3bb3b348ee90eb232e38245958d2b160a355c6138d6f1b76312c3318b5118423c1c271895d029a445c54d81710a8242142c28cd920ae1b2c6d5889f16362c6467b8d691b2e38d43c883d11caa3b1446e91d511ba138c704814d12ba445c1b48f411b563dfc2a0905920ae05c483188ad1536355c7668def1e06410c6b484e31c1205344ae911706d23d046d58f7f0a82416482b817120ce2a6c66c90951b3a355c6138bfb1a76353c6a28e5f0e3e3ed47608dd3186229dc76590e321de43c46e9871f20b2415c704814d184e37147bd8e0917022f7c82491230b0e1d247b28fcb21f2327c6468ba520993dee6698e990c9a3dec6648bc51786374c835906920ca418c45186031a3e3df488e91271ba1332686f8ce11eb23ada878d079074e13b4158832320923d947e58b811aea327c6698dc721e21b8466484a8a1e343c45cf8b291df143c61a1822d1ef643c4289899311ad43c68788bd121e61f8c433802ea1e743cc8278fff1dda296c7fe904d1902112451083de9903320426786a505ee268a776c10f073e02f26f7cdef11ba35a483390611b3a38247668f4b184e2fec5e88bc517be2f74776912919a634fc326822d1a5e459c730901123be374c06c91951f6a29dc6d98aa521be3df466f87c51629477e7048cd3045a35a482c905723be36cc0fa8fb519e232646ce8cd316da35a47608c31209231fc8268ccb1a3a12148724ccb99323824669822d06862db48218d691b3a3b0483c8c3109da0ac41918ecb2092332c8718c7f20de195c195821aa0df43bc6e3904d20de163c15f506fa1e241bc287871aa0df43cc83790f5089202340f950f5a1ea455c8eb8ddb04fa404c1398f92a3af133c3528a0f0a8d477e83190611efa337c30191251dd615346e64defa246448406c86031efa37bc5dd8d6520dd37be69f8eeb1782459c0fa8dcca3ab47546f78eed0c9a477c6788e61086e374c7808d1d19c2475c0cd91cca3af43948eb91d0a3bf46547da8a771b662a947be91df1cc2338487284d921bd477e7ac8eb69bdf3af421b8663189636ec71a8ec511ba365c82b8ecd184e37bc779864d23be2f4c3318c4b1b7638d476288dd0f22365c6b490611c12309c5b6822d1a66474c7da8db30e3e3df45f48e5ea3bf334c8ef91d3175a41ba8efcd69232a3ed453b8db3154a3df4357845321be2c528eece3306b633ca8edcec71d8147268e48cf4a3b339cc74d51d789b23e6a8eaccf117423a643268d1d19c23bc47348c7121c1474e6788dd31dce347467091cb23a3437c8e7c257239b3aa475b51cb8d5e3e6a699c8dd1b2e35a46ce8c4b1ade309c7208d331a86412c64f913d0e3e3b046189049192e413a7bdce090686418c89191210c063bac7be8bbf1b9a1c4c7bd8ef2a39341e41e851c79bf638cc73590eaa38b38248ac809f19a5470e60b914ca3832ecc81351bf989646f66cc8e42a377313c6cc8e2ca3732c2458691b7957e43ea66dcc2719b546d64b99148a3672a6c5dc86f50ac640dc69d9118a36335948a451af87fe40da77dc5851df539b65d090e11cd946b66f68bc91be146ae6fe90dea35338cc73551a7a00a39c28d2ca9b0b0a42546f68f1b005a356c81d51a3802a345c3c490711ad23084760913323293ad602d8e08a0133a6c8b9d173179a2f2c5e390091ce6328c6538eb4a343) (ReplayFast.packedGroup 6 0x3bb40718f1d1cfe08ea769cd15086e3b4a776d2031dd9469e73691e523ee3d648d34c699992401c63d8c6318ca31a46358fff24023a94376868d1c2a3722776cdd319923ce46748c7918ea30cc6178eed1e863a64903876d174247946fe91f71eb2401411d863d1e3a3b6440786f31cde3d248769051024a2b2c0528b14a40f30bc6198f3919d23d0c9038c271a2a10dc7408e7ea40f08ec31e8f1d1db2203c3798e6f21da41449038e991ba631ec0928acb014a333c8348eb6a40f46ac7e94eed9e723b7c7768c271a2a10dc7694eed9ce23f4a834cc271a2a10dc6338c611eb23aa483490e4a407480c80090ed1cde3b6431e8eed0475481610c91e6a40738a479c9203184e345421b8e811cfd480e11d8e710c7a3f4c8328edf1d323b6466c8e6f153633e48fd8a77235627540de90851c1147ee67c8b47168a43b467491fb20a148066328c611ccd47fe8319118a3fb2d345a591fb913e1e8413451f9968e2d145fe8bf7049e0d6c7fd51f79e8632ac6704b2197222c847a251f59d763c4a622c89f18892c9e5938bfd17ee2d1411e8ffaa3e71a347f34ca98b1a0ffc4ab918c994b33248038cd922e63a6476c8edf0c7a08ec8028f5919c232946548efaa3e32ecc73151ef98da2f0c6f88d431ab6333c4308d99043a422a8f6c49f1ac640da8f5ccc9200e2e4c7528c1523c537465dc90369bd7261c53d8268a19f44645c58ed91d253ffe6548ca523a731b4683cd071be93b5e76b8f1b1a0f2f0c6f85085970a257488b51e79be237b2879cbb31f1d4196613906521e612641ac91e71cde421468a84371d0239fa842c23b0c7a3b62879d065184e345421b8c311866374c79c90f314ee421475d8f131842309c63d8c7918ea43b47378ee121ce2d246658ed91a0e382431e8a9b142a08ec8028f5919c23b7c8d58e9918fe3d145ba8b931716334473a8c931b2e477c88d8d3b1a9e475489390f4a10b4004714908523a630846138fff18f231d45d08dfd1cd2475a7ffcfff18f63a646368cd915361f045c88dd3219e2cb47bf8deb19f22d9488b85dd075633527ffd1ab1f25474e76f91d322ea3f4a842cf1d210a08ea879d065184e345421b8e8118422c7c8328c311866309c79c90f31ffe3b7c7368ce11eb2401411d863d1e3a32047148ef9200143ce8328c271a2a10dc6198c211ba63ce46338c611f4a17c47038e7721e63b7c73d823b1ba147a66138f431db218f411d90051eb233848d58c7f1a662a6c75d8f13184233a488c8d4d20a2439c6658f44a3cf33a48ba90ed19f241448f391751a2a10dc7408f3923d23f4c73f8edf04763a6478e8cd91a9a2e1463f8a9b142a38248ef911aa3d347a479c8e9919b22a6c8f58d15086e3a0473f51eb84763c746888f451fa547a676f8fd2a3cf46ac7e951e598f231d489351e398ca3184649889897d305e468591d1115a4462842ce811cfd384e5a38b2d1722355c7098b47168a2cb45c88d5716ca2d9c11e911704d205c41b490851a5645645be86cb17d1384e7bf87370f662af48489085016a44647098d3723c328ec8e24be994763e128e9ce6f23a6309c68a84371d0239fa8e9c23b0c7a3b62699ccc9200e45cc68351d18b0a17741d58eaa9f273d0c7e94deb98f63a646368cd9125a285454d8f4317223aec7378ed90c7a08ec8028f5919c231fc88c9117236635046a78d4b1bea33bc73a8df117e22fbc7c28c97147643d47c88cd0a19f31ec74c8c6d19b224b454d8f4317223aec6748dfb18ca31847048b211d4639bc76c863d047640147ac8ce118fe446488b90cf1a8a352c09981b31a1a39d46f882b5189633bc6d590ff1e7a1e446688e1f1bd52c8654d87c117222ff45fb8b45168e41ac4ae814d1656445c7fd888f164240928ebcf431fa543d66fa8ccf0fba368c10e906fa2a234762db8fa6a3bf31fc76f8c7918ea13ec5b48f850dea477a7a2cc7f1dbe285454d8e0918f231d488b84fb16d23e1437a8f451bfa39a263fcedf18f231d463f4ccb9a0e2a6c5c28c2718f231d44ae8ed9222e18f411d90051eb2338476f91ab18ff17741d591df9e8a37f47344d07984e336474c8ed91dbe18f472bcce11cae08ea58fccc9200e33a45a491852302464c8b990e70f8240047148b91163e2cac3d08d06963f3dfc44f8b1f1a0d32067278c811db24004894ce6f21d9393e6108ce91bf63a8c76c8e6e99032e4463d8cc9200e39cc6748ed91cde43b48288d4d19021f0439b87b319b242147b491191d9e3bcc10c8ea51ffa393c7914c81968e2d145fe8bf721f238245968f7f113e2c7c7fd4fff984e345421b8e811ffe39fc11d4ffd98ca318464988b511313bb66138d15086e3a0473f4e2997fa38a45fb916d9e8e2c245868b0f22d93ffe79c8dd18c7a374478e50f3984e3ce46748ce11a363d64802823b0c7a3c746e890dd024a414477cd0ed1db239ba6e8cce917fa38a474c8ed919b239bc3e08a9b21da33e48009051168a34447a38e0917222cb47908b651efd41966178c33101e1bcc8328dd11df246ac7a18fd29d2b2e846fe8f489df33a643b68f43184e34546e98c7b18ce31840928acb014a2c546678ef91cee369474a90e51eb23ada77cc125184e345421b8ea91d6d2c566138c7918ce318463a8ba1178a2f246fe918d1cd2346c58a9069a0d239da6e8cce920a243b47378ed90c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x47dc24c91ab18663b7c74c8cd9142a31ec8f28c6d18d6318c6328c6101721d0c73386ed1c2a3f947f38dd7122a3e8c2c68df09c632e247188edaa1eb2e146a691189ebf30546328c610e1a3d7a718c3130f5a3e8c79e858d19a93b2605c8fe49caf47dc071919d1dbe3a6466c8a151956345421b91e523ee31ac63d8c33185e30c424c91ab1cae3b64770863d23d231fc11d8b931f0e401466886f50a5a382c6fa8ea91d92037a72bd1f7093246ac6178c33233a3b7c74c8cd9142a32ac68a843718f647946368c6b1e7233a46758e6f21da33e48288b45168e3b4c6f28c7f1e3a08ec8028e571f3e2f8c1898df11db633bc6d58deb07fe2b3c7498cd1199e31546cc821d104218ac59e8e311fdd395e6f28edf1956345421b8c7b23ca3a6463686f50a5a33bc6fa8ea91be236a47e3858d028633446488e96a33b0d648fb4ed39f463e1c3578ed2a3ef47dc8ce8dc11cae2c5471486fd086e30cc40786f321ea372c76a8e6f234e464c86e8a590e9231a4664900718f634247928ea498d331a411d863d1db143d68ce86f3184e395c58a8e2918d643d458f8e6f1a6628548eb8ce123f93b5658a8ce921da33e48288b45168e31128fecf59200a08ec31e8ed8963f2c5467490ed19f241445a28b47188946766108e57162a38a48fa8ce9184e46746198b1f1b96395c8fb8b151c521bf421b8c6b1992401c63d8a7723fa469c6999193142a437452c87491db218f411d900518d2480476d8b9b173234244038f9b1d4a39f476a51fd9cde45d47e9519da33a39bc7a490e71c9e414431e823b200a3d648fe8ce0a33b33a48768cf920a22d145a38c449dab37943468c5119263fca58fcc211cae460437e84371d02309c58f8c271cae31ac53b8ed51a66464c50a90dd233a338468d4b1f963e33847ac9005047618f47278f491cde47ea76ace6f22ea3f4a6e4cdc91daa399a8fbcc2123ed32062968ee6a3ef395c58a8e2923ee2754640919321ba47d46748c2714ee3d248738e4f20a218f411d90051eb247f46704c819cde45d47e94f49984e3d228fbd1f7200a08ec31e8ed91cae2c547148c8119d239bc8768cf90de62d145a38c4520a13b267648fc6a3ef395c58a8e29190243d46358cc9200e31ec7ac91f720d239b47378e73194a28547e991d797362e647cf50f5962a43d48fb880f21b943d67ac9005047618f46748ed91cde43b467c86f3168a2d1c87a4c819cae2c547148c6b1e72460464091d71992401c63d91f71cda39cc8348e6f194a28548ce8c2719c1475e7ac9005047639c431e91d71cda2c9c76c8e6e9903395c6408e6f232643747c98e570dfa10dc7408a77163e309c6704f939eb2401411d863d1db1320672b8b151c5245d46138c33186233847ac9005047618f46408e571f25320673690dd14ee3202593cc7b1992401c7398b2d19f22c9c8e88e1320d63c3c8424b27968e2e446ab8b2d0f8228547bf906b16ce2c9c7098f9f1a560eac2ee8a3b206a458c8135069a2ea309c67051819e7233a478e9181047640147ac8c2719c1464e8fb91931db12c568fa900121da309c6108e6f21ce3d265a491ea9caf395c80090ed1dbe39bc76c863d047632ac68a84371d0239fa72bce291cae3b7c6558d15086e3a047a48e6f1db218f473f823a9e9333a48768cf9168a2d1c87a8f390de63c7411d8cab1a2a10dc7408e7e9e4b3b64770863d0476314480292011db6324c403868d1cfa3fcc79281971cb53d767ae8fcaa3df325c6fa50f999d243b467c90f920a143d68288c4597fa2fdc6225207843a37127a8cee11cdd395e6108e57235631fc76f8e9919b2285454d8cab1a2a10dc8f28c7b18da31ac8fa8c331862406c6e58f511b9631fc76f8e9919b22a6c8f28ebb18f631b45c889d50e92480c88c91171c1233446678d411a8a352c842813318a233e46f88e6f1cea21841738d0d043a481a7a8ce29200243b48738e6f210a3b64704863d0cc217b4467823b19a2472c7cd900523c637c46eb8edb0dda0b9c7a852079fde38c46e2501ba35631fc76f8e9919b2285463d91e518da3d0c8fa8f871f46406c714900121da439c7378ccb0d5e3824769cdf10dea33ba80dcdd718fe3b7c74c8cd9125a2a6c8f28ebb18f631b48fa8ce91722480c88c9117199e35146a58d4d1b7e2fc45b48df121ce33e467790511cde39d48d98d0d1c120ad409e81b318963cf46688dab10c20b9c67a8ec52035395e53b91fb1dbe39bc76c863d047632ac68a84371d0239fa7a8ce151ea1480e6a78f69223237c40168ceea3f743b48fd9202a3d7338468dced923273d648c9863c98d31bf421b8dcb200a3d6467091f721ba275452c874918d23b6a8c9d0050475480e8008e28a253400476c9128a0cb39f47f94eed9cfe08ea635cc6b179a47947e94c6b984e3ce46748c6b1dbe3bb46358edf1866308461390651b96480c24c835921ba06f47e98d15086e3a046e98cc9200e31ec6338c611a1245cc8c98a9b1a9a049488c91eb1a353bb677680e31e3a460472b4ed19a9a41428f5d1eb1da239da635cc271a2a10dc7408f3918d63a6466c8a9b1e8630cc613906519d2480c24c83591da608ec31e8ed91cde43b467c90511a2238246279207041a175c6a68e9919b22a6c6e58dd319d631ec0de80a50cc2433c6678cd11b32324c87a91ef206d481e8d58fd298d7) (ReplayFast.packedGroup 6 0x28548ce8c6518c23654666800d0f062bbc77190a31a2e3a7484d8e83244a365476f8e9919b21f048ce8dd31efa401411d863d1db239bc87690011c52439487c52259f0e3e8c6ea8dd7048e45345c08c971b0a35b46b48f911f1e396c6ee8ddb0af240747d389671fc5488e6678fb19bfa39a45d789731f1d39de68b919498cf305c6338c61145e3c942858e76a1cb35a46d58fae9efb467460b8dd32422311476f8e9919b228546558d15086e3d64754810513ba04947be8f8521ca35a46eb914d1f6211644b38e5a97c73b7c6558d15086e3a0467c8e7f04754886757919d20ca488266acacf13be3352832cc5119261c347af8e21100e0c8c83252219d5e48846288edf1d3247948ce8c7b18ca31846498c1717c63abc6289221182e324c6108edf1956345421b8e81233a33a46fd8ceb18ca31846ca8ccd001a428c728824708b2396c1738fed043a39fc11d863d1db239bc74990ed1d4640048fc8e2897c7333c5f18dd51e4a0b5c1234be398a2311476f8e9919b228546558d15086e31ec8f28c6d233a33a45f18dd3014a488c7408e7ea44708ec31e8ed91cde43b48288d691b263db45778dab1a2e3eba5f1cbe31f0e37c45678ceea4433b7c6558d15086e3a0467c8e7f047533e66228edf1d32336454d8f390c7a3c7476c8c7f210a39bc67c521f992248766d19150a4373f3c1e352199baa486479291410f0635f4666520f988a31ec8f28edf1d3231b466c8e1319de37c44ef8a151f0a1abc67c8e6f1db218f4907823a9e4f1c347058f27241148666ea86f5229a37d46c28c9122a13f0676c8e6f21da10dc6748dd31f823aa409290511b56465290bcdd50a5a45346b68ea8a42b3b7c6558d15086e3a0473f521385ae35b47e252119ada28bc7e08fc50a15483e76f8cab1a2a10dc7408e7ea41b1bd481b520b9c2244e2904c4591cb53c3e6228edf1d32336454d8c7f222d384e37a8bb9159e384a7e0cc6718c235b46d28fc0988b2d446224ec99d9231b2709cd5b206d41a66ad9068a3ef313c368851f1fc23ee47068542a4072e149014ec9864a0a746834b27964e31b271cc0471b52450279dd0ed1d5239bc8028f3b1db1346e7d98e9713393e4e4ce8c911b463a5a622cc4523563e4c8d58d1b18623ce476f91e518f63a646368cd9153638e46678e5919a23b2478e823b1956345421b8e811cfd346e68d8ed90c7a47dc11d4f93989e304c8ce8c6518c20db47aa82d71c1a36ac6804b27938229046834ca59a323402736c4c11f5147de76f8cab1a2a10dc7408e7ea3ff25cc88e50698eae40da68dcc45182630848d58edf1d32336454d8c7b23ca31b48ce8ce91bf63ce46758c6518c239bc8768ea31a363344834905123fe0db44278eaf189e47dc76f8cab1a2a10dc7408e7ea3ef08ec78e8f251c0a34cc16b8779000e3fa4712889909e247dc72d8c3f1d2633146608cbd1b22441c00687831e6242a48a68d010fb636146b684c11f523fd2700ce01199941a676f8cd11766304c8d58e9919b224b48f2919d19d631ec6328c611ad20db44278e19229a3f141af8af70f060b5c6678e25113237d462187571ab634047b69037119208347498f41019a3e3a8fdd0632109346e8d5919d213147f667d8d869a6738147d951f398ba47cc05c81a91c1a3f82622d1ab188a3b7c6558d15086e3a0476c863d1cfe08ea76aced518d92c7e26e90169e4b3b8c7e28d7b199931a66268ccc9dab118c2b78d06a3ff2e4c8ff4fe58cda1d5c66a4ec99726480a6c1c511223947a660b884f1ffa428c89a4e31a20e0c5c70bc5791cb530c6231856f1cb539664e08a411cb531167378ce91bf630847518b47168a43b48008e29188a39bc87690011cb238a25b4cd91199942664278c1719263ff416b88071f8a39f46c28f231d2e396a72ccce91cde43b48288d691bf630847519001233a33ac5fb8dab23f23a4c60b884f1896365c89b8e592132345c711919516d233d28eecce921da41446b48c17109e477416b91e296d30ad48994ed181ce2ec481b4ccb8b1a0ffc66a51ff9a9a47fa635d1d519a9395e2c683ff23cd393e0538197071e3b5a8fbcb47168a37aa7ffcfff23d546768ce86fd086e3a048fb8e6f1e92393c31e8e7f047547de8ce91751fa53d0e8769050a33b467476f8e9919b22a6c7a191f723ea33a4610849901c646ac72b8e0918d63b8463f8b85199644648738ed098d747dc72b8e0901c6467476f8cab1a2a10dc74c8cd915363ce46748e6f21da33e48288d111e3a08ec7408e7ea3e7318c63280b923e5395e76f8cab1a2a10dc7408e571db218f473f823a9caf3b7c72b91f7093246ac3308cd1119e17b40718dcb233a32ac68a84371d32336450a8a9b18d63ce46748e6f21da33e48288b6923ee30c46d58e1696d33b6c802823b1e3a31fc6a68f9b16d2446a70bcc5d18c6319405c868d1ee2385c7f34e579cae38248ce8edf23ee12640718e311cde3b845c291e89c6347dc24c91ab01c6395c704919d1dbe32ac68a84371d3233644968a15153631ec8f28c6d18d63ce467490ed19f241446888f1d0476401471891f7093246ac6188c331b3a313c76f8cab1a2a10dc74c91e518d631ec6318c651c161c3464982d70dda201c70a8d831bae0c4c7648eda9b0739f466c8a151f3e3e8c5ec8de51bea3a5c7f98d830ea241fa718ccd11c62)) (q (ReplayFast.packedGroup 6 0x40047148c131fce32c46328c611762356c8d78dd51146399c9098f34996337d46598cb11cce388416b83a71f8a360483f4c639af64532912d21519a230846268e091d3231ec67c8ccf1bca32ac68a843718da33648fa8c6518c243b48738e6f1db218f411d90051db6305c9128c6318ca31845e88bb11ab6396c8d78cb7197237546e4522599de37d46f88cb308621abc52a8e67207a0b5c5398ee31f8a34346bd91fb855237ca8ffcc7918ea47fc5d78dfd1cd147fe5c48edf1d3233644968c7918ea47fc7c74be39dbe3a6463d91e524422c8467c8ccf1bca311466c892d142a31b466490071ce631e463a8be319b2065c8f98e4e97c733445d986611c2633bc6f88dfd1cd225cc6ae91b51c8a21645f68f8499f331b435f86531a0d47ce7098df4a42b065c0538e5aa1f33b7c6558d15086e3a0473f4b21964243e47044b219642304c6228edf1956345421b919d242a372c33085ed19a23adc8f98edaa42b2c8476f8cab1a2a10dc740921519f239fc11d4b2196422f8c7044b21984248846f28c451dbe3a6466c8a9b18f6479463691f5164239bc77091fb13aa19847148cd12002439c9128ccf1c26353c677911b09f637c2912c7dd10c2396a590cc4521da400471489d523f548868ce92211642372c7048c450bda3b7c3308cd1182e275491290011c5232ac68a843723e63b6c75b52259dbe32ac68a84371d0243b47378ed90c7a39fc11d4b219dbe2c847378ed90c7a08ec6558d15086e4892590cb212442485462c8c21182a38246228edf1d32336450a8cab1a2a10dc63d91e518da46746748dfb18ca31848768ea324222c84910921518b238246228edf1d32336450a8cab1a2a10dc63d91e518da467466a8c671da548466678d95199a00343c18f3121463c9c6688ccb17663b4c6e992111e1e3f8405c8c7f1baa1bd48f74c7f999628547c286af062637c479a8c7f19dd47be8f7889898ff358c8d74f0f982a3824323914d1ad2414409291cc9e4f00348518c59182a3c9a90acedf1956345421b92151cde3b6431e9225047548567048edf1956345421b8f39242a33447878f1d244a08ea90acc2119d237ec75190ed182a38246228edf1d32336450a8a9b19d639ac79c870d242a08ec31e8f1d1db231fc8ef8f4522362e2c6a28d4d1d26392482882b51e512c869108e091dbe2c846688bb323ca31ec74c8cd918f231d4907901b2442305c76f91e5188a31ec74c8c6d164233446658e0919b228546558d15086e46746ca8f0b1cde3b64626863d199a08ec3c18aef200a485c74e8f7d1f0d3c2e7858eb6a41f333c6fe8e691aba46d442c920ea0373b7c6558d15086e3a0480d8e7f04753c3e5d98edf23ca311463d8e9918da332c66c892d15362e4c78791191f2234ec5f78c6a9e17305c6108edf23ca311463d8e9918da332c7048cd9142a1f046558d15086e46746748dfb21da3a8c8008ed31c52374c5968b9524223dfc7548b670a5a3e12590cb2118a248846498e09188a376476f8e9919b24794655919d18f6305c7858ccf1c26483c90c8df49e17305c6288c931b2a333400690a31e1631446ca8ccd15de3a0c84d8f4d001a42a485390a51ca23b8c3c18c171842324c7048c7b18f22fdc1cd86472202453490f8d851ae635b46b4901705ce15e451f8fed043a443c09e8eff203a3f4436e8fe29e173c2c90491e2a3f73b7c6558d15086e3a0480d8e7f04752c8676f8cab1a2a10dc740901b1cfe08ea80dcc21188a376476f8e9919b233a46fd8f390c7a3c7476c901b1cde43b47519001164238a2910cc451dbe32ac68a8437233a3abc9108dcb23f641947f38cd10dae3b6c75b4fe7982a313c76f8cab18f6318c63280b91c423f8464b87891c1a405c70a89151fcd47ee8ce8eaf23f63b7c8f28c4524423a6463d8e97199e31346e58e9918ca318460b8f3b19a2385c6268cd918f62e0464b8e5b1bea15e46ad9107235e00346ea90a32401385e4c182d71dc63c9488384591c2d3cee6268c6518c2324c4c182d7100e3b8c73e910710be3fca74bceaf23f631349108c451dbe47948ce8d95199a00348518dcb18ca31847338dd51956345421b8e9919b231ec60b8e9708b228bc4c18cd11bea2e043a491af1c52358c79d9000a3f748846e58eaf188a3b7c6558d15086e3a6466c8a9b18f647946368f3918ca31848fd8ccf24063c74770823b1cde401487690011c521d2452c8cd11db63144649868d1fe6182c70f8c17130547ee9108dcb1d5e311476f8e9919b22a6c63d91e518da47d46108e9719a21d24714900121da439c73791fb1dc13a5e60b8c6518c231446498983100e39f47f982e71cb6368c22c8e969f633cc47ee52219dbe48846688b8923ca311463d8e9918da332c66c892d18f231d47d88eaf1dbe4884668922321f2304c6278b8923ca311463d8e9918da332c66c892d142a32ac68a8437233a31946308d95199a00343c18aef2146381c68b92271dbe32ac68a84371d0239fc75b823b0c7a3f02913cf871baa399c123874317023e443d690e49f633ec46674c679ba6254c6338ea91d6d439676d8eb6a1f33b7c6558d15086e3a0467c8e7f047548967408e7ea4473b7c9108cd1171247946228c7b1d3231b46658cd9125a31e463a92231d5e3b7c9108cd1182e2f8c6268b8923ca311463d8e9918da332c6ec8cd9125a) (ReplayFast.packedGroup 6 0x3f8e5c291971cd6362c6cc8e49231e102c7f14d7f9afe3b027c9ccd91bca3aac79c8fb31f263a928f6cbb923d949d68139273845a3d5a79cc585214e3c6c6508f389e6b0d6479a4f339e660a62938cd051fe549be60a852906da3f82902cb931ed2481488c4eb394e60cd481e4c63982631546314b6f9a8a2dba7fbceb31fed49b64308efaa4d7353c7b49119005a3bca70dce1b1f653996732864ea2d735148b55269989a48ba933ce3319e5495e92b8cf6a4c7304c9314f5da3f636247ae4ced844a33b2932cd171b193bde60987d106b23bda931c3592345498660980e32411497e6c28ec0a4bb065c752525b916a3daa8bbc1a502be45da92ccd5d2295495e71d90ea99c32edc8134fbb970a3eea7e9cfd319c23b3437e84371d0239fa92acad313ca4132929c95d19d93f4e7ac90051d9a467c7e95251962a3bf28bbcc4f051e198c6c89176a49f2c5467f524d90ee313c60a8d6f051e198c14c856d193a41243c489bb1ee1492e6c2914c9c4f198c1478877189e30543868e271c5649143c48e4d058a3c52924d2392231491e5d986611f214916711801510ee3dc2921c8771fbd3ec662c88771f6247ea920cc09180a0a626b9cd7315b948fe1d585dd1de548f64ea8f7ea4772d94676523982e20da48ac8b7ca46f2e1c4ae84e3222548d67118ec51e164062919cecd203548c609d85171efd307e1ac8d6918b248b49174d8d9b1a307a917cd931e3148b660b800d0f063cc48a686471a0148ae8328a9b1be2418c71e51ad978a46b2914cc051d813f0671a8c091d81307e38f8ec0a447488c7f94ee5970e3bec49687491cae3e3c7228bb1175e10c47724d479a8e307a913c60b1ed538865e58bc71c4148866b49220a4473c248844c1f93da3d5a655d09501693dd664984af1ee935ce75d8f129ecb2bbc68b8f4d1f6e35cc7b2516b881632ac8b54fbd983e3ef2901cc17109e3232898c66321fd32366b48e77226d2c5658a8b0f1c7d41e683a8f0320f23f2c6469130a413313c90452019cde3ab270bcc1506da440c3c48fe09e7730946118b1519fd3ab67568dfa997302fc65c51038472181c7e7521b913a486c7884ce1a33e309c670500d90521c343a1910320193a5e0a08cd2a0cb336474c4c63909e12646808f1f18c62bda8f1cc93209148261478d911d853f8e09491149fa3305c6b68a2f2299443e6438f60a14b0b648528fdca20330541b6867d1a0142967988d93001a37ca853cded005a3c6a7d8cfb10019440e6459102a3533b348d48cf6a43330047db4c6b993a193a7becc1708b2325c62491389ecb1c7c7b24e9d989a364c154871f1be63c1476052178de6305c6b48c4d1b26317c6b786631ea21e447118ec5229a2bbc78584591e3240528a7cd2f229d3c2e64c8c9f2021406e6fd91a9a35243aa907cc4b23bb26dc67ac66319e93d464db8cf499db38ec7834ffb957e3fea8fccc9307363daa79cc1b51d9d3eee6a2916a9ecb0e847b24e9f936e3a7a7dccfb906a63eea8facbbb178240b27fec1b51be12c7e6498f6aa3ef1b4460a8c4f06da3f84706854323ee2c7c7d94f2f9b2e3cba8f4d11319571e5c88a51a38fa2313c6cb8ec2962b46e471f4f4f849a1f447a78d191fb93d2e7668f4b1d2a37ec7198e6b21d53a568dc8bf8a33f38ec8cb5185a30a2d248cf4cc9999231e463a8e949cf72c8473d8b151cf6468c7378edf1db218f411d8cab1a2a10dc7408e7e962b2c543b78e289cf747fc5908ce91bf63b7c6558d15086e3a0473d91e919d237ec7fe8e7b1dbe47d46558d15086e3a0479c8ed90c7a39fc11d4f399b562c842718db71e7233a46758c7918ea39bc876900120a2305c4278d6923f2453474981a10f221f9c6cb91951cfe0d7c11d8ced1e3a314c59e4ffd9d4639bc76c863d04763b7c6558d15086e3a0473f51e9a35621547518e6f1db218f473f823aa3eb2c846db91f519d247a463d91e51dbe3a645938ffca3d347a445a8b2109c63d448ee51e9a1ce41446b491e89ffb316c5908db71ff939ee714900121da39bc76c863d04763b7c6558d15086e39ea718cc31189a2c846db8ee31c623c928d1cb2119d237ec8768ea32002174c7144c47988e3fb28bccbb72291477e6c98c1318b223248ef91791be6468c0068ec518fd2c8659091fe9e53384488351b1976e46c27a2cdf31e3233728efcd931826316427682a923463f728f7cd59204d47ee6c491fa98ff232479685db1fb93c3e8a6879098cf16341ff8ef29da716342188f9099ab118c2b78efaa423482c7b64ffd982e213c79282d71ff9372669b8d35204d3cbe4648f2e9973222c3d68f78a40f31447358d411a9e35146a58f1b1c92481c7494cb79ec641fe6828f6a985b353488951eb985a47aa8baca4113823bea8f5d17523d5360644c8cc1187e028a710ca411382479a7ffcd091ffd3aae2c2821911de3aaa8eacbb923a93cd6464917ca42716145c991191ed208647554cb1856a3922912c21911de3bca7a4cf491d4547fe37e84371d023ce473f8e711fa546965dc91a4a33b33a46fd90ed1d463444828518b98da0eac2ee918a988b2e2c6a58f68a443213c60b8e189da3356c7684be398da065c0538d0696432c845f18c4d1c123b7c74c8c7b23ca488467c8ccf18be37946228cab1a2a10dc66c919d18ca318490a8cd123fe372c3a486d7244a))) (q (q (ReplayFast.packedGroup 6 0x10dc7408b211b6e31946308fe706da213c76d8f550f5a0b5c4038e551c1a38c47e28fe11af6176c1d38c6f1892376c5c08f8320c630a263fd00504760db431e8f551db20b5c7378e551c1a38c463f919d1e393d268d58f4921f208ea7a4cc211cf633a480d8c75164236dc5fb863d1db239bc94a91d323be3c7294ad29519d13dee6a791149e87418c7c14ccb9842304c73d4eed9a2a10dc7408ed91dda18f273acc751b32345421b8e81164236dc6f58e7f18aa08ec78c8f1c98533bb478e4ce19a5a3382714d1ab164e4262652cc1318ea31545908db71b2e232465291949fcf1d0c7f34f059e0a3eda8fcc1ab1f1d43968fc90e49bd7308473d4c759a2a10dc7408ceb18ea37ac68a84371d0238a468a84371d0230a47378ed90c7a39fc11d4e299c5218f473f823a98eb3a4c76c863d1cfe08ea614c24f06b630a26f5cc7b23fe479476f8e9918da41944968deb1b9631e463a870d06da33448d58e7519963d0c63d91ff23ca3b7c74c8c6d1bd61c34668836d2356332c73a9065125a372c68a843719d62ecc7c78b8f1d263b6431e8f7b04753d0e7048b891e863e3a949cce921da4a4c8284deba3fe3b7c6758deb1e9233446c18e931db218f411d8d15086e3a0473f4d839dbe479463d8e9918da418c5c99065125a2a6c0bc8c7918ea352c88a8d831eae48ac6778bb11f063e3c5328e091bfa08347348d61206d360e63c8c751b0548ae5c990651536418c88a892d1be248ac5f792991c113d2676f8e9920ca47946d58b211b6e31ec7a48b271a0e46ac6678c151ec62bdc70f8e0b1ebe32cc8f94f499bd63d246d58d15086e3a0484e8f6723ca3b7c74c8c7b21ce2f0c6fa8da31e2d3d9e8d591d31cde3b6431e8e7f0475427662e8dab164236dc63c8c7519263d8c00a8201213a39f47b38f6aa1cf2e2c6a58b6b18f6479476f8e9918da41946ab8df119de439c6ed92a517ae2f548f552a59642479476f8c7b1d3231b46f88cef20ca36dc63c8c75182a3d8c57b8e1f1c163d7c6ea8bb9206e35846fe8e68a3d747ac73bcb29164a409a8f5cedf20ca2dac8f58179164631e463a8269163645246fe8e68a1cf317495382e71cfa3fba65bcc5d192632da7a4cc5d1dbe3a646f58dc11b5633a463d8c7918ea3aec7a490e721da4a4c8d590511cee4a9c95290b51cfa1e247b38f6b1fde3244173907a9cef366c1af8c5d164236dc9528e770029341e63688610fba341a945cbb725154a9e5908db70402304c6804deb9a2a10dc7408ceb1bd6313c9538dab253a4a7c73752a79a2a10dc7408ce920363c7473f823a9bd73a4c76c863d1cfe08ea94fced90c7a08ec68a84371d0239fa94ecb211b6e33a463d90ed253a4a7c6f59051254a08047988e111eda49a46568c131ad232cc89a52a5964236dc6098d009ceb345421b8e8119d631e463a91ff1cfe08ec31e8ed91b063a4a873cceb1d263aec77091d396424a6c674508b9b4632448454c29a53a4a7c1344b579a1622b40bb8d5716ae3a5c88a4e61984e2e847308e8b23a630a28f7cc271cc230a477491ef19b1343e6138c289f273e4c8035235984e48d27adcd0f1eb547de61391f69d1b309c5a4831b1d1937be61386fd1d1a37bc86f4cfd984e33f2752cea5200d45ce8b990069e273c4c8734ebb9d7639d2656cc27195940566139014a033309c80c5017984e405a83dcc2720f54a8e613904ea543309c7304e739ce6401a68acc271a294a7e6748b451d594a766748b471d593d2675d8ce9164233ac63d8e931cea3d248d38ee1164e46ac94dc31b1d593d0e6fe8baf1cd149768038cd924ba3bea8d6d0071ce6393c7528cf9199d2f8e5f18197014e46b294ad2951e854a665d98f82a52f2f145e4918ca52b2c84674811d1d594a4e5908ce912923ab28f5cb37167640b2900cce91642063c08e8ee124013d2675d8ce91bf633ac7498e7523d63d228d8caf323614a464ed904897f33b145fc525b9926496a947c791167941a65d89068a51b0aa4884528b9aba0d241f191489a8f2e0c6a3528983963332943c52d1c6d4a161f18d270a5a359477352839c063dc2940cd971679320669380111abe254c640527f8cda10c47c1527d9d2631547214bff9fc22ffc68051b99dfe321c7d350f5831e43d2751cc4f051e198c7264ff98fa219f492151b5975e35748da4b0f97060d246a351779b2a1ca46664e3f99223fca5fcc78f1f4d4436626910c9d2b3a1474a51299bf6460c73590ea9c5344a47144c299cc23a643264e6598a63644732910898573c1c8758c2b185237ec87d8bf91c7e45dc67f519f968e2d148758dfb17f2498479d4cdba1be31dc6fe4f5997f6390467f8b151d9a406a74dcc531b2245343c18f1899932e8466490e91fa5401e7ad90071fa63a6c7784f139d763c4a7adcf5b1eb2401466d8e719ce2467a87dcb0d16122afc58790faa4473134649868d244535ce7428e951ae63a1444f8e949ae71e848db525197f639049285279a1b20faa77cce811df23a0493c927b1bf63a046b98a7b157e261c4098d131ff22d147514ef99d0e18f477c90511d0a3a548288e8523723a04743863d24f9482e407920b1e2147665d091d8a4fb3b6473790ed06b645ba93dcb472323464475651839c663a1c78e4ea39d4639bc7439182a447393c91152799d0a204c74a50e9a1d2437c93bcc711bf9) (ReplayFast.packedGroup 6 0x45560bc8cd925263c8463d85851bda45cc5848b071a962e2c5b58d0b115a43440bb8d57222a2dbc4ae91552042349482d8bdb16ad2e067e9922d16122c1c6a58b8b16d605e466c8d0b115a45cc868899f1aae38248a28b3120562e045dc8bb7176641947798bf71d4a328c7b48437209e39cc6db8e811cd2369c84c8fd3245a352c5c58d0b115a3da46db8179129213ec18d911521be3ce445a84dd1f260d7c73f91a8a1334084149845d21be36ac8ba84dd228238347b18e7f24663a5272ccfd31742438e82790e31d3131e67408e7f1c8220bc663522582f23c8463d858519b24a4c6f690931d5648948174e5396122c1c6a58b8b02f245cc8688be906360a4c8104ce982f245cc5848b0721a233a4916817919b245cc68784371d02342c4568d111cfe46a2674cb51204148965da8b09160e352c5b5817922e62d5a949d2931ce531ee6508ca31d9e39ca790cd4b1716342c456817917863da40998bf71e4210dc63d8fd302f2161468588ad1f662f2466c8bc3252639cc78d899f22e6352c71e92251d4a37b474c8489247e413c86f8da317ee10dc6f28d9b06be3e9c7298ce8a52731dc74c4c7ba45a3a0492b8e7f1d993c865848b071a1622b40bc917321a23c8451a902099d348b46288c911d023dac4178e7f1c8248cc6635133978e384c66c8d0e994b2e645cf856899a339848b2cbc71796479a79dce8521f62e341a48d5316460d6c7fd51d997362e647ce4deb9bd631dc67e91d91742333c8c78d0e99fb3f4c63b8c711cd233f4684904e998f3a5458a835b049e331a5abcb851b822d5a70bc52909fa385a7aecc4d05523d72910cdd914ee4882761c28f189e3b0a6f4cdaf1bbe37a28d9cb910bba46ca8b5cb8522d53fee6898ffa969b2d3479d4bc19782459289ecd2f2279459e59d9166a2ab2f048aa5161978245828a3cbc1228d456e59d915aa29f30748a74cfb983a33ea6e3cc111b8d347e5df8b9d1a3d43866f58cd121c13a666f58e9921c13c4e668864ca09f3a6432652079db2481a911c39b244538666ec8e189c73150c71c508b8fba422a926d24d1c113df66cf8f7c996f1c3465b4c6386da318a7bacc511ee93bde6b48ef6984f3264613904ea40729dc9015231965a48c27a7c4fd1e9d429662c90a4a42f309c90b4f2f98aa3cba769cb891da54a2662c92889da3255c7684f5398963d4a8d7cbb1235d38b662a8e2c96df2e145b74be397c61db25b4cc5316d147ee62691faa43f1f7490f516f9e2645ba8c3cdc1230d45ee629917a9e273c4c87d51b79d0a46da793ce851e7544764308a850bde3fc47298f2aa38735a422c91c2a4ef4a8493b8cfc98e73f4c6398c7722393a2e950864d1d1637d474c50659fa616148328ded0c9a39cc6398e6897ef16148b98ebc964346d40fe91ce98eb10dc7544deb9de23f4e9168fd2a34f2bbc7418fa69f67353c0da8e3c9e2741445a28c211e2537166258d8b1b8938e64a18e391f6548b6610922d234e37ac60a8c75164236dc5fb8f271b2e23247b18f1f0f1200548388d17056a35a465291331d813c9e793922d164236dc6748c7b252639bc63c8e59213131e663c920106363c4c8284c7b9e4e48b45908db718f63b848c08e6f23ca3b7c94a8e291d313c9e9168c751bd631545908db71e4e48545b4522da45a334476f91fea34f37ac9168c75164236dc5fb836d0e1a33448d38edf21ba39bc8e99295230235a473d864723be382263ccc791eb646ac8c951a7a34e48b463d8cd11d4a3b7c7ff4ccb85ce4a8a916d22d23ca47fa916d22d1dbe47fa792cf25228139ee63a8d91184239ec62a8ccb1b3a35bc5908db717fa44e489b8e9b1c22396c5b48df3195e0aa48fe522d98ea2c846db8c4b245a383c6108ccb109e35a473d914d11922bdc8804e0f9c1e3bb47374e0fa45a33a480d92931c1e30c478e8c7f0475383e67492931c1e3d249168e7b2036345421b8e8118ca3c7473f823a98cb213c5a8836d182a382463a8c4b164236dc6328c611b223d147e38f2516d2381469982d70ef2001c00687831fd2389444c90a9229a13c472d8c3f1b0a3fd46628cc1197a39b43ed4e0f9bd648b47a48e09176631d46258c7b1d3231b48328b211b6e31946308c150da20db4707926f1bea1e2457b8f31193a3f6470f862700f23f949168f4918ea312c7078c7b0da249bc3c48fd90a3e3cc45908db700f2403c1008e11002a388c64e90711d3238245d98c6d20ca24b45fb8d991d9247dc46a9111056a371451f8ddb1bba39d45c98f429ceb33a473a901a9fcb333c7f28d5b206e37546c0522d9e923824674901b18fe08ec31e8ed91cde48b48d58dab164233a476c8e6f1d5a2d746108e7b1e92382463d8e9918da419454d8c751b6e33ac7358f4523022e4c8319293222a45f46a28cb09f8f332c63a8b211b6e28bc6b68fc51d36142c7e38e5a9e8b308473d8ccb1b3a31d46258d6f164236dc6c88f45001a38447988ec5254e3f7487f89bb0ff242ba7a2cc751b22308473d8d9d18962c846db8f4516d148b66108e7b1b3a31d46258b211b6e4a548e98d97119235a478e8c1f245a2da466e8df298ff345421b8e811cfd3d268ff8f49184239ec6658eaf18ea312c674901b20ca2a6c5908db718ca318463f8c211cf6332c6ce91ff1d5e2e2463a8c4b18f63a646368ce9203641944968d6f1a2a)) (q (ReplayFast.packedGroup 6 0x18f476c8b51232234448aa8e6f25363aac752909f209e267c91f90df1bca2f4c77d8da321da01dc6748fd302f2336472c92931d9e2f4c77d929b1d563a94648904f133e45cc91f90df1bca161468588ad1f663c6c6d185b7062e4542674cfa706be41446748e9509322c42674cc91194633dc67490eb062e41ac749921d1b96315c913529ba53648b47e98b851d9e04cc68588ad222e36dc71e8d4d1a8205e466c8e5925262f4c77d85851f663c6c6d191731a1e10dc7408e870c7a3b645c0904f013a424c18d8b5f09c6437c14e926b086240fc6f08be91bb63e0c5d7902ea4d73a9418b8d1ca5372d448c84be99f521e3c0038ec51cf249f41af9219a45a35a46b39219232949f673790ed20a233dc74a90eb24fa3c9a68ed22d053a368c66c91731a1e10dc7408e870c7a3b6484f8b11243e0d7c68e4ecfa45a3f4c0bc8cd91cb245cc68784371d023a1c31e8ed91702413c9498d0b115a267c7678ef317d24a6c935915517aa37545ec8b6f191a05e466c8e5922e6267c7798bd517be2f6494d8b852526342c45681771aae2d649168fd32536342c456817919b239648b9899f1de62f545ec8b6f17be2e045f48d0f086e3a04743863d1db249ac8aa8b8525263b3c73790ed209e02744ae90851c5e36dc27190df1d2e48b41928dd51d0e18f41af90391bb63e3c6e592209d2f414467b8e9521d63c9c6098ec31d252d668c88b5916b6445c9098d371d2d32367528861213e2d448c890851b6e0c6c2718b1121be0d7c81cd0391d2a3c9c60987d1191940e69168ed91bf643ac7358e931c9204f4795878f000e359c73c89b723292f5694d8b8502f2336472c9173133e3bcc9498d0b115a43445a8919112ba2f5481c922d1fa62d448c8817919b239648b98d0f086e3a04743863d1db22e045f4926b22aa4a4c767904f10c2427c5ed8db70636138c86f8b1106be3bd41738e990bde3cac3c78ec51ca23d4c7f78e93105e34925edcfd3245a05e4935909f19b239649498ecf1a1622b48b9899f25362d448c88b8117d2343c21b8e811d0e18f476c91551cde43b48279085247e437c5ed922d1fa605e466c904f133e39648b991911a1622b494d9085247e437c5c2895d222649ac9498ecf17022fa468784371d023a1c31e8ed9194e33a41af8e99245a427c4308cd922e6343c21b8e811d0e18f472c92930b0a17bc5428f2b0f1e16dc7628e5116ee310c7f7882f240e43ac5f98dfb21062afa5edcbdb245a3f4c0bc8cd9209e267c72c91731a1622b494d9085247e437c5c2895d222649ac84f92931d9e218468784371d023a1c31e80770b0a0d7c77a82e71d3217bc795878f1d8a39449038fef21d6372c4178dfb20d63a525edd05119ee43ac7938e9318ae390c72a83571e4540e67528eab176240e2692d0eb18f337ec74a4b119cde43b48288cf71d2a43ac7938c131d863a4a841cb2b1d2933a69168e6f21da414467b916f21d62cac7938e931c4e3a5284fccd909123a625bbcc511fd92f5669d8bd5222949ae94d8b8502f2336472c9173133e3bcc9498d0b115a161484981771aae3ce478d8b6f1a9e356c935915b222a2d748c88b5516b2416c5bb903aa32348b40bc8cd922e6343c21b8e811d0e18f476c8e6f1ca6267c790906ca5374a6c8c84d239bb605e466c8e592526342c696897320563a945bf8c9322ea3daa94dc17919b245cc68784371d0239fa59bcabf1e4d45566cd8d9919ee3a4c8755191a45a05e466c8e5922e6267c7798e091772342c729914517d22e046ab8bfb1c823b3480d925724ce494458a8d2b166233fc8158b9124c63a525f4cfd302f2336472c9173133e3bcc8278b3b17d235849128e6897d32d4491681791ca633648b98d0f086e3a0468588ad21a22fa4688919097d33f4c916817919b2342c4568d4d1cb24a4c9098ea522e6267c7798ecf209e394c687843702ee355c7048be921be4554889911b16e23ce459b906d2536348c6908abf1eb2401475487a9213d4a6e0bb8b37116a05e466c8c9321a2416c8a385ad253648b40bc8cd922e6343c21b90d10cde374c3d48fa11a4634847548abf200a3d6294dd29b1d312cee91681791ca633648b98d0f086e3a048688949146a4646810919121f52cde59b8b3b20b53c865a28f20a2ab355c0bb8d4d22aa33a40bc8e5319b239648419093205e34b482d8b37162248b40bc8cd9160a2afc7ac91731a1e10dc7408e7e9623199c588515582f2394c8b990d1133e2cec8a3822520d933a66958d2120b52fa65dc817919b23964949909323a21bd481d509f916a324c66c8e992537122488e4b8197022afc793922d1fa605e466c8e5922e6343c21b8e811d0e18f476c8e6f1a962e2c8279293253648b40bc8cd922e6343c21b8e811d0e18f476c8e6f213d4a6e86f929b17d1489666c8c711d31427e916817919b22e0455f8d4b1cb24a4c68588ad21da3ab46128c23213e2614912922d02f233645c08abf1ace23746a58b8b1cb24a4c68588ad1b6e2d744a4911522de3ce46cd835f1b564652912cc4524263b3c7918ea49ca748b466c91731a1e10dc740927b1d093c8675690fa970305e466c8e5917023f4c9168f2102f233648b9858518f64a4c7678d0f209e10dc7408e5321be48947528ce922ea4554853835f1d322a142f784891e561e3c73f8e51246631e488e8c431fdd) (ReplayFast.packedGroup 6 0x3a528a5d0d1086e3a0473f4f0f9ad23d4453b8f0ea393312c4db91c89c070a3c1628e2b1c063a8a597cd2b1612394c8b986b7146e41b45978cd2a4db336472c926d252540ae86884371d0239fc59950539c122e249128d2d1ac22ed48ab809d20a6356470483ff1f06391c1a188a320562c746e14b71869248925baccd91cb24a4c35f86531df540be66c89e51d313c2662682e7221a3c247f64c1d983230748254b119caa404a850cbaf1aba3e0c8508faca323371c73350a1a19a027287bc27d1b41422e85690a3048e1e643458dc69a3725cc912527d8a224892586d22d21a210dc7408e870c7a3b6473790ed2002394c4c38b0c99d343ac59dcdfb1e4d30b61628e98a13f3f4c66c904f1cb24a4c6f291d11e723aac86f8ea518a2324c45a909f1ed52f968b68cfea10b0c6c842523fa2ae1eea599d22d17f63904919924e9b8b3e3c5d79224a4db1f74936525d9bbe336472c9293014e4972805c8551d4136c663b90e0a4ef3a2493b50e3a1c63f4a744cfd3178e438a912cfd319b248948278e68979b48b45e68ba11db249dc7444b0d94f63fea868ccd922e6343a794c80f182e213c794913896f73a4c8758dfb1e4d45be876916e965341447934d09968a2e02744ce890c7939ce3b68e591ce5449e8938fd2978f1db45e38bcb1a12328c65391e6a11b1db46fe92a11a12328c6538cd09a6f3a947898d0925412fde9168ecd20364942622ccd91df64a4a63ed22d116a324c65189c109ba44fc7288c7d1ed6321471f4bc3a22e48b45f784fb178638246ab8c4515360da466c8e5317ee4354752843717663e44740894d1d0e48e431e8d2b1db239bc94d4c4597de17a427d8d57188a3da469b908d16a248b44968bcb1c122ca47048b7b166225347c8929b1cde3b64868863c96532ca45d98f83204e39dc6ed915f203e2c245868db1157e01ec94d900b1cde3aec7588dc51a192ca67e98bcb1c123c4c86890e10c7a31c476c8e691cde338494d8b2922be2c2480f508da45a34dc5e18bcb1c1233647298bf71d4a10dc5d98e811d0e18f476c8e6f16a23c845a79021203e19248b48f91129a4232849cb09160e2f2c18d8293203d2e067568f26a427382442c8aeb1f0943469168bcb1e264a8421b8e811d0d4a6e55f8ead1e4d45168a2902a9d9f355c0bc81771a1633644568e592526394c767929b1c1245148689213245a3f4c868817919b239649498ecf17a63bec64b91731a1e10dc7408e870c7a3b645c0904f1a1622b44cf90931666379491f8f3917ca437c6d184dd1dba22d48a88c2d0c162cea599d0d102f2336472c92931d9e342c456858516663f4c84990d125363824767817919b2413c68588ad19d2437c93e8d411a3648b40bc8cd91cb24a4c5e98efb0fba368c64b8ca316fe422c22f8647243e450c30585b721ee3fb47d48c892141422e5bf817919b239649498bd31df61f746d18d0b10e23dac845860b1ba645446ea91cb16a2464268dd11709f62d448c8527d9d9e434468588ad223613ec5a8919096673c6c6a7911b09f62d448c852139d4a2e4c7558bb32426445c69b84fb19a62ccc8c84ce9a45a05e466c8e5925263b3c5e98efb0fba424c8688c9722e6343c21b8e811d0e18f476c8b811a1622b426e8edd116a487c6a6860b22322cee5bf8f6aa12743440bc8cd91cb24a4c7678d0b115a161484f8f391e36353c88d84fb16a24642868cfd302f2336472c92931d9e2f4c77d929b192e382482790d11342342c4568585212605dc4cf8d571b6e2cec67490df09ba49f46ed8d1b1a1605e4729929b228a382466c8e592526027484981771aae2e4c7558bb31f1e25345884d1b9d4a270484f88b51e723c6c6a78d1b17d629cc88a915b205e2dd45b88d5d2296416c1f18af316aa34a293ecfd302f233648278ce921be342c729929b228a382472c92931d9e2f4c77d909302ee355c93e8b33244e27047528b931766334c696902ea44f3f4c94d8e0924fa2ccc0bc8cd91cb24a4c7678bd31df6413c67490df09ba325c913922d1fa649f45aa929b1c122ccc5a081790b0a336472c9293170245cc68784371d023a1c31e8ed91d9e2f4c77d8b3b209e33a486f8edd1e36353c79c84dd1b6e342c729914521a226840bb8d571a86369c7348d2d176e416c6699147172629cc7528fad1f2a22d46918dd31c35489e8a8913f0c16489c7e9817919b239649498ecf17a63bec94d8c971a16394c8a28e09209e05dc6ab88b508be3a947bb8b93176634747345227a44e342c0bc8e53253645147048cd91cb2424c0bb8d5717262ecc58852279d4a31447b54d1b9f5a3cdc6a18dd31a352c468178d1d9a5a334a93ecfd3245a05e42c28cd91cb24a4c5c091731a1e10dc7408e870c7a3b647678bd31df62cec8278ce921be3b7478d8d4f1e7213746db8c971a1622b48c88b5d09c644545bf8b931d4a270445a8f6b06ae182c72a91511afa470c93e4ce986360a4c8c84edda2aa368c64b829d09ba48743c888e50b6e3ea47d3835f11aa33dc8758e931ea6371476e529ba45a3f4c0bc8cd91cb24a4c7678bd31df645cc68784371d023a1c31e8ed91702413c68588ad0b0a267c7d98f1b253648fc75590df1d4a2d448c88d1122aa33a46db84e3062e3472674cfd3245a05e466c8b810b0a39649498ecf1a1622b47d98f1b22e6343c21b8e811d0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43a68748fd2a25348b48945183a45a460a92ad22d24a9389e9168e26a46748b491951a9a45a46a2877d22d21dd359e9168d66a1bf437c7e94e87a45a3a1a78ad22d1e294136916904c9cd339a47e94f11a45a37e2823d22d208d471e91691c69a4748b47664f3fa45a3cfa7c0cd291e4d334e5988b1b19a634f47c04ce99cd633a2815cfd3245a336472c904f252643442c28e092056348c6268f111706452c86f8cd521563be423781a5113a441c45a83530f062bbc1e38e111d4a3d3484d9103133a49f47778f7d18f6325c7db8431243a35f46d38da91e363a647348ff51aa619b48508ac51f72378453986ef186e3f2c72f8e5d200a3b327bed22d1dde3c4466c8f7d20562fd472c90d1086e3a04743863d1db239bc87692930b0a37b46e28b2f1aa2482a597cfd319b242ac827914b21be3be445a8ea517623564788927d16a638245c1902b157e02745978d0b24e537167e98cd92156413c8a590df1df222d475285851cb24a4c6f68bb11df6147c788927d1a46313444e8cd5034a441c7718dcb1c122e0c6e28e630eae377478d901d0bde3a62905d051198d3ede64b91509ddf3f4c6918c4d19b2413c8a590df1df2227466a81a5220e2bbc68b878321560d4c8158e592526364c77785570a3e257c77d8fb7192e36148a84ef99fa648b48558f7d19b2413c8a590df1e22434421b83531df2305c90550ab9fa648b47be8cd9209e452c86f8f1121a210dc8558f1120562afc53d90aca1573be460b884f241542b691690ad20563df47888bf521a210dc7408e870c7a3b6473790ed20a2331a856cfd31a46313466c904f2296437c44e8cd5034a441c00690ad2156428c7718783205639649498eef0a3e055477d8dc709ba325c7338e3922a2320c6d04f7d9fa63364827914b21be348c0e5902b10ee33546268e091cb24a4c60a836d1fc208047089289220e35e46bd85790b0e3df477d514b9e22348c8158abf1612452c6338d0b161a3c4466c927d24e23a92779ce3320a739ac7504c6799b23c44633927d24e23a92633d14b1e22348c8158abf16122c3404e8cd91cb238247888b8322e6267c0bb92711d4a319c8298ef308623e0c5d79224961b2c3470e80e321d639ac9168e0920563c446a390d1086e3a048a58c151a463a1c31e8e491b563ec270eccd91cb2452c60a902b10ee36bc6918c4d252633dc5aa87d108b242942bc8efaa4e3348c92e914b19b2038c60a902b10ee3134649870d1d323f842579270a29748b486884371d02452c73f9232a2973c448158bf5198d335666c8e5919aa4a4a788d22d1a463c4486884371d0236446798e331cfe3b32788d22d1e220034762914b16a6348c626902b21a210dc7408e870c7a3b646d591311d263a82788cfd3245a33648278f1121be348c8a581a516a6313472c90d1086e3a0494985851c3a44246f2925d16ea3a9478d8d1b1e9638245c4902b157e2c2472991730e92371435b8b5120d93d2e73f8f4a9e23348c8a581a5189a3c4400690ab1d8a3cc47718e9f205611bc66c8e59252649bc6b986631c8643fc600921b0a3e3bec64b84dd0ade45046d38da91d323684642908b187a39926b9d22d21a240ac55f84371d023a1c31e8ed91d2643ac6fd8cf7113e3a5274fd22d1a46452c8158e9f19e638cc76690d1086e3a0473f514ba45a452c76690d1086e3a0473f520b9a46203c6268cd91cb24a4c6c98d69241645342bc87831df615bc666514b9a4640ac55f8e3324ce39ac783914b233e35cc3c88ec511ba003444f922d1a4636446b78c4d18be40ac66c8e59252646a475c8d691eda48bc4db8d8d1df6453c657904a9ae748b49338d23205649848a586632036313471a8d732351348e916902b157e382466c8e592526452c7668f3f170a348c8e3835b1e72499c81791bf1caa0d5c84f4d23a0562afc58c8fd3245a336472c8c212056452c9198e95182a21dc6278ecd1c6639ac78390eb1c123cfc9298ecf209e4a4c69192671b564254916914b1d9a38cc735902b157e48cc74a8d2324ce313c875884f14f634a284ad0df23a20c6c842817106d2425483090db016a2d8c8158abf16122c325b1d1a91a5235a41ac8dd51fba005468b8d8d1cbe27b46a3927d16c6336472c92930b0a374c8ca8f6f1b3636cc78d86d519bd2d8e7c38f9b0626372c3de4d239fa63364815904f0cc60a3c691922d229640ac93191a921a210dc5b181251d6e3aa49168cd9184239648a58ecd1c6639ac7838f3f1c1240ac93191a91a2222b485f89491a9a35bc6ce92930b0a373c6b69283245a33646108e5922963b347198e6b1e0e3cfc704902b24c646a4688854102e2353414790d1182a21dc6278d57157e34ac94985851b7a362c8ad8e2d20b63b147118d430f1e00547b88dcb20b2029478d902f16814166916914b1e7e336472c929323a230847668e331cd63c1c7048d11212a02d42a0905902e225245a8912117ba3e1a941ce5f0b5a3e840528f1b1b3246ec6d291470f212d8e916914b1e7e336472c929323a230847668e331cd63c1c704902b24c646a46889095016a22b485f89491a9a0a3c60a8877189e3e842d68b631cbe3e8c6c58dcb250638b2691cc6321bd451e8a7904a9683374c5658fc306763972913c7d11d2934a66fd8e9510ee2d52890ccd91cb245cc89091cb1de52d566fd8cf71dee) (ReplayFast.packedGroup 6 0x3ef46ca8aef1d0632d2913cead244e466a8c7d293231e37ac6fe92a099072afc8758dfb190633da7fbcdef1fee31d259dce591d154a4e72c876d25253f067e992a2988b311472cce591f8243ac59d8ff5157e29ec67b4fc19cd638cc7e08d229cb339645d391f5179236845f18c5b18ce39cc5df9297174249dc21b8e811d0e18f45e68e6f244a09d47ca8e6b1d2636445f28bc91b42449c8fa8d9118b63b147218d6697cb00348d28ccd1d2a2f946db880f165a3ab455f90e91aaa34840528fa10b5a2c347244f95967643ac6338dfb1d2a47d45d09277086e3a0473f8d2324c2499a7fad1f518ce43ac6fd8e9501c62cec72c8ba7179236845f18d9324512f266d58bc91fea304c8fa8c591f2a33245de8ba124ee10dc7408bc51cfe3d625e4cff518263e546648bc923ea31645de8ba715ee08047088ccd1af6453418b90a325452f1643b8fdc979347d45d38e7317922f1423191e69feb319c5d09277086e3a0474a901b1cfe348a5dec80f23e9479e2b791e697cb30946338c23179a39bc876900117c93e565d38e73177e2f346548f95177a3fd45df8ba71ce632a45de8f95165a2f34938919f16f61f4443b91f518b22e9c60a90a51fba15e43c48af7238641ea7faccf721d63a4c6338bcd1cde43b48288e951fea49848fa519fa3ea319c8cf8e331776348a8cfce6b1857467c615527198ce2e8493b84371d023a5480d8e7f1a452eee5d09277086e3a0473f4bbd974e39cc5df9297174248941e98bbd1776354c0668fac965b319c8fa8bcd1cde43b4596905101c63a527cacba71ce62efc94b8ba1244a0f4c5de8bbb1aaa3e52596c6f323e948f6596923ca49f28bc89a4bfb97f63904919924e961b47d472c8ba717c64a32633cc671eb22e8493b84371d0239fa633cabf18ce2c345d09277086e3a0473f4b0d913e46a2633cabf06b647d46e08eb9174249dc21b8e811cfd47d65d09277086e3a048fa8e7f1e7d3b1e7639194a3eb2e8493b84371d0247d480d8e7f1a4547d68fa9251174249dc21b8e811cfd47d66ab8ba71ce62efc94b8d4f174248946958b1923e9449e16283af224d3df63798ccca4f726dc47390fc99ff33fc88c4b3ba1d62cea8dbcffb24f646da67fcb5d22293d1e7a38cfe977f2efc7be8b19157d3df67be8f589907227c74a4eeb88b23eda8d2c0e323493f065d09277086e3a0473f5253a1d637ec7934ff5979a39bc87690511e4d4a36626928c977f2e8493b84371d0239fc5df4f7d974249dc21b8e811cfd47766b487d106b23eba678c2d92349344e663824f06b6344a7b2cb2d10aa48f258ac5ef064a3caa5dfcbbf17f63904691901b162a33fc7b28f3f24a234ac5d092251aae47d46a69257174e351472f8d4b24ce26dc6788c4b23ba1e447628e551c46495446e8357002a3df41af90e91c6639ac80d8ba124ee10dc9128a9b0f8230847fa8ea124a63a5418d90851c5e2cac8358de51b4229648724f7d97f63904691901b162a33fc38f8f7c977f2fec7208d2320362c5467f8f651e7e49446958ba1244a355c8fa8d4d24ae351472f871f1a96499c4db8cf11c122efc62591dd1d8a23747becd691f693d967b28f7d1a46406c9288d2b19e23f027b2cd231c6639ac875901b24a233dc7b28d231c6639ac8758cf7203649445fd8e41162a33fc9308a7b24cd3d9644f8e94a3f71c7c1548f6523f53df65d38e7317922f1435f865323cd476e38f89b7035a476c8bd4fc19a4638cc7358cdb17f6390480d8b1519fe48a4691901b24a23a547e08c5306b6499a7e0cd23203638cc7358d6919b62fec7208b1519fe33340068aef1d8a345c6d58cc71f8148a63e88d6918263164666800d15de3cc468b92291ef933c65d092251a8236548fa8d571e7d2efe5d09277086e489417e8bbf1776374c0b48cf11dd63aa475b4da1974243847898c711cd138e68a58a9b1a21369e64a878915ee080473e8f2320f627046d34e679bfa4a826e3cd8f027a3ea2851c579189a441a856ce4b2211407665b8e9498ef31dc939d2771617423474c4c11982230345854da79b4e13748a84d51960a43ac6fd8b3698f343ac24c8c78984f4a8475e8ee91be1457676c914b02f239ac7498d471c913eee8a58a9b1f753c3e60b884f1e1d3d466c98c4d1ad2308c6ce8d6f0cc626dc7a88e9d0f220f44762915d001a412c666922f195e309a75ccf3f1a46485c93352119d724842905cc1721d637ec7938459166e36bc38688771a52482c86884371d0200547118e7f1a4638cc6a88a7b19e5482e6d58f709aa33a8c648ccd9185937fe6c8910d1bfe3d4a84dcc9121353e560528f94965f20bc7fc4dc58bde3a628e6c7a9239930de6278d289f7339fc6798d231c65310e7488fd496bf3e1c5af8f9ca34b31646664cb59f4e32d47e1505d99b23964949902b22e631ec8d2905ca15742ac2db4ff194ee4862790d0d1086e3a04743863d1db239bc7904fef9fde310c7f850a1989e3fd277dccd91cb24a4c192829d1df53fd63e8887718263df61ac8fdc9ddf36647a94fbd9b2a4432822d0451c0e3ef2881c3af18ae3daa84dce5506ae3be293fcb8924fd3be61628c57095e3fb2674d0d1086e3a048c18ce8a15736a44a1915099ab3b148bd51579aba0f8c8ab514b9d5e40aa66dcdb51d713f4e66d8fd29bf348b46fc527ba45a49ea7acd22d1eb1)) (q (ReplayFast.packedGroup 6 0x6b466a82ca9e0b499c6798f1d1c92336c38f83a11eb942ce8598f9521d637ec7938c77086e3a0473f8d231e7e397c9338cdb0e3e26dc7b750b398ee10dc740839721663f3473f8d229f9b3e548758dfb1e4e397c93381ad1f99476e7628f0aa39f473c6394f979bc6328c6538c4507a6353c8538fc8a39f35748e78de31f2a31dc21b8e811946329c62283d31d6e39fc6918bfb1f2e31dc21b8e811cfe2fec6ae91cf154a35a48ed4f979cba3e5c7ca90eb1bf62cdc6ae8ca3194e31143778df11bda2ed458d91489f2f3cdc7cb90a71a82352479f8e5f19b647ea8edcde3224e36c47ca8ca3194e31141e991db1f9237948538f3f1b26316c66d8f051ed9473e7ca90eb1bf62cdc63b84371d02328c6538c45239e19641c88eb71cfe357c72e91f50dde31cc6f881fd18ce37b28facbfb1a46378c8938db11946329c62283d31e6e3e5c6f290a71a8235246a991db1e7e397c93384f518b63db40d6800d1d8a43fa893cf9521d637ec59b8ca3194e311463b8437224e3b5c8fa8b211946329c8938ed7252e3e548758dfb166e36d48b28c45238e38247728e95189e3e046518ca7188a24b493f8baf18e53e066f88ded20d237547c04b219fa62c8463951f59946329c8938ed723ea3e548758dfb166e36d463b84371d023a1c6228a9b18423c1c6b48f27179a3a543e883591d663e548758dfb179a3a541ac8c131e4e1f446b491271bbe329c651884f06da480c7e28e191b2629fc75f4eb39fa6471c7048c4f214234a484280151baa345c83491dd1b1a37b46c98df11e3a1abc2188eb31cbd471e6518ca7188a31cc1f191b4979b3e548758dfb1e4e328c65391271dae47d494b8b3718ee10dc7408e870c7a311449691651b5e2e541ad91f91c123b945e68fd314ee471c6c98f5123f637aa8e3cc77086e3a0473f91c699e3364c67851f9972a2ecc8fc5127a24e2efc6cd92971f2a43ac6fd8ca3194e45947938e57224e2efc6d58f9514ee366c6b490eb1bf63c9c7d788dd1e6242846894e579fa6395c8928e091dca346474a5127977e449c7e98c77086e3a048f88d9b18ee10dc7408e7f17f626dc90151f1a4ce39fc6915127a52e3e548758dfb18ee10dc7408ca3194e45948938ca3194e395c5df8d9b252e3e548758dfb188a24b45d986611f1e47c45ca8be51d2a34645bd51279c123b9474a91271cfe498c5fd512798ee10dc74092671cfe348a68cd1dd1a3242825dfd29718ee10dc7408ca3194e3114496835f1cfe3f4c6918e57177e499c8938b95165a1d2487951279f2a43ac6fd8e9518ee10dc7408e7f24c62fea5dfcca3194e395c7ca8bfb1a464a5c6228179193644947048d47177e397c79f83a10e3e336c7ae52979f2a43ac6fd8b371946329c62282fd18ee10dc94b8c7312e63b5c8938bf31ba605a41af8eb71fa63aa472b92851ace2cb474a4bf39946329c63989731dae449c6cd92971bb63e548758dfb166e31dc21b8e81188a2a6c3e08c9f193632647e1878f000e16dc73c8bf318423c1c6ce8d6924323fc48ee904b1b6e336c7e98e951ade1d245958cf31efe460c5b28e2e965b31dc21b8e811cfe348c8e38bfb242e499a6b3cc77086e3a0473f8d2317f6498c9335127a52e31dc21b8e81172a2e4c5f292671cfe348a5f2cf9518ee10dc7408e7f18563cfa7cacc77086e3a047358e331cfe348a892cb8f1766328c6538c45125a198494b8f8e96b70d246394bcd9a922f345ad8baf18e52d6e8fa8b891946329c62283d3125a31cc69689731aba46d47c18f8f1f9249fc1a18df11bda3564834902716b62c748924bcda3ea2e2463b84371d023a1c31e8ed91cde43b48008ca3194e31144968bb318e625cc6ae91791f1e0f8c0d5916c97431bcc8ca52978a2231ca689cd131d2948169028db0977f2e0c6518ca7188a2a6c0bc8d4b222a031c7ab4fcd993e326c38f8fcca3eb329c651866d0eae47d2739ca77182e44da633cbb522912f866ae8c72a3b7348c7198e6b1dfa35046a78d491aa63cfc72f926719b6476a6d0cca71946368277ed01b1e4d2dee63b84371d023a1c31e8ed916f52da63c18b68a36f3a1c31e8ed91cde43b48008abf1a1246da8b6cabf184645b46128efca3e3328c6538c45125a2ecc5c991f11f1e2f8410c91f4a14f328c6538ed71ffa429a6d0c9df159e47d25e4c00d101e31a28facdf11bd941fe83f9242967f452c54d8c6d199e3ecc6f850099942329c6fa4e8b99261c347b550359cb22a6c6ab8e0917662e4c7b49119204e08648b19034a2cb45949494cd199a24a4a778ce591de23a2c2618ca49de31bf4778858520123af263dce5918f5341e72c8d06a14f429c94951ad9cb246b27f1d2931a823f8a902d2052525388671092929dcb4a4c72c8ee4a31739648c54ed79dae4a4a8bad17525253aae7559292a247396459f91229d9339647644ca999524a4a67cce5919f13b5672c8ed4a3a347449494e579cae4a4a727ce4f25252c9e72c8b269beb39646fa4ded9bda4a4a5d1ce5917452f3e72c8bcea06739648194c6d9cb231b28b3ce5922cd40c672c9030974f396481a518da31a4a4a78dcf1b2525333e72c8ccea3ab475479f4ff59b46325c26e913e9bd7392467951098ca63134884528d9b124a3293ccd4f172244628e5c6af2396233c7d14dd19ab63742892c92701b2370c93c9124996b) (ReplayFast.packedGroup 6 0x43366ad8d5920ba33645b88ea51a3640ac5d990d1086e3a04743863d1db239bc876900122963c847298b6b171e354c8668cd916e23a945c78b6b1ab240ac5d9914b1ca6267c8e28176a19b2c8c7ab8ffb16622c648a290cd1a7e3eb418a9166a0bb33645b88ea50b0a19b43ab905ca49733645b88ea50b0a16341ff905d98f637b28ded02f1b4646f477587909c8f43ac9298c791bf62ffc74a506f9b461abc8e58f851ba6375483751c5a38a391a5b8d0d1086e3a045b88e7f1a452dc65b88cd920ba492c1ab926719223dd474c4b718b0a2dc49368f1b24ba379466c904f22ea437c86884371d021c3480590d1086e3a0473f8d22a017406c7198e951cd6402c59b8d2b1cfe3cfc6ab8d4f1722478488c4b7196e2417486884371d0232447dc5175916a45d49258357192633646288ff3095e3a6282ed24b06ae324c86884371d0241746288e7f1a463904719870d1cd63fcc90582e7188939067209233198d2dc6628924b06ae324c66c8fed095e3a6282ed25d21a210dc740905d18a216149368f1b1aa62dc486884371d023a1c31e8ed91cde43b4800914b1e42394c7678b8b16463d5c7fd8db914f639fc7208b331a4648cc6638e3324ae21dc7358f9524161e246228c9d05ce32ec51f505d9cfe3cfa8f0c54123c2474482e51e18a8205c48a5902b1ca64782925d24b21a210dc7408e7f1665492e86884371d02492c5ad8cab18a2395486884371d0239fc6918e350cc6499a5add2571cfe348a655d24b157e383486884371d020d6c73f8d232466495c7ca8e94a0db3b8c6c98f7c9f2b1c343e88f94a497395455f90d1086e3a046d58a7b18a239fc69192670cc632447264f95982a317443b8f70a3a340ac7908e5322e647447ca8a3b0bae2d44925906d0d5e13ec7c28cab222d3e568e88d5720562cc4695914b1ca648e488b84fb16a240a2925c171025e3e145f89116a05340ac5988d2b22963c84729917320da40848b49028986f308486884371d02460c8948e6b21d63c1c805811d186e3a52792c459182e3334792924b0f053c9664b8c1708b23c926d8cd950ca6333263bc66318ee414c6c88d6f0f223b140068d5122124a8a63bcdab22f546de6689276a2133b140068d9d0ca644246178c689aa31afc88651099d8a00343c88da322120aa48a34fa19aaa029408e8fa0a0a7414c6a891b718ee10dc7408db11f2a39fc6914db19b622d6c615905398ee10dc7408e6b1c6639fc6914db198ee10dc6d88e0920a63a0473f4db19b623bf46918c77086e3a0473f4db1957e36c46518ca7224e3b5c63b84371d02473c53d8cf31c6639fc69151cf957e473c63b84371d023a1c31e8ed91946329c6228cf721d63a4c9458c729b63473c63b84371d0236c463b84371d0248d473f9232a46b328c65391271dae35546d58b5b18ee10dc7408c4515363a5460a8c55246a429c73f8eb71a4621dc5f08e23002a3f747158db724092f8662a8d551946329c6228a9b18ee38b47518d8b1bb6397c5f08233014a085488d8fd31cba36fc70b8ceca46b31dc21b8e811cfe3cfa6d8d2571cfe348a5f0cca3194e31141e98be11f91449e8938b5b18ee10dc7408db1182a48d455f8c77086e3a047ca8e7f1a4536c674a8e7f2465449e77e8d2318ee10dc7408e7ea46b36646b78d9d194e328c91a91ba9ef33e144fe8f789f2b473c92b8a7b24cd414e8e78d2320a6495a91acec3185e48d2829cd231e7e38cc71c905296b7473c63b84371d023a1c31e8ed91cde2d6c8b787a1236f31dc21b8e81236d2d6e63b84371d022d6c73f8d2296b7473c44f9256a39f36ac6b48ca3194e473c76b8b5b1c66366c7ca90eb1bf63c9c5fa91271b6236747858c211b3a328c65391cf1dae326c1af8fd318ee10dc7408e7f16b6366c7ca90eb1bf63c9c8938db1188a2a6c64f8c9918ba0d64850878915ee00541008c9d20e6412c68b8e1118763b046c68e5f1c9e3cfc882916b24813c2e6638cf31ade315c10e8f0b1d8a46f2727ce4f1ed9326e5ad8ca3194e473c76b8d9b1f2a43ac6fd8f2717ea327c64c8c9b000e39e46ce91dd210235bc66392669937328c65391cf1dae366c8938db1193632647e180ad1dfd2d6e63b84371d0239fc69151cf98ee10dc74091cf16b63c146b48d9d239e376c7ca90eb1bf63c9c8938db11ade365c62b89b723b62cf2782d2671cfe348a8e7cf9521d637ec79391271b6231dc21b8c9f1932473c6e98f051ade365c62b89b719ea317c66d8da103420e5c8258e111ad63db475b8ea91562254c7e94cf598ee10dc7408cf51cfe348a67acf9521d637ec7938f05136e449c6d88c571b2e36ec63b84371d0233d41e88f031f9a47ec7828f9521d637ec79389b7224e36c462b8cf51d8a23746cb91cf1ba642cc6f18ca3194e311454d90a71f2e089488d8db7232947ee73f8f3e9e0b473c6e990b31bc631dc21b8e811946329c6228a9b1cfe348c9338f051f2a31dc21b8e81239e374c73f8d2321d637ec9338f27166e328c6538c4502f2364c66d91fb1cbe351c704928b18e53c1679f90a7171633fc7cb50b39a82353c6a48d5321653e5e7ca8ea09b43364c5d051cf9f2a43ac6fd8f2718ee10dc7408e870c7a328c6538c4507a6326c8e78fd31b422f847cb8fc91a8235246a98f0518ee10dc7408e7f1f2a43ac6fd8f27136e348c79f8e5f1f9a))) (q (q (ReplayFast.packedGroup 6 0xa747d34ce7a0a63fd480a5075a0ea339c6b28e7ea0eb41d468784371d0239fa83ad1711d96379c4c38eba9ac7358c3d490e3209e2afc83a81fd19ce47347388c44a0eb2afc6cc8f531c460054625835f0f52374c6b28e7f1a4637b414792589ac7414c3c789f51b323d4c3c88d631d5609cc6d1901503aa0f4483a88d51caa275c809912f12fe385460890531b323d4c3c890ef07a2327471189d7189635bc4fa878f001a27443679177228636647a983d120ea39544eb88d503aa17bc80988e1225d450e95191431b3e368c6068fa9208e21ec60c91469823304461190469d57414c6cc8d6f1f5217bc43d92a31b3e451a6b1cc19184a411a8a1d0530f1e0d9c8a192a31b463ea28a1d05310f6322413991050c9e30fc8a192a29acb38dc6938d649bdb406c92b889f1d29311668784369acb46f47408e37086e35949508b991dcd496660a887706da3dc28e2cabf21d637ec67b889f1d2a31e46d5836d24852cce1e98cd897ef24b466c4efb942a33628dec2fd19b140be41a8cd89923130c66c4f1b9536336268dc71119b12dc60bc8cd8a05709d466c50d18f8233662c28cd921a240ac21b8e8116e23a945d98d1b1e3632446cc902f237a3bec5fb8e7f1666348c7198e6b237e47147629259188a2f246f691cd1e7e35646b1849f1d56425c81d4bf7a1a210dc7408e7f17ed31162c28d1b1e3646f477d8c91205e33643c792591e56371462251bd99b2413c86f90d1086e3a048de8e7f17ed46f66d591bd21a210dc740902b1a562cc4814922516fe492c8158cd916e23a945d9914b1ca6355c0c78d4d24912dfe73f8f3ea05336ac2c28d1b1e3632448178d9920522dfc59e87911d8a00348c18b75221a31146d18eeaa05340ac66c8b711d4a2ecc81491591b6e2c6c8158b31160a492c66c8b711d4a19846488dbb0b0a346c78d8bb31ca645cc18d88551ee6080c26a85c9211e419c843905522ae2e9c7c88ded00de325c75385691baa33a45ba921d16d133a661b8ce8a05340a48ac902b166234ac5828c911b7633645b88ea51766452c7298b970faa451485d8f72a44b161468d8f1b192231dc86884371d0239fc59951bd8b0a346c78d8c91205e36645bf9183167a2dd43c88ec5001a44346228da31dd5460e66c8b711d4a2e4c64890d1086e3a048c18e6b238940a68148d570b0a346c78d8c91205633645b88ea51766434421b8e811d0e18f476c8e6f20522e047508d591cd637b48c18c4b16ea46f28accb1920562cc46958b05249633645b88ea50cc2346c6488dbb1766452c729917322b248945d49239249633645b88ea5205619842c28d1b1e3632448178d9921a210dc7408f211ca645cc6ab8b971ab237b464b8c7b204616146ac8ded18f6452c64b8d351a62355c58d902b16622c146d5924b19b22dc475286611a363c6c648902f1b3236ec5d990d1086e3a0485d90bd2182430c86390c9219618b423f50cba1963dcc8858d030b0a35646f68c7b192e34d46988b971aae492c66c8b711d4a40ac3308d1b1e3632448178d9917663c84729917321222d3c91e86af246236b45b08b6522563eac62185851ab237b463d8c971aae492c66c8b711d4a40ac3308d1b1e3632448178d9921a210dc74090d5066241bc5ba8cd298873e445f38c43025e0cc483390d31d4e15a46ea852d1a3e3a447ea8b7518a648749474fd5992236ec86884371d023a1c78e8ce924ae10dc7408e871e7e3c7480292671cbe3b6c72e866312ee299c8e44d038c9202d47c8806f17de2f9c5f6912b1a063e147d1852d1faa347c7488b3920de2dd4669502390e2408c8378b751cfe3cfa91cd097228a48e432480b50b6a19a43d282c322ae2e9c85d8f9117863dcc0378be717da2d448958f851f4640a4621852d1faa07d469f862d05a23f6a69fd1671a7d310e357924b1a3640ac8e58c431bed334e73f8f3ea2b334ac9258cd916e23a9481586611766452c7298f8f0d6e28dc04e915919a6438a648d02b19b22dc47528bb321a210dc7408e870c7a3b6473790ed2002413c8a58f211ca632445b58b8f24fa342c86884371d0243342c28d1b1e3632446d58a7b2352366c1af9202a353434421b8e811cfe46a2866ce7f17ed342e86f866124963e3c35b8a37013a19248ac8d0b219a34d45918ffb19a6438a866ccd916e23a9486884371d022e3c84b8e7f17ed310e0828d1f188544b64b28bef2259324686884371d0233cc7198e7f1a45455e8158cd916e23a945d986f52076358491252598b0a346c78d8efb1fe9346e66c8b711d4a434421b8e811a362e3c92c8d1b21a210dc74091c51cd638cc73f8d22a4b333cc7198e7f1a45346e66c8b711d4a346c8158bb321a210dc7409259146e48948ab8e7f17ed496692c8c911a6a34f4866905d19b22dc47528d1b20562ecc7c78f8315d62f9c912923f1f59496682e8cd916e23a9468d902b176619247c78aeb24b24892648d0d1086e3a0484b8e7f17ed43362c28c7b1bda433464890d1086e3a046ac90971cfe2fda648d0cd0b0a31ec6f68d5b20ba33645b88ea51a3640ac5d98649207608347c75097a0562cc46958cd916e23a945d9914b1ca6458c84b50cda19a434421b8e81238a39ac7198e7f1a45471666c8b711d4a2e4c5ca90d1086e3a046158e7f1e7d43362c28c7b1bda433486884371d0233cc7198e7f1a45) (ReplayFast.packedGroup 6 0x35a47da871f1cbe351467691129b1b32bc6918bfb24a236349338d97241e26dc8c28ec511ba3d445fd92511a463634933920f1d8a23748c289b71b2e2e827a8cf3f1f76397c38f8d691f6936369198d12a30b46146578d2317f6494432c8d8d1cbe3eec7a88f3ea30b2fec8c28c771e3643448de8cd920a649448c281691bc63d645fd920f0f22374c9198e95170e32bc5958d231b6a39c47dd8e5f1b1a3bcc88991171a7634e47198e6b1d4241ac6198b1b1d6e448c82991bd23160b346878ee718e9448e86f8ff7209e448c5ec81ab1bea487c7894c7798ee3cfa8c2d2331d2a2e1c6578d23230a2fec90b9250a30b3cfc8c68ef392ba3bca8c6cf1b2226445c6a7904d21be0eac2ee918c9b1b2fec928920f1d8a23744db8d691b1930b66168f6a995f48cc74a8d231d723cfc2718ea11c6639aa75ccbfb24a2370475c92331a2549467ac8d231bd93d6655f8f589973366c6cc8ebb23352e7e8178e8119ae10dc9508b9b173e32e2826d053199e413a5e3cb491d592e968298ea11cd638cc31e8f1d1db22cfc939cea11cde3a4c7568e9524ee414c43b927319b2414c55f8e0907c62edc5d28d57166234ac5848b07172646d4813918f22be46ec80f87911d8a2f1c826925524a149ce69b8e0324e53d8e7b18caf1bca461493b8c9117ee33647048661157e0f8c5988bb70ad22e3c6508bd123323af46f891b5231e2c245838b051b6a3dcc10190d720ce3a9c0378e451bb62d745a89020a2772f2c89d83e324ed3b1e4db8d971d8e44c281ece6f1d5a40f28c2d0531df62e4c5c78f631c1219846508de5230a382455f8bcb24123bec5c98b8f1ec638243308de50ca63b8473790ed241a1abc7c28db7023a45548288cf71d2a43ac60b8fc2a413463c89b8e6707c633f28c2cdf118da343c5cd8b4923b23e149068db7019246148cd8e951d763054904520d9d4239ac7198f111e393f0e7618e92a07b498c74a4b5d9df633646cd86af16be3e146e98db716ba40f46f08fc3238616da7b1cb951ec53bc68298cd9176e379466883251a6e37bc3308ef11ac24832744ce0913aa2afc5958e8916fa32945db92769d13336455f8e091bca384c89e89d525422cec7748caf1ec63af45c68b951be23a240cb901122d23bec70488552396374c7888f1d1b3e499a8b4cea11cd638cc7888f1ca0233d8c5c88abf032e227c92b8f111e393a267448f1325413d8e55f8de51ec638245a8901122d23a843ee918f227a39ac7198f111e392df67048abf07c649da8b4ce0916a23a847358e3313aa2cac6958b09160e3a2495090211e2645a45d98b7d1aae3c4478e50119bca40427b1cefb21a23c6c6f288551c12275455f8b2b1efe2d9488b8b49163644ec5b38fa31ba6227c7b192571e223c727b1d0d11e36379455f8b2b1efe2d9488b8b49163644ec7708ca1195e3d8c6cf8c04a26f44dc66c513ba0a633643298197231e34dc89bce67236a33f2808c653032e40427b1cabf21d63d8c77d8e091bca465c75091371cc236dc53b8bd1195e37bc75e8df12396374c6cf913a9ec7227c67b4c0586b63a4a89ecf1b0ac649e2744d05319222cc469b919907c63a22808d18f17ee414c8088bf716122c1c8278f13178e47e48108973174540469508d3723f225cc7444d9f9b3e365c4db8d6f1ad2308c6ce88dd20223ed438f913c9b3f3b14907513b9e3644dc8cb92a11cc22f4475e8df11bca36dc8758dfb06b23a549298bf5198e31a4933913b1e261f748c792791e223c7289dcf1b1bbe2e545e18f111e3944de5fb8de51ad2465c7308459182e382495090eb1bf6494c89a914d226e44ec79881a11b3e366c8c78c051c12465c7308459182e35a489a9137227645340d08d9f1b36463c6cb8f311bca31a48758dfb24a627046f78f631e36494c75090eb1bf62fd46d78855198e49e49338f111e393d8e74a87d11ec5301678990a11d2a47e4605c97324ed367e6d590531df648646e991971cc232bc6f28d691b6a3a849508bd11d7a37c46cf9253157e43ac7608d8d1812302c6028cfb1b0e35c462092771e2a2d541f18d2917ee33645db8de5172a06ac7c891f9236a37746ed918f134a42c2694cf13138234a2634cefb1ad23a848cb8e6108b2305c7048bd11d7a37c48758dfb1b261bcc60f9135229a3a540d087832432374c6348de50ade34a66f7885523953c968298c5b17c63c92730ce6124ed307e8298e0924a61f4460f86f31b2648a46d790eb1b6a31348508d291e6232cc80a4d6d982e35b49274c45a0a6389a61cca3f18721af28eacc6d201237c2928ccd91c12438c5db904f19ce437c6258d991ea639541ab8d631d4a19849288abf16620f8c6528d0f086e3a0458387911ade34b46ce8c1723aa2e545c98c451d2a31dc89451d5a3aa2edc59883e3194a343c21b8e811cfd475680d8ba922c6409c6ab8c771e7d458e8298cd91c1200345b691632092325c80a8bd31aa247545d3501b99b238245db8661194a34b48bc8d3d1ac2406a622d2611cfe3cfa928cd991ea641d43c84d63a0a612bc6498d631fd9406e66c8bf71c1219848138f8f22c616345d35075984a308c8234ca5992232926b1c7dd10c24052673cce721c6413c6e987a906be358c83a8d232036495c9288a7b24cd339e829878f162a339c14e901499cf1e3c58a8ce6a39b21ec7b04d659b46)) (q (ReplayFast.packedGroup 6 0x43a25a8cdb7187a468c5d49256979f414c79f8f591d722fec69190151b3a2db46018c3d1ce22f3c5c592671c4e2d4478d905318063ae479f8bfb1a4640546db8c2119da1264889911b172638ea5a8cec31b32318c5a98e331cd63a825e7cf1b19b238245988d2b16122c1c6ab90271ed244648898bd7044a2f3c5a8901ea38333646ab8b932381318e78d905317f63ae414786631e7e348c80a8ced18c6444c88d8b931a2239648c490069a233c4c86f4e3b9e2638ea601ceb91e7e3d645fd8d23202a36745b68c3d10ee313c72f83a11806348c75c8f3f17f640547798d10980736ac6018eb917f6348c79f8db71752499492b4c03a06a300c92b8a7b24ce362c7168eb707a23ac49228f03193a41dc6e5874318723774817841920f23f2c0608709201940be8298f1b1df640bc7ac8d231e7e300c92b8a7b24ce38245988eb917f640546958e71093231146b88b931e263a9495090df086e462c7408edb223648b4189923b1ef148b6750922d1cd638cc73f8ecc9ae3336478d90531aae409c7b4911917ae2ecc8ea8e3b9d4a462c86f4c0386b23ae281acf591d722fec6918dab1cbe21dc6278fdd002a388c81a8bfb24ca3ae281ad2571c5a29ec9334e2d9b1638b25d4c9491d4238cc7354d9d9b3a3ae45fd88771a463cfc5d4903521be300c71d8fbb1b6e3ae46918bfb10ee367481a90df180638ec79f8d710fa23c6c5b88d1b20a62ea479f8eb91eb2348c5fd88771b3a40d486f8c031c762dbc6f2840b170a3f7c7388f151b66498c8509267002a27b47ab8ba31d06337c6ed8ea51bc2140c92f4f1596e2414c6018eb91e7e3d645fd8d231b3a2ea481a90df1fbe21dc6278e711e2a31c47348f6f241e47241e88c8b18d53dbe9338ba3161e3a94667835f1ede23748548b131916193a78acd9d206a437c75c8f5917f63cfc6918ba91fbe3c5493192669ae3495c71c90891c6639aa92fcccf06be3caa71dc36d1c753c5679f8e7121c22e8e78d8b6f043223bc5d14c039d723d645fd8d231b3a40d486f8ac50cc63024601926714f6495c53b8f149afb35f492f4f15a0a6313c60a92590f1200541008d171e2a35c464a8c491aee35fa7efd053189e20bc7ef8ac50cc6499c53d92571ff21e246d38f149fbf3c6c8298b71105e21dc6278e3b1f762dbc6db8de51fbe1e241008c9d1cfa193c2578f15191e3dac8818ddb1a8e499a7efcff91fbe495c1478a7b24cd38ee6278daf0532305464e87891c76391a81acba91d723d645fd88771e7e313c73890351e2640c45fd8c47158a37f2623cf1b16e22ea479f8b6f1bca3eec6db8e711d723d645fd8d23206a3c4c43b8c4720a6379475c8bfb10ee3cfc6278ccb1e362fec75c828f10ee3cfc7d9904d043a37a2665d1d517a200b482691bb0f220f4464e8ccb0c9d311e9338d471bb636ac62384af1bf940c68188ac51bf940c614c8c9d0f1236ac7154c47989e193c64e87890496311c7ee51d5a0a6475281acf1b20a640d45628dfca06b40d45b7821911de475281accd910ee34ac5838c4f1c120a645988c15193a1e2481a8db71b563f728ead1d5209d2e8e5b88d470a222e8c8184ba999b2367475c8f5917f621dc6918d2b160e3cfc6278e711cbe0e845d48d231e7e3bcc6884ba99c120a645988c15193a1e246d58fdd1c5649646db90df206a3c4a688cf1b1e7e2e148898db71a46397c5fd8eb91c6639ac7508d1124ae49963e890a11ad2499400a4bad99b22dc45d68ba924e936766918bfb1e7e3ae46ce8b85202a3bcc8f44d9d9a462fec79f8eb91b3a35346a5925724c6499a6ceceb91e7e3d646918bfb1b3a21dc627924d24ce2e2c8f48e331cd63a8460f822524ae397c85083a11e6540566a68d4b24ae498c93351e99e3647a260fcf1b1a22493453d92669e7f414c5b88eb9189e3d645fd8d231e7e21dc60f90151826498407192671b563f747d882011cbe384453d8d4724ae364c9148e4f17c60d248715015a02a3cfa852c7d12149405675c8f5917f6348c80a8eb9182a2fec43b8c4f1b960db43a180e31f1200347988dab1fb93e2677d8f591a463ae45fd926124ce038c43b8c4f1ce229ec6d592571fba3adc6c98ef7245249a457b8015040237546598de51a2e42e47308f89232a10dc7e08dd300d63b6c7ce893f1cb940568298c1510ee313c93080e324ce3f8457b82011e62384453d925724d2470c80a4c1f9d723d645fd8d2324c2499c60f8a7b24ad307e60f8e331cd53ae675c92331a46351478d90d119b232bc7ac92331d2a36347048b911aae2cac6918bfb1a562c1c9288e711ade312c90786630f2230846ce8f0f182e478c86890531eb22fec928920f1a4648cc74a8b2b195e36345c88e091842312c3318f0f1caa0d5c6a78fb524763dfc91e81ab027637bc86f8f13086e413c8268d07043a43927dacf1b19b246f48298d4f1a7234ec7ac8bfb24a2483c7628d2b1a4648cc74a8b2b195e36345c88e090f223ed46e98d9d1ade312c60b86631e1e365c6ab8b071b6a39c488b918d02d23adc7198e6b1d422c6c8b190d1237a3bec2eb8a3b1efe3fdc5b38f9ea2c7409c5b691632092437c7fb8c97209e2f646fa51e3a22648ec81a8f7f247a175c86f90271e262db48f14d459a26499a75cceb91e7d3ed65fd9251241e3b1446e89b71b2e48cc74a8b91195e308478d8d2317f6) (ReplayFast.packedGroup 6 0x2b3c8ea92a116923c44755517b9bde44f46288abf06b6227c6d78c931e22324431e8cd71db236ac8bd8e1f24ce3a4c78e8c83208241b41ab8dcca2f718f476c8c931b5e417c1ab8e5522f6499c7498f1d1906410481a5191957e463c6f78b2b20d646442798f111d55464655f8b2b1bde41ac8c7913d1e223aaa638cd3724ee2c6c8da504197c6065c05391651a1d4a061f19178a0872cac8358daf208636446c9919b06b63aea821cea11dc239bc756919b1b2e344c7494eab957e227c31e8ed91d56410c78e92571b2e0d6c9334eab8c7a3b6473790ed20022afc44f8ea123363ab47358e331e3a316c755928116e23a4a821ce6f21da36bc6c88d9319ee41448758d131d252dc65b89276a50326dc9408e1f858a2c2a755cc5b0f223b140068f7d032e029c951506b90aa41aa87fd18f1a9e48dc8cd517b8cc6312c8bd90ff241e350492b8f110c7a3c7476c92371cde466a5fccda517f135665858ff50bde46da8a8c21911de475267eccfd1a1e4a847048b89175e454467e8baf157e35645e88d611cc240dc58e918f13ca198c6259057192236642f78dd51d8a1e3c7558ec50f1e1e4470f9043208231c43318c4b0bde36645888b151f52032c87b91909d573ea46f78da5114638da8a8cdf523aa325c2188f831bb625cc8c78eef1b461e4476291510f1e30d47554b1d975e38245c48d2b236a25cc58e8f830686409a73fcd5d12e61d5c5994eb99cfe3ae27d0d02b1f412fde5fb91f8967f414c59f4efb9df6472a5afcefb16bd49e678d927899ff3c6c67f4f7b9e363dea868d0d1247933666e88cd8a4ff2fdc93f4b6f9e362dba802ce5d200934de8298d36a0d341a466c4fb39e363eca5e1cf1b1785476677d91d8a10b3c6c84252139df6484a5b8cb711e7539de73b8cd89a0f414c68351eda3da3362640d1bd190145e68bc8cd8a5174a2c66c51b1a36233628dad1b519b1491e5fb9246961f2dc458750f59e3643d28d6d05323593f8e78d8fe297c7414c5f14d4796e2351a92ad05324a945ae78d916aa46f3c6c91b5231a1a248c28c5d053231537266e48cd89da72fdc7694ec9a0a63b2267cd05319f13b568298ed49da33b4466c50cf9e36433a835d0d120d5384e7098cd8964f414c59351d79df6475a6fad0531be945268a48cd8a36746cc66c51afa35e3362754cea9200938f678d8e3c9ed33c6c7b45017a0a6405a83dd05320f54a8e82992a2a04b409466c4edb9db64012648ce7f1d7131b68298c6ca33332448cc502da05a336281bd03719b1409e8138cd899c73c6c6714f3d97ee3cf27abcb711ead3c068de8f0096472dc45914e2f9e3638ba88dcf1b2235446678d9118a22f3c6c88b4b3396663f2288acf1b2229444e78d91129e6f2ccc79b4fad96663eb2773d1bd1dcd3e8e77d8fa29f3f3bec7cf4f9d9df63e727cdcefb1f353e668de8f989f232fdc7c84f8f97ee3e3a7c3cefb1f0d3e1677d8f849c8b2fdc7224f8397ee3e0a731cbf71cc53dfe8688f7e966b2c5c93b4b118bde2c4482b50c59e36367487a4b4d978e2d32585cb0b24ed2fe64f28eef1b321ea45fc4faf91ba1e3c7d78d8523712c9659290c51b852c965928aa7166934ee2889276a033414c1739018a4870a3c9214e0390ee380a58bccd9175e38245c48d2b0a222c6c8a48b171a7634f45d64dbf9e3a499a7b2d0d11ec940168028eb89b3b414c8c588651d4940d662d8c931ed641b41ab4eb99d72305481a8f1b20a636746df8eb91e7e2fec69190151b6e444c88d8b93171612649338c451c7540d681a8f1b20a63ae460a8d9d1b7e3cfc5fd8d23202a389c6de8dab1e363ae47ac8c151c1236746df8f3f17f6348c80a88771b82313c7ee8789040241cc73e8cbb16a642247198e6a997744145e98cbb19862ea492b91a31dee499c75a884f0c8e2e2c7f9911523d2437c8ea82191e25389e889911b17262e2c9338ec31b32389c7528c6318da333c03c8ffc9eb33ae479f8bfb1a463d649338d111e36348c7ac92671b3a36fc75c8f3f17f640545c291131b6e362c6098ec29a23397c60a8d109eb33c6c6ce8dbf1d723cfc7ac8bfb1a4640545c291131b6e30f478d8b711d723cfc5fd8d23202a36746df8b85222a379443b8d471bb636ac6f48f1b16e23d646918a7b24ae36ac6a38ddb1ce23cfc5d18dbd1b3a36fc75c8bfb202a2e148898db723d2445443b8c4f1d4a3c4c86f8c1520a637947ee8789002a41cc7418f4f201232fc016925e9e9f414c6e09105167e0d7c7a74c3d9cbe499453d92569b3b3c6c5b88cd920a63ae479f8f5917f6348c80a88771a56355c6278e711b3a30f461f8b6d18062f3c5c2916b1f762dbc3a88db71bca34449338d47174629ec6d58b171bb6495c7ee9027002a08045eb8e831cfa3fb47528f131bea402486f8b3f1b360d7c6b24bcf99b2300c75c8f3f1eb22fec69190151b3a2db461e88771a56355c6278e0916622f3c5a89267171633848138bb91476175c53d92571cd233b48298db7189e21dc3e88fdd040239f400a8d170f123d3c2ab8dd31afa3f3c6eb90e91b4e3c8c63e8caca1d33bec87485e90e7a47547ce90de99db33b477b884f21d139a666c8eb91e7e3d645fd8d23202a36745e78d2b1c122cc45a8926716da355c5c58ce123823c4c7348c7121c134467dd8db72346495c71c90891c6639aa874cb8b23d2)))) (q (q (q (ReplayFast.packedGroup 6 0x490c6828fee9c07397c71c8e031e223c72701cc911d0210dc70190eb24a6397c67b8a7b157d380e933927719223a0421b91971a1e423492990eb1bf637647bf8e95051e3abc6278877254230547018f13175e3b4c7b880150402388c85c8ea3237632147c68ca919f93b4e5c48dcb0e863b4c66b91d50f5a3cf272fd19719223a0421b92a11a1e494c55f8e5f1e2231b46f7927723661f441ac8d631cc63a0421b928b209a32dc5db86610a22409a65bccb71e25398e7318f1d1b2e499a6b1d1b306b2494c3e88e5f157e3244740843724ee0f8c6368def1662465c9508d0f160e365c6b1928b2036413465b8f129ac746cc60a835924a61f446488e81086e49dc6368def1e22397c8cb8d0f24ce3f7478e8af7231640dc8e18b3a9b2f365c929501b8a222e3c80d51b399223a0421b9277232e4a846fe8c6d1bde3c449298abf1cbe43ac6fd8bf51d2a3dfc75091b3198e3c749338d631bb62794940904c9ac7483c72a83571d8a312c74084371ac6483c1e89073193a312c473885516a62afc1f191b5172a41347b292311b5a335c06585a91622472461c871f2209358e7898c931ac63be4744904c9fbb21dc6278fdc98db397c8cb8c911d0210dc9509253157e31b45978d9b209a4a0493b4b2f98da32447408437232e343c9508e5f21d637ec5978e951f5e494c55f8dfd24ee0f8c8bc91b11aba358471b904d167646e464b90aa98db397c6488e81086e43ac6fd8b2f1d2a465c9508c6d1e26376c6878faf1ad229dc6288c17109e496c73e913898db376c6488e81086e465c9508d3b181641346fe8d9b06be324474084371aca43ac6fd8b2f1d2a397c0d58b95232e343c9508faf1e2218f476c925318da49ec93391511e3931b674084371766494c55f8b31232e343c6368d2b1f223ba42188df1068647ba774cd9b1b6a3a0421b91971dd22f448f68e611c6e17bc6b58e090b9e36943d48eff0b6e42dc7039045133a3efc1218fea9dd3465c9508b3b1dd23b727d7cde51d922c9c8268f1318162fda597ce5f232e3244740843725422cbc78992770932494c3e88abf232e4a84687908d07c646d48268d9b06be3b247d78f3106da494c6278ff8965f494c72f919719223a0421b92a11a1e2afc62e8b27105e2cbc1008e7d226a42347398feea26b32447409277086d39ce1f18ddb091245e46ae904c9fdf12bc7f74e5f9c123244740843721d637ec9298e5f1896198c9318e951e1e3dfa72fcc911e2238248cb8e81086e4a848758dfb24a635a460b8ea11cbe213c53b8e73229a44d468b8af721423a545c3904d06be34f47f84e5f99223c4470491971d0210dc9508d0f21d637ec9298abf1bde3dfc7318e951e3a1f4443b8c4f06b2499477b92671cbe375422c8a2f1a8e2cec71b8b1b163234ec7808f1312a632dc8264b87970e400c800919719223a0421b92a121d637ec5b88dbf24ce49e478e5037976e358437a9036981344cc05291d513be3bea79acf7f1d294a066ae9280a03340647f651b390aa2e448d98f6523aa2d941d591169b2f31541478c171b2e35a479a83591812301c8bf4e39a1d633dc6108e391e0d3e2e8758cf7129242227b4ce4919e549e627192791ed200b48ea4cb7962a341c65b4f8d9f1a32847c54dbf9aa6353c6df52199ad2305c006878315de470c8a68d171676375442792191bde374c1ff8b5e984b30946118f469bcf379c8b88b231d7545962b7846322c946e66d287a92371409e5c48ed31f1e34361ff91d4a2ab1afc329916499733c4431e52379a2629ec8288f1121da18f476c8e6ea23b22d464988d3162a44747958cd10b6e137490f4b1589122c2a6b2cec50f1e39546b2525586be483c3c88ec51caa49543c78d659aca405c58a8b0a9a7b2afc6ca8d991b3634f444f835b246d34f67708d3d21d6227c67b52379a8248dc6c78cb922aa3eec6864cb98c8a32e27bfcabf18e23dfc69b8e43204e3ea46ca8ee106b6227c8aa4fa99efe34dc6498c5118e22c2c2578489196a3fb47bf8d3718e22c2c2448abf1c86409c6498fa91b4646dc784835b24ce37e478e4fa9930a3a0c3058f7f1a6e31c4585848924ee3ea42f78eeb19a132d63ee8861236d34f61ad8e929c87314470f8d991c863b1472a83571ac62c2a813cdef157e0d6c8138ed91e2218f2813ce931cc541ae5a4906a9cc7465c750906b9a1e462c84250438912324c7b58fed0c8e2a1490f92a29eff2afc6f78ddf1efe36748218749165641ac7508e6b1c663c4478e50439bde2afc5c38749165634ac8218ddb24ee2ebc7318343204e2c6c69e9148a08737bc7bf83ff0b1a47549508abf0e92227c6ef8d9d208631c465a8da3161645945628d510bde075400690b1173e324265acc4d1bde3dfc1ff858d23aa4a8455f8749113e377c6ce90431bca31c465a8dd323ae36dc6668aef1d063ea48d38c4d1bde1d2465a8dd323ae36dc6668ee3192e11648a051a7a2ca17bc5854b9f81962e7a65acc4d1f4e32d42db81df20f6325c8d38c3324393dfe93b8abf165637bc3a4906b170e31c45d78f8f1a76227c6ed8f910b163dfc6d58db70ac632e47508e6b1c662cf47498ed91e2218f265ac6bf1969469e32991a71b6146be37a91ae967b312c59e83d11d8a003478c8f111e393c6678c8db120f531c655f918f18e2463c6f791911b9629648bd84f313be) (ReplayFast.packedGroup 6 0x42168c78d0f1aae353c59f908522d6338c8048ead2536356c87d8e851a56407c8b08b19205949967378ed91e2218f25c2d2531c6618f478e8d4f227a2e1484290f522d64464756919b1c922e046db92651d2932ce6598e6f1db23c4431e4cb39d5e32cc6dd8d0f1a0e463c7108def22662cec95091d5164e41046f28f1117e3494c8c79133201238cc31e8f1d1db2353c89e8dbf223613ec5f88f8514fa2e945c04dbf86360a4c9398b809967397c9298c511a1e341c8c78e211bde44cc59d8cb3208237947198f110c7a3c746df8ed9227a433c737831b031e3ab48cd8b811d2a21dc77b4f31a1da40046a98b8324ee4a2c1a48abf168e2c8c7984b27992e341c8c78e211bde41046f28dcb0bda2c9c6f785ed20be463c1ab8e5120fa39bc76c8f110c7941f664890ed200241f472a8def13aa372c7b88d091bde2afc6408e371842494c72f8e331ada36dc7d2920f1e2218f478e8dbf219d417e66b8c90964f2c9c82f92531cbe38cc6ed8e1f1e2218f478e8dbf1db2433c749859717163cdc5f591e8964f335c6484d099a1230927b8cc511c1a305405c8dab1ee138867108b271a1d47365d98b9302523e3a594d0ed16512d1e5a3929a9b1f2e246a78129222a06cc7c14dc78e96371c6c787391aea473278fcc15051e3c7a71ec8ef1c79406610c8bb11f05487e62887911caa388c90f8357203137ee3d48d649e6334247fd51319d8a36ac8984fcb827a3f2a821cb151f4e1e3c2db8e5120862c2a678c9df23a9494e7358e5f9cbe31346d5925319e23cc48758dfb17ea397c75c8d931d2a3a84663921719e638446b48cdb1eea465c74e8da11d82374c6d98aa5182e3cc48758dfb19e23a549298ea110aa37647bf814d086e401474084d91d0e409431e88751c91305e70489d5182e1abc18984d9200a4a846348d3723aa15e48998e8f1db6488c9494c179cbe3ae479890eb1bf633c474a8c171ad23a8442a8db51f463e7c6f28dd52421384672f8eb91b26494c55f8f31182e35a466d8f75232e06841cb8e111efa48bc8d691c31fa245347308dd5086e3aa46938d5f12a62c6c7734cf199e2494c8508eb899e33ae472f8c5919b61e2457b82011c2233c49178d6918264534659907a9e63397c75c8f75232e3cc421b8d0f1bde34dc76a8c5b20da0d5c7918e5f232e343c75c8cdb1eea34dc6c98f251cc13cc67408c909d7343ac67b8f751cbe37ec8cb8ea11d72494c55f90eb113e33da75cce9501c6304c75c8f31214a437c7ba8e5f1e262f8c82750dfa54210dc7408e870c7a437c9298abf1a4229ec6d590eb1bf63a5472f8fa10b5a30ac7d88f68a1bf3a9486f50a5a14a1c346098e5f01c631649298bff15ee08047088e7d220e428c42f8e3f254542967ba8f1321493ae68758dfb1d2a304c72f80e318b23a847ba9253232e382475c8437254234dc820870d17fe08046bd8e111bde469408e8d951812463a75cce8119213a965588ed51d493cc66098e5f01c63dd48d68f311cbe36548c784371d023ae2798d1a5001a3cc47ee50a5a32e4a8421b8e811d713f769298dab1fb93dd67ba84371d0232426bdc2011c222bdc60a884f229a35ec8d2856f08c64a8a7bace5f21d63dd467b8cdb214a397c6268e5f21d63dd467b8d9324a637ec74a8ea119b6465c9348e5f24a643ac7ba8cf7157e36ac66d8b1b232e4a846878ed51eda2bbc68b8da106be3fbc82652699bde3dfc3a48c69243249a27bad19725423dd472f90eb1bf6494c55f8dab1636227c74a8c151fde41346ca80e3234a00347988fdc9eeb494c55f91972542343c72f8cf9209a2c6c7f750a5982a494c43b8e5f232e1f448528fdd0af22bdc8e18e609fdf46d493b4e5fa1d637ec9298abf232e324474084372542397c67b8fef113e3a5460a8f751e26499c71c8db71d86366482691b524ed38e68cb8c911d0210dc9508f751e2638e493392531cbe2afc8758cf71fde32447408437232e4a847ba8f131bf6227c74a8c1518f23b0c6cc9137209938e66f78d0d21d637ec72f8cf724a62afc7f7889f1d2a38e47048c911d0210dc933919725423dd47898c15226e41346cc8f8b248e32447408437232e2f4c7308e5f24a62afc71c8e0921d633dc93392a11eea3c4c6fd889f1d2a313c60a8dab1b3246ec6d18ec30f22491424c8e071b961d0c323845f1bde335c7db8f63109614b47d18c2f1c6e374c7df5247a1d637ec72f8cf724a62afc7f7889f1d2a38e47048c911d0210dc43b9267232e4a847ba8f13189e30546d59277236a41346cc91bb1d86388c24c80151bde3dc4923874300de335a7c5cec323aa12646f7903724ed34362c68d0ca4cf465c6488e81086e4a847ba8f1324a62afc71c90eb1cbe33dc53d8f1124ce3e2c31e8f1d1db235345c982191d2633fc8444f8b9e3a47547c58b9311de2f0a7bace3921d637ec72f8cf724a62afc704889f1d2a36ac8cb8c911d0210dc950870d10ee38ac1008e7d24ee2c2c7398f749fdf494c58d8abe9c73324474084371616494c55f919719223a0421b92a11cbe38e47888f1d1fde499c6f68c551b56490c8268e031bde27944738e4d1c4600548e24fefa1d6397c67b925314f62afa921d19719223a0421b92a11cbe38e47888f1d1c0637bc8758cf71a1e494c55f8b1b113e29ec6f68c7924ce315493b8b0b236a3c4c593882f058a)) (q (ReplayFast.packedGroup 6 0x494c6f78c531c663c745c28d0f0c7a30b47048ed91cde41ac7bf8ead21ea498c74a4b85a4a62e148c7863d1db239bc6298e331e3a30b47048def169a3cd49318e43218a46825c2d2530c7a3b647378def185a38246298e331e3a13cc5c24c2da4a637bc6298e33185a376c70f8d75239930b69298def18a638cc7888f1d185a325c2b192531e2218f476c8e6f18a638cc78e8c911bde312c58f8e5506ae372c762878f16e6325c5c8913d21a2445c88c918f16ca35046a68f2b2336374c0b492871f0d30b658f8e5506ae2dcc6258def1b3a13cc8c58c93185a463c323921e992f325c929863d1db239bc6298e331e3a37bc6258b1f1caa0d5c6e58eaf16e636ec6d78e8b1b7e34dc6ce9277172646bc5ce8bc3175647548cc92a0992f18f476c8e6f18a637bc6258b1f1caa0d5c6e587911d5e2dcc6dd8e95178e49dc68792a1206e37d48ea8459192e48745f84b1f989636ac72689d7161546668cc8b3122e1473669b8f11231e19848e68f1c9b972dcc6e58661163e34da79acb4d178e3cd28d7cd61235d314e6298d751b2235bc77791550f223b140068fbd22124a8a777ceef161535d64f28b0a98a73644629918f24ee35d46508bd119a234dc6058baf17ee2afc9408e0924fe37c475e913117322e6c8c79155001a2f246668def18e236dc4ab8f9b014a461a5fbccd117ee34da668d2771616387c6684bf7a31e49dc8da8baf18162c2c4eb8d75192e2f446ae8c5322aa370465c8c911e2218f476c8e6f21da2d3480092a123aa49fc3368e0917ee46c45758c251c6e39143598da917ce45047d68e551dc63cb431e8d411a92355467b925721d63c748568e6a9aeb35d48db8b0b1b22314c8aa8c5f1ade275c886857903aa00343c190a9183a303c89890469aeb494c93b91b71616463c6ae8d9118a645546dd8d751b0a275c886857903aa37fc57783c71bb6387c6438f4d1a6e3c347b08c911e222ebc740863d1db239246a48b3322aa3ca2599cdef12ae3eb45998809014a3a3c44a8cd70dae39147c787ad172a382481e8e129e572c2c7958fa70bde368c8db4cd1996a37fc6c88cd121363d4a76acb831aa6071471050f5a0d6462c87a919a9de338dc59d91ed843247b2709ce1316752dce93b8e5f22aa32d469b8b731bde3bc45858f9d13ca36647a987911daa494c65a8d371bca2ecc3308f911f1e2e4c7ce8e3320d2343c67c8f111e393b5655f90749de33d0465a8d371bca3e445ce4b739f3a0a7419291b6a2ab3e7467c91551a1d3e469298cb51a6e3e747198bab1f222dcc5c98ef10ca63c4478e4f91a4a63e747198f911daa494c7c88cb517563e747198b311de2194c7888f1c9dab3b546878cf91e223c727c8cde5196a34dc3308bb31f2240dc6968d571cee2fbc598906923824a848ea84311786457c8494bef9bca32d469b866117663e4476a92a123aa2fbc717929b1cde3b64788863c9dab45c47378ed91e2218f265cccb916132d1476c8e6e968b2d14584929aa2672d1c788863c968f2c1c76c8e6e960f2c1c5a3506996623e7465a8d3707c646647788661053a37ba7cecc91231e3e748348f9d2542343c65a8d37231e44cc76a8def17122ebc93b5133a4a6463c7ce8d0f196a34dc6058e33167e3c4478e50699e22494c6f28cb51a6e302c9508e091ef6343c719906924a6397c31e8ed91cde43b48008cb51a6e302c6f28e0917ee4a847198b9d226619845c98b8f1676475472291371cce3c74749806f17ce2fb442c92132276275c66b8f371ec636dc8b680a51652305479750699e3a3b546f74f7b97662e4c7bd91cd1f0608345f7906923a93cbe05c8f2e971332d469b8b89181637947c7927f24ee1d248ea90691da2228c06c8dc91cfd2cfe59f8d8f176240227cecf9d1bde463c69a8f1124a6397c65a8d37171245948c78de51c6618f478e8ed91a9e2dbc88c8e6f1c9236dc8b88b4d178e3cc47498fe3035a3c7c74a889f21fe312c7874f1f86da3c7a798cf31166934d665a8d3722ca2d2469a8b93241934d665a8d37181637947048bb31f1e2bac8da92769f3b2e645cd8cb51a6e463c6058de51f3a463c69a8dd91db23c4431e4dd99cbe37645e58b4b196a34dc8c78c0b1bca39bc8b88b4d178e34ac7bf8e951d26315493b8d5d1666374c0528ec723413e767048bf70cc22e747ce8b8f014a40f476c8f110c792e765d986611f1d3b1e1ac8ec69a6b3a0469a87531d1e49dc6a48d551a9e379465a8d3718162e745a191b5175e2c2c7658b89164a3722765cb9b1c12484c9408db722e23b2c8788e6f0e96014423a8f5d1dc134d66aa8d4f1a6a379465a8d3718162e745cc8b4916862e6c8ec8f9b0cc21d247eb815921b249dc8da8b1d1b8540f672f8b491cde3a4c5a6903d23412c963a48f8e9b932ebc8da8d3517123e3c7c1866106862c745928dc8973b2e645ce8d5f12a63e6469c8b32996b32d4683918e9c430d247ab4d079a0e3b64788863c9a0f341c5a48b431c4237bc8208e6f22e22d347448e5f1a0e39bc5e38b4d22e22f2c5a58e211bde37947bf8e951a563a4c6d58d071c3e2d3443b8ea31c4600547154e899c123a24939928b24ed49ce939920c9a5734ac6a992771aba2c6c1a48b0f16663eb48a4875316322de488f902d178217aa683d2531c4237bc8208de51c66343c6838cb31c1249948428f111e39) (ReplayFast.packedGroup 5 0x343c5e38b4d157e3a5479a8b2b1c12275458d8ca5176e49da6a5cb4d1bde377c69b8b15196a352c6f78b4920d63a349508e0917a6475481b92769a97352c8678db70ac6063c75692272039433e72f8c53219e3c4431e4d4b9cbe314c6a58e931db23c4431e4b4d9bde2d3468792a1231637047048b811d1a2f4c8ea903724ed2f4e7048d0f2316377c69b8cb517a613ec77d8e612236374c6d18c511a82410a6e0d06b1701377e72f8ddf18a634ec7498ed91e2218f26efce5f18a6377c6e08e931db23c4431e4dc19cbe38246e08c531e82352c7ab8b351c7a0aec6f39019184d377e72f8dc118a63d046ef8b731bb644cc65c8f110c7a3b647378e9321da2dac6a58b23200236ac7fd8b3114f64704757915301e62ecc6ce91511bde4a848d08d9b06be480a5b9cb731e2218f25b9ce5f1d5e2dcc6e08c531e82377c5a38b091db239bc74990ed16d634ec6a590011b562c8c7fd8a7b166247048a980f3176636748a88def25422d345e391a11a26366c1af8c4f24b23cac741801497672ecc7c18f8f225a4452629d2531c66314c6168c911e2218f478e8ed91cde315c69b8b931c122dcc8da8c4b169a343c846925318ae34dc6298e331e223c7431e8ed91cde2e4c70491b5169a4a848a88ddb1aea3dec8c7508da4ee42344eb905724a6315c69b8c531c663c4478e863d1db239bc5c98e09236a2d34950915118163dea82bd18f20ae2fe47628ef09727494c6298e331e223c7462b8d37172618f476c8e6f185a362c55f8c4b0cc6355c6ba918f167e353c0948d0f22322f1c7f18db71e3e3a5444f8f0f21fd355e9298d8b236a2afc6298e331e223c7462b8d371aae2c749298d8b0cc62afc62b8d371e2218f476c8e6f18a638cc78e8c2d1b3246fc92a83d11d8a39546b28f030f1e27d47fa90171b8e39245b78fbb22a236dc9508f1f178e2e1258ed18f02522c7493b4dc79b8e2c2a8dad253157e315c69b8c531c663c4478e8c91185a2dcc93b83e3161646d46d588e7231e36646ba90fd1d8a37ec7fa8ce71c6e47b46fa4d8ba4a6315c69b8f110c7a3b647378c531c663c745a68d0f1b1635d459f4d8ba4a63c4431e8c531c663c7462b8d371db239bc5a692a122a22dbc7248d8b1a1e30b470f879107a23b1472a90ef1e0641c459f82b51d9235947fa835f11aa405c60d87391f953bc67fa8ef09c3f494c788863d18a638cc78e8c571a6e3b647378b4d254245445b78e491b16343c93b908d0b0636ac87e4c5798ae387c65a8c2d24b60d5c72a8b0b13ae36ac7264b3fa31e302c59f4b859d2a227c8d04c2d9e22494c6168e091bde314c719863d1e3a3b648358e6f1702))) (q (q (ReplayFast.packedGroup 4 0x463c6298f110c7a3b647498e09197239bc8769001226649dc76a8ffb1632354c5b58d5d06922c6c8a48b79205a34bc5858b351a6e12bc6288c93170638846dc8b0f1c923e74725928d1b1200345778e511e9a443c7f64fb39e3a3ecc8f4911320662d0c5a48ce49dc70d5c7718e0d0c16317c94481cb1af23f8494891069b5336a4359913e99e32d348c78acf19e12d369298b4d246e38cc7888f1ca46f48dc69b8c9322aa365458a8f09189a2c2c8db84af1b463fb4775860aa46f397c6298f110c7a3b647499155246e37bc69d8b9d1c124574946878324ee2c5c55f9074973b397c6298e93171e34ec7378661173a343495091711636466291bd2531e222d347198f1d1b2a455491b8dab2406316291bd253169a38cc4fa835f1e223c746ca8c599cbe3c4431e8ed91cde43b48008c531d2636ac4078c59246e45bc409916c98b3305462c836d1c0234025a6cb4d1bd20d7c88e4de99bd236ac8c58ddf1a6e2d3445a8b15192632d45a28f271a26317424c907ea23b2d346ef8d37162a324c65a8b0b24ee44746ac8c891ca22dda6f4ce5f18a637a47494b45a1da40045a28b0720a229ec4c38ffaa31739bc6f4ced91e2218f25a6cb4d1cde3b64788863c9a97031c7044b4d9bbe34dc58a8cb5169a352c43b8dab1bd1352e6f78d4b2316) (ReplayFast.packedGroup 3 0x35746788def1dc63dac7f98c851bf9357672f92a1181634dc65c8f110c7a3b6473790ed2002314c7498b4d231e354c8998e091ff62c8c5c68c250e1a31446498b6b19223e7493b8dfd1aba46c48bc84af1c6e21647f98cd91ca236a459d4e0996d62d348c7928124ed2e3e5b58b4d231e2afc94092769817397c5b58f110c7a3b6473790ed20022d348c78c531d26354c65c913318162e3c5918ffb250249da5b5d2531cbe3c4431e8ed91cde43b48008b4d231e314c7498d5316d632e48998e331c122e0c93b8d5d1daa2c3c1a48e211ff6352c1ad8a7b16322c6c8a48b79176a40b48b091670a463ecc72f9253169a)) (q (ReplayFast.packedGroup 2 0x397c9508b6b1e2218f476c8e6f21da40045a6918f18a63a4c6a98cb9226638cc5c78f1d17162c8c7fd928124ed4a8672f8c531e2218f476c8e93169a463c1a49276971f2e3c72f8f110c7a3b646298e932542302c69b8c51192639bc8769001169a463c6a98cb922663e747048ffb16462e346128c150e1a) (ReplayFast.packedGroup 1 0x19223a0421b8b4d231e3c4431e8ed91cde2dac950925322e24a0493b5253a4a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002100040080042000000000000440000001040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002100040080042000000000000440000001040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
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
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,72,102,106,157,162,175,186,200,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b78,b81,b87,b93,b100,b102,b117]) rfl
