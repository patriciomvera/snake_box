import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4334095)) (leaf 56628003266567)) (.fork (.fork (leaf 4506083) (leaf 4424089)) (leaf 4456865))) (.fork (.fork (.fork (leaf 4407763) (leaf 931005867666333557035696324664)) (leaf 56171187)) (.fork (.fork (leaf 35737416622125) (leaf 1105924)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4538781)) (leaf 4407759)) (.fork (.fork (leaf 4210971) (leaf 106115557138605)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56154801)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4538777) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 139104933028021)) (leaf 54532587)) (.fork (.fork (leaf 107211712913411) (leaf 1109271653573455062323789299776)) (leaf 54680061))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 95110776053797)) (leaf 4260161)) (.fork (.fork (leaf 4342091) (leaf 95115071037483)) (leaf 48932092846103)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 56695539)) (leaf 47648522262)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 47380054034)) (leaf 172))) (.fork (.fork (.fork (leaf 4374809) (leaf 4211019)) (leaf 4456953)) (.fork (leaf 935920755438411884356153589818) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (missingC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 62127843418185)) (leaf 4342093)) (.fork (.fork (leaf 44964896879) (leaf 457335431929)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4489629) (leaf 1238016210762704572061983604852)) (leaf 35737953542169)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4587999)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4465183)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 647) (leaf 4456841)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 66528037642341)) (leaf 53942691)) (.fork (leaf 53959077) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 226)) (leaf 4571527)) (.fork (.fork (leaf 4276503) (leaf 117110136348821)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 40266702889)) (leaf 4210999)) (.fork (leaf 56630687948871) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 92919001391241)) (leaf 134702322458677)) (.fork (.fork (leaf 50601672770) (leaf 110512261243017)) (leaf 4227441))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4555237)) (leaf 123709890928845)) (.fork (leaf 138003407855771) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4456937)) (leaf 455456154355)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 53331750395921)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 55974555)) (leaf 4555181)) (.fork (.fork (leaf 443643552467) (leaf 53332287348761)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 62129722662957)) (leaf 4325759)) (.fork (.fork (leaf 44535388905489) (leaf 4211031)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 76424849481731)) (leaf 140204578889919)) (.fork (leaf 747768376060085868192602570766) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 387130991293)) (leaf 56631493189671)) (.fork (.fork (leaf 4489697) (leaf 1049843277800703140339202981928)) (leaf 4268551))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 119311441764563)) (leaf 1158785629363639204299945443412)) (.fork (leaf 123709085556881) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 95118829920301)) (leaf 4489643)) (.fork (.fork (leaf 4555179) (leaf 141304224768237)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 123709085556937)) (leaf 4325755)) (.fork (leaf 4243835) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC false 2 5 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 55810695)) (leaf 4391241)) (.fork (.fork (leaf 31339772813353) (leaf 577)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4227425) (leaf 4506059)) (leaf 4456961)) (.fork (.fork (leaf 439213826761) (leaf 112705378295877)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 42951385169)) (leaf 57645927)) (.fork (.fork (leaf 4473267) (leaf 99509896421429)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 54352341) (leaf 438945358537)) (leaf 56892171)) (.fork (leaf 4210975) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 116008879808643)) (leaf 68726792233005)) (.fork (.fork (leaf 92918464454791) (leaf 4260209)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4563499) (leaf 4440477)) (leaf 123709622509769)) (.fork (leaf 396393145045) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 49862577) (leaf 4374811)) (leaf 4522397)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 119311441666201)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4571561) (leaf 130306155323469)) (leaf 70926889394241)) (.fork (leaf 70926889525345) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC false 8 17 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 16 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 851768033450251791294456725528)) (leaf 4424149)) (.fork (.fork (leaf 138003407790235) (leaf 2163392811492445440261135065858036871672676356)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 50198970428) (leaf 140204578824415)) (leaf 443509318355)) (.fork (.fork (leaf 4325729) (leaf 123709085573321)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 26941189365801)) (leaf 58186665)) (.fork (.fork (leaf 461496689413) (leaf 443777786579)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4588005) (leaf 49125207)) (leaf 62128917192777)) (.fork (leaf 62127843385361) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 99513654517813)) (leaf 72019286728707)) (.fork (.fork (leaf 56548065) (leaf 4358443)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 455724622579) (leaf 26)) (leaf 114912724066449)) (.fork (.fork (leaf 4325697) (leaf 4555257)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 54712833)) (leaf 48934106603603)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 737863646672391243276268879882)) (leaf 4538835))) (.fork (.fork (.fork (leaf 43756789853) (leaf 46574649350)) (leaf 1054795642494563965795006758954)) (.fork (leaf 130) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC false 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 141304358985967)) (leaf 123709622493385)) (.fork (.fork (leaf 4440533) (leaf 30239724216359)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 762606125262424593148619816980)) (leaf 4342049)) (.fork (.fork (leaf 25840603750407) (leaf 585)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 48934106505287)) (leaf 4506061)) (.fork (.fork (leaf 4587981) (leaf 48748329)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4456857) (leaf 43431850270727)) (leaf 99513654485013)) (.fork (leaf 99517816021045) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4473299)) (leaf 4309361)) (.fork (.fork (leaf 453979579121) (leaf 121510330736797)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 35736342749209)) (leaf 67627683438675)) (.fork (leaf 437334549187) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53332555735117)) (leaf 52822711)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4292941)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4374827) (leaf 767577834835439091427274276902)) (leaf 112707257376845)) (.fork (leaf 121506572230797) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC false 10 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 787387293610801321311109300254)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70927023808609)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 95118293082253)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 58022805) (leaf 106115288703129)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1143923699357457876775989264462)) (leaf 54494462076)) (.fork (.fork (leaf 4276505) (leaf 43433863536647)) (leaf 55827081))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 61027123585067)) (leaf 101717107974313)) (.fork (leaf 16079734143533146123) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4243755)) (leaf 69825364418591)) (.fork (.fork (leaf 58384665) (leaf 68727732084829)) (leaf 4506085))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 50064736314)) (leaf 131407277777123)) (.fork (leaf 4588027) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56629748359175)) (leaf 124808194449539)) (.fork (.fork (leaf 70926889607261) (leaf 52480950366)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4358445)) (leaf 4571537)) (.fork (leaf 4506001) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 29140078338053)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 88521357598865) (leaf 70926084202601)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1109252612881106658073752371264)) (leaf 120407194820635)) (.fork (.fork (leaf 57613155) (leaf 49259331630)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 123708011454623)) (leaf 52229017165851)) (.fork (.fork (leaf 34636696870935) (leaf 47055545)) (leaf 55024167))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1267728283084220674327277469824)) (leaf 42336097181701)) (.fork (leaf 4424129) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 432904823479)) (leaf 139100905971885)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 86322064891931)) (leaf 4243739))) (.fork (.fork (.fork (leaf 58384681) (leaf 1163730740281207899548793618518)) (leaf 4473241)) (.fork (leaf 18143888236565) (leaf 405521064685)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 673482904471784551806394269704)) (leaf 4358447)) (.fork (.fork (leaf 57105189) (leaf 4309321)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571585) (leaf 51550335)) (leaf 136901614280857)) (.fork (leaf 101716973658265) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(incC false 1 3 1 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(incC false 14 29 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC false 25 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 57252663)) (leaf 473846227747)) (.fork (.fork (leaf 134702591025205) (leaf 673482905652448238364382052364)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 478275953455)) (leaf 69823350956063)) (.fork (.fork (leaf 68727060930605) (leaf 54499815)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4342021)) (leaf 53331750395977)) (.fork (.fork (leaf 4473321) (leaf 46173003905)) (leaf 54335955))) (.fork (.fork (.fork (leaf 51809779796) (leaf 443375084243)) (leaf 114912858317001)) (.fork (leaf 35738356228129) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 4440499)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 130307497500845) (leaf 990414902064898750246649167888)) (leaf 4301323))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1049828770395719859609753681960)) (leaf 448073278175)) (.fork (.fork (leaf 464449839883) (leaf 50042823)) (leaf 52346716252)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 46977351692)) (leaf 4210987)) (.fork (.fork (leaf 137997233119323) (leaf 125909316690019)) (leaf 4325717))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 14844950634499)) (leaf 58384743)) (.fork (leaf 4424105) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC false 17 7 (by decide))⟩,(carry (missingC h 45 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 476665144109)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 44535523156041) (leaf 4374841)) (leaf 48568083))) (.fork (.fork (.fork (leaf 4276485) (leaf 57809787)) (leaf 114912455172233)) (.fork (.fork (leaf 53823291506) (leaf 473711993635)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 693292364427837482149534138376)) (leaf 53778831)) (.fork (.fork (leaf 53795217) (leaf 4440525)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4325659) (leaf 118209782145159)) (leaf 400957104865)) (.fork (leaf 4211023) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 51730581) (leaf 4243797)) (leaf 35736342732817)) (.fork (.fork (leaf 47834058006599) (leaf 4440501)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 51910827) (leaf 109411541508227)) (leaf 436126442177)) (.fork (leaf 631) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 713101823203226734181090525200)) (leaf 139103322218701)) (.fork (.fork (leaf 99516339658901) (leaf 112713163448397)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 42334217674757)) (leaf 18144022437905)) (.fork (leaf 6425) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(monoC false 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 26 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 27 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(limitC h false),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 56335047)) (leaf 35737953558581)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 53332287348821)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 601) (leaf 70925010280481)) (leaf 4587989)) (.fork (.fork (leaf 44535523123217) (leaf 70926889590881)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4292961)) (leaf 4227353)) (.fork (.fork (leaf 141304358985951) (leaf 693292363247137775041065943048)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 435992208065) (leaf 846815668756377456688769843222)) (leaf 85214231765019)) (.fork (leaf 85214097530891) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 47782756376)) (leaf 55401045)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 72018481422339)) (leaf 51541311568))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 124807791796355)) (leaf 51944013910)) (.fork (leaf 58384693) (leaf 4276487)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 1158785629216065251710269030484)) (leaf 4440531)) (.fork (.fork (leaf 95115071037453) (leaf 1158785629363652716749034913876)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 72019286745091)) (leaf 61029942616163)) (.fork (leaf 55530505150469) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 53332555800609)) (leaf 56531679)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 52271319)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 54139323) (leaf 466060649233)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 69827109511271) (leaf 4489665)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53614971)) (leaf 68725718556749)) (.fork (.fork (leaf 99509896388629) (leaf 18144022454287)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 97318390276241)) (leaf 1109271653573455062324326301760)) (.fork (leaf 56908557) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 134702322327605)) (leaf 4424169)) (.fork (.fork (leaf 53330676293661) (leaf 53332287234073)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4260137) (leaf 4243717)) (leaf 66527500640329)) (.fork (leaf 123709622509721) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 138004750229731)) (leaf 4309253)) (.fork (.fork (leaf 112707257344069) (leaf 1129071441495734758279226654792)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 851768033450251791294591041560)) (leaf 119309428007063)) (.fork (leaf 48933703852101) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC false 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 120406925860891)) (leaf 66527500755017)) (.fork (.fork (leaf 112706183635021) (leaf 985462537371051437238592258062)) (leaf 4473301))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 417736368909)) (leaf 70926621139049)) (.fork (.fork (leaf 69823216672815) (leaf 4555255)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70926084087873)) (leaf 141304358985975)) (.fork (.fork (leaf 70927023349823) (leaf 58039191)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140204444672215)) (leaf 4399639)) (.fork (leaf 53332287348809) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 17044242358287)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4325715)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 841863304062557166928214507588)) (leaf 130304007577645)) (.fork (leaf 448207512287) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 137997233135739)) (leaf 58384717)) (.fork (.fork (leaf 58384725) (leaf 836910939368709853920291733522)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 53926305) (leaf 447939044063)) (leaf 139105067163771)) (.fork (leaf 140204713140347) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC false 22 45 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 66527500509225)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 139104664461493)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 52451565)) (leaf 106114751766673)) (.fork (.fork (leaf 31339638497305) (leaf 52631811)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 43433863553039)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 106113677861009) (leaf 57629541)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 140202833862863)) (leaf 52231030431771)) (.fork (leaf 101716972740661) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 65428391780451)) (leaf 141304358772929)) (.fork (.fork (leaf 4571573) (leaf 53025075)) (leaf 57269049))) (.fork (.fork (.fork (leaf 46708883464) (leaf 391829185223)) (leaf 39035280089091)) (.fork (leaf 121509793800269) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 648721082183211673325238550535)) (leaf 121509793849421)) (.fork (.fork (leaf 53008689) (leaf 4276569)) (leaf 51370089))) (.fork (.fork (.fork (leaf 58384741) (leaf 53221707)) (leaf 53332287332425)) (.fork (leaf 48934106505241) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC false 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC false 31 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 3 (by decide)) (by decide +kernel)),(incC false 5 10 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC false 24 11 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54319569)) (leaf 121509793341517)) (.fork (.fork (leaf 136901614280873) (leaf 15971647750865510403)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 30239321546759)) (leaf 43432789811215)) (.fork (.fork (leaf 4489725) (leaf 657)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4571565)) (leaf 4456887)) (.fork (.fork (leaf 457201197817) (leaf 66524279119897)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 57285435) (leaf 69827243663455)) (leaf 4456927)) (.fork (leaf 655) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 1247918824308831417896466317432)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4292909) (leaf 125908377215173)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 85222151577731)) (leaf 454248047345)) (.fork (leaf 413172409089) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4211039)) (leaf 98416693764227)) (.fork (.fork (leaf 117111747322053) (leaf 135802505322663)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 114912724066501)) (leaf 103915996749877)) (.fork (leaf 593) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 66528440148023)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 67626206978075) (leaf 112706183602251)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4506029) (leaf 990405230067978467210733617168)) (leaf 4407743)) (.fork (.fork (leaf 4432411) (leaf 4407779)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4407683)) (leaf 464718308107)) (.fork (.fork (leaf 99515801968661) (leaf 464584073995)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 107212249784323)) (leaf 55056939)) (.fork (leaf 46734143692805) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 911196409186092210184164016176)) (leaf 5014110)) (.fork (.fork (leaf 62125695672361) (leaf 1208304440598833875863278780520)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4489723) (leaf 419347178255)) (leaf 673482905652376172523805573128)) (.fork (leaf 4260169) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1188499817268455151218130681952)) (leaf 70926620958785)) (.fork (.fork (leaf 66526426865689) (leaf 56515293)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 49796268086) (leaf 16084304263614980227)) (leaf 671)) (.fork (leaf 665) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC false 23 46 11 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 48191205)) (leaf 141302345244833)) (.fork (.fork (leaf 4538769) (leaf 461630923525)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4391291) (leaf 127004935774343)) (leaf 45501833335)) (.fork (.fork (leaf 4407767) (leaf 1188490447982663666200514658400)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 467671458581)) (leaf 49305453)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4366867)) (leaf 4211007))) (.fork (.fork (.fork (leaf 4325757) (leaf 35738356146207)) (leaf 445254361817)) (.fork (leaf 53331750035473) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 123708011454621)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 46734412161093)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4473337)) (leaf 4588001)) (.fork (.fork (leaf 120406926319643) (leaf 140204577906811)) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4456895)) (leaf 54876693)) (.fork (.fork (leaf 4292907) (leaf 4374849)) (leaf 4571563))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 87421577420827)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4497955) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(monoC false 7 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 125906229502117)) (leaf 57449295)) (.fork (.fork (leaf 35738356211743) (leaf 649)) (leaf 4260129))) (.fork (.fork (.fork (leaf 467537224469) (leaf 1030033819615609698665949691936)) (leaf 140202833862815)) (.fork (.fork (leaf 127007083520135) (leaf 53975463)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 945862961526514563876414799934)) (leaf 4505993)) (.fork (.fork (leaf 4571529) (leaf 53762445)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53286355050)) (leaf 56628003282983)) (.fork (leaf 56628540153895) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4506027)) (leaf 434515632827)) (.fork (.fork (leaf 51407077454) (leaf 23641312026627)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 139103322218709)) (leaf 110512261111943)) (.fork (leaf 118208171548823) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53385567)) (leaf 53332690001951)) (.fork (.fork (leaf 51132995575877) (leaf 437468783299)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 454113813233)) (leaf 91819355463811)) (.fork (leaf 91818818592899) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1010224359954776731096469012504)) (leaf 635)) (.fork (.fork (leaf 57056031) (leaf 58219437)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 101717107974297)) (leaf 4440573)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 747768376060022817247728025614)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 460154348287)) (leaf 50796579)) (.fork (.fork (leaf 58203051) (leaf 4555261)) (leaf 4325657))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4489645)) (leaf 70927023743073)) (.fork (leaf 70927023611969) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 112705109844037)) (leaf 51138609226)) (.fork (.fork (leaf 54663675) (leaf 58384737)) (leaf 4325655))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 688339999733990172990103502854)) (leaf 4358525)) (.fork (leaf 137997098901619) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4555259)) (leaf 95111849811981)) (.fork (.fork (leaf 140204578660475) (leaf 34637770743847)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4325753)) (leaf 4596271)) (.fork (leaf 4555201) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4473271)) (leaf 86322065793051)) (.fork (.fork (leaf 140202833862871) (leaf 4563499)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 88521223397525)) (leaf 136904298930377)) (.fork (.fork (leaf 123709890896077) (leaf 56924943)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 66524816023605)) (leaf 4407731)) (.fork (.fork (leaf 575) (leaf 4465183)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 123705863954585)) (leaf 30238650343447)) (.fork (leaf 88521223397517) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 452637237995)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 53205321) (leaf 112707257475149)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 54696447) (leaf 57072417)) (leaf 4342043)) (.fork (leaf 4227417) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4227401)) (leaf 57088803)) (.fork (.fork (leaf 48010959) (leaf 51129505521691)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 67627817787491)) (leaf 85218258313243)) (.fork (leaf 85214231748619) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC false 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 26941055115281)) (leaf 69827243729007)) (.fork (.fork (leaf 109411004637315) (leaf 4260159)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 70927023743041)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 45636067449) (leaf 931005867666333557036501762104)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136905775325399)) (leaf 4301323)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 66528440164409)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 55450203) (leaf 62127843434573)) (leaf 58383297)) (.fork (leaf 58399683) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4505987)) (leaf 138004481663099)) (.fork (.fork (leaf 4374801) (leaf 137996964618331)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4407723)) (leaf 58384685)) (.fork (.fork (leaf 129207986053219) (leaf 4473257)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4309289)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 137997098901595)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4538849)) (leaf 841863303177095435342177665044)) (.fork (leaf 4555177) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4260121)) (leaf 80823433846787)) (.fork (.fork (leaf 66527500754985) (leaf 827006209981051255601953849414)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 78624276406403)) (leaf 4530727)) (.fork (.fork (leaf 641) (leaf 109410601984131)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 455858856691)) (leaf 66528440279095)) (.fork (.fork (leaf 136905641205941) (leaf 123705863938201)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 56367819) (leaf 66524279136309)) (leaf 4596271)) (.fork (leaf 583) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 124808731320451)) (leaf 66526426767385)) (.fork (.fork (leaf 42334217707533) (leaf 4505991)) (leaf 4391281))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 911196409186092210183895384112)) (leaf 822024830477183337389646970892)) (.fork (leaf 713101823203226734181224742928) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1025081454921766890906921844766)) (leaf 35736342749201)) (.fork (.fork (leaf 139103322218653) (leaf 57432909)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 92919001325703)) (leaf 4424093)) (.fork (leaf 37934560485379) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 113810124955783)) (leaf 437603017411)) (.fork (.fork (leaf 70926889525313) (leaf 4342041)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 52828443) (leaf 441898509007)) (leaf 62129454227497)) (.fork (.fork (leaf 4235779) (leaf 871577492225609516479219892256)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 475188568873)) (leaf 457066963705)) (.fork (.fork (leaf 4473239) (leaf 643)) (leaf 4555191))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4522453)) (leaf 653)) (.fork (leaf 136901614297269) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4211027)) (leaf 615)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 48934106112023)) (leaf 55433817))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4588003)) (leaf 87421443301511)) (.fork (leaf 70927023825015) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 135805324288227)) (leaf 57731273482279)) (.fork (.fork (leaf 411561599739) (leaf 118207768879239)) (leaf 5021748))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4342039)) (leaf 452368769771)) (.fork (leaf 101716973494325) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4538829)) (leaf 80814775779332)) (.fork (.fork (leaf 57465681) (leaf 47437449)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4522401) (leaf 881482221023039860632889884708)) (leaf 45631544647683)) (.fork (.fork (leaf 136904298930329) (leaf 55531042086981)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 123709622395033)) (leaf 4587977)) (.fork (.fork (leaf 464852542219) (leaf 120406926254107)) (leaf 4309291))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 119311307448473)) (leaf 990414901474535384244131266576)) (.fork (leaf 48856629288) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53328528793617)) (leaf 124801482793059)) (.fork (.fork (leaf 141304224751841) (leaf 812149115899509319876720754696)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 70926621089889)) (leaf 461765157637)) (.fork (leaf 69826572574823) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 140200686117023)) (leaf 123710025179351)) (.fork (.fork (leaf 4374789) (leaf 87421711769627)) (leaf 681))) (.fork (.fork (.fork (leaf 4391269) (leaf 4292891)) (leaf 871577492225609516479488393296)) (.fork (leaf 871577492225609516479488393248) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(monoC false 3 2 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 12645390409731)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 40132468775) (leaf 140200686117047)) (leaf 4440493))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 48934106603545)) (leaf 87420906365063)) (.fork (.fork (leaf 56187573) (leaf 732911281978543932467369508872)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 48933972287513)) (leaf 99517413531813)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 69823216607263)) (leaf 4506063))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 1143928535577249675704961974350)) (leaf 931005867666333555936184696888)) (.fork (leaf 1188499817268455153417153937504) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 38521659407)) (leaf 58384647)) (.fork (.fork (leaf 120407060602907) (leaf 55040553)) (leaf 49682331))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 58384753)) (leaf 4276521)) (.fork (.fork (leaf 29138736029701) (leaf 841863304062557166928214392852)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4292929)) (leaf 137997233119347)) (.fork (.fork (leaf 4243795) (leaf 54843921)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 127008827564131)) (leaf 250)) (.fork (leaf 58384761) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC false 15 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4325719)) (leaf 4243763)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 85221748859011)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 39058595863)) (leaf 439079592649)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 103916265447477)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 118210990497927)) (leaf 29140078370853)) (.fork (.fork (leaf 55528894341157) (leaf 69827109511223)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 55630449)) (leaf 134705544077493)) (.fork (leaf 473577759523) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 140204578791547)) (leaf 114912724033613)) (.fork (.fork (leaf 4473317) (leaf 5021876)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4243787) (leaf 52642485)) (leaf 53330676293649)) (.fork (leaf 110511187435657) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 47514288148) (leaf 67627683438643)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 14844279480323) (leaf 66528305913909)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 450892194535) (leaf 625)) (leaf 911196409186092209084383756336)) (.fork (leaf 70926084153425) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 5014111)) (leaf 123710025162959)) (.fork (.fork (leaf 66526426882073) (leaf 140204578889967)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 43891023967)) (leaf 69827243532351)) (.fork (.fork (leaf 136905775308983) (leaf 136904835899561)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 679)) (leaf 62129453998121)) (.fork (.fork (leaf 4391295) (leaf 66528037642313)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1257824460501553204927940493436)) (leaf 55958169)) (.fork (leaf 70926621089897) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54893079)) (leaf 24740152582149)) (.fork (.fork (leaf 4276601) (leaf 97318389293101)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 53598585) (leaf 65427989127267)) (leaf 47833655336967)) (.fork (leaf 130303739076653) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4391293)) (leaf 70926889607285)) (.fork (.fork (leaf 4522451) (leaf 62129454243913)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4571523) (leaf 4440571)) (leaf 4555235)) (.fork (leaf 4473315) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43354087511)) (leaf 4309265)) (.fork (.fork (leaf 53565813) (leaf 34636696870927)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 47830836387863)) (leaf 136904835801289)) (.fork (.fork (leaf 88521223381137) (leaf 4276581)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 1138976170883411369896697168012)) (leaf 99509627953173)) (.fork (.fork (leaf 4530727) (leaf 4506057)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 67626072694811)) (leaf 48588161060)) (.fork (leaf 30238247673863) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 123709890863261)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4358513) (leaf 62125695688749)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4358521) (leaf 66526963769429)) (leaf 138004616012003)) (.fork (leaf 76425118900227) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4522393)) (leaf 66526426865737)) (.fork (.fork (leaf 4571549) (leaf 62129856897071)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 62126769446957)) (leaf 56138415)) (.fork (leaf 101715094462601) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 812149115899473287231209766920)) (leaf 52883652708)) (.fork (.fork (leaf 4407791) (leaf 445120127705)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 452503003883) (leaf 16084238292916330507)) (leaf 58006419)) (.fork (.fork (leaf 113809185431687) (leaf 7129)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 85218258280459)) (leaf 61026049777679)) (.fork (.fork (leaf 444985893593) (leaf 4268551)) (leaf 61027123585039))) (.fork (.fork (.fork (leaf 42145980485) (leaf 57990033)) (leaf 66526426882133)) (.fork (leaf 140204578824383) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1134023806189564056888371396682)) (leaf 4210967)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1247920940039705221737177874552)) (leaf 4309293))) (.fork (.fork (.fork (leaf 42817151055) (leaf 139105067032699)) (leaf 4522491)) (.fork (leaf 4358441) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 72019286777859)) (leaf 98)) (.fork (.fork (leaf 44) (leaf 58384705)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4227369)) (leaf 95115071070253)) (.fork (leaf 95111849844781) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 54628696190)) (leaf 69826572574767)) (.fork (.fork (leaf 17043571204103) (leaf 123708011454617)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 460020114175) (leaf 708149458509379421723259224078)) (leaf 53332555767885)) (.fork (.fork (leaf 128106594902153) (leaf 390218375877)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1084492905179650891422031331382)) (leaf 123705863938193)) (.fork (.fork (leaf 57662313) (leaf 53332555702301)) (leaf 4538755))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 970595771292620742025836265480)) (leaf 62129856913457)) (.fork (leaf 83022322917507) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 50467438656)) (leaf 35737416605737)) (.fork (.fork (leaf 623) (leaf 35736342732825)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4227393) (leaf 112705378295821)) (leaf 141304224555201)) (.fork (leaf 68727597867061) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 136904298930391)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 53330676293663) (leaf 99517815234611)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 122) (leaf 53328528744465)) (leaf 4210991)) (.fork (leaf 4432411) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(incC false 4 9 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4456911)) (leaf 68727329169461)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 136904835915945)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 62129856716879)) (leaf 639)) (.fork (.fork (leaf 4211071) (leaf 33538661785629)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 846815668756404478836625522758)) (leaf 645)) (.fork (.fork (leaf 4522423) (leaf 140202699514015)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 50616333)) (leaf 111610833232003)) (.fork (leaf 112711552868493) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 58384719)) (leaf 139103053652125)) (.fork (.fork (leaf 4243837) (leaf 65427854876743)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 4424193) (leaf 134702859460661)) (leaf 629)) (.fork (leaf 52212482138) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 52091073) (leaf 42280214599)) (leaf 55253571)) (.fork (.fork (leaf 61029808365639) (leaf 633)) (leaf 53002939))) (.fork (.fork (.fork (leaf 48453926946) (leaf 43435608825863)) (leaf 599)) (.fork (leaf 4276533) (leaf 1104319288916514748262167855166))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 28 11 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 827006209981051255601953849358)) (leaf 4424161)) (.fork (.fork (leaf 123709622493337) (leaf 56875785)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4538837) (leaf 451026428647)) (leaf 46843117578)) (.fork (.fork (leaf 4456905) (leaf 4456849)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4309323)) (leaf 46732801122309)) (.fork (.fork (leaf 127008828317795) (leaf 29139004465157)) (leaf 58384727))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 61029808201775)) (leaf 95111044505643)) (.fork (leaf 55073325) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 112706183602245)) (leaf 54303183)) (.fork (.fork (leaf 123709622509781) (leaf 1010224360840251973481320742936)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4374829) (leaf 136904835670185)) (leaf 124802288115811)) (.fork (leaf 138004481728715) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 123709085573325)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 141304358969569) (leaf 4260113)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 53332287299657)) (leaf 53331750412365)) (.fork (leaf 35738356211759) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350654d871101e534fe38685970bee20541448981030a24444dd849b011534f645582e09a77113424c4d39802a34be1e185789a0b34146808b0f007e180c18c8325052606e43be8d0a9a2b22346898bdb17ae345269bccbd13461cac2d88d350c4e12c469b8d01161e341465c8293037234ac3be835f1a1612f419283b50c060abc0ad819d1a5d34de18c840517ce0c92697c6e51a5d34d665c866d1a6134ce1508837195632bc4bc4d31910634be5f2840e9a5734045878c19182a0a4c0dc877d1a1134b65c28d2d170631c463a8d2b0d6934b66398ac09a57349c3c98273154618845714d2994621aac1604d2794da349c5a68b4f139214fc04b84e89a4f33f44b3811b10f2025c4e48b530a7d349668e8d250b422a8c310891b1a1e2b8c139809718ea14fa692cd1d12362e04691cc710d69347638b82371a43238c1398a6d1a3e34845a78b531a39348669082ed0ffa238c1b482731582025c620853e9a43046c274896719fa2d344e48c3b187a14fc56086df06d21ff268fcb5116aa34765808cfd1392346e43c89669a330c6420284b09a2f118c29f4d1584ea01ca688ca671a21344e36d8d11902e11f2687cd0f16fe31cc5604d0f98e21ad2686c499182220ba685cc13182e342624c8cd5105d341e1928c131346335c24c4d05951a340e5098d01961e0e2a67fc0df146a24b41f28b2c99fb1db431d4cfb8f02171a67cc38f0b8d33de48485c699eb16442e34cf3837a171a678ca170b8d33be34685c699db0a542e34ceb9052171a674c48d0b8d339e02185c699cb2b442e34ce38e76171a670c25b0b8d337e2e3844b03dd33762e382d303dd336e2e3886703dd33662e3894f03dd335e2e385cd03dd33562e383cd03dd334e31986c099a309143604ccf8fb21b02666c8610eca171a665c86106fe171a664c86111ea171a663c8610aee171a662c8db10c1330e2ac88609983042c4304cbf8f62218265ec86103c6133a65dc861057e133a65cc861158a133a65bc8610696133a65ac5c7041203e2659c5c707c203e2658c5c7003a03e2657c86110d60f22656c86109b20f22655c861020a0f22654c86112aa0f22653ca810d81329629686c0994726d43604ca18c521b0264fc4070d8132763608041059d326e3608357059d326636088d1059d325e360854d059d3256360817b059d324e360864b059d3246360807f059d323e0cd80f8991b027c07c4c8b87d203e2644c02301f1321e3d280f8990b0ecc07c4c83926603e2640c0f91576252263fc0f90686252263ec0f90a72252263dc0f91386252263cc0f90c6a252263bc0f9048e252263ac0f908662522639c0f900d62522638c0f915f62522637c0f910e20f22636c0f909ba0f22635c0f9021a0f22634c0f912ba0f22633c7910d8131961cf86c098c724643604c618792167c07c4c5f8792072c07c4c5d8792289c07c4c5b87921a7c07c4c5982320f2262bc965079131562f183c898a7082c1e44c5187c60f22627c01f0791313659583c898971e841e44c49875e0f22623c92b079131161e489bd0001310e1e48241000131061e4842b000130fe1e48063000130f61e4875d000130ee1e48377000130e628b81ee986f05040f74c35933a07ba619c60f03dd30c620581ee985f1cfc0f74c2d86b607ba615c08503dd30a652c81ee984f1b2c0f74c2585b207ba611c4d703dd30860f78b430b8d307e0f787b70b8d30761e081ee983707bc52585c6983307bc16285c6982f07bc26385c6982b07bc56585c6982707bc1a985c6982307bc46685c6981f07bc47384ce981b07bc2b484ce981707bc4f984ce981311c41674c0781520b3a602c6f1059d300e18282ce980322441674bff88a2133a5fec089099d2fee52f84ce97f31b442674bf785be133a5fac86d099d2fce26d84ce97e3041c2674bef92ae133a5f6c5d5099d2fae26789c710c12fa6267863910c12f9e267857f10c12f96267847b10c12f8e0f7815d12912f860f789b712912f7e0f7862b12912f760f7823d12912f6e58f82ce97b306841674bd793ee0b3a5eac675059d2f4e13e82ce97a3202c1674bcf88de0b3a5e6ca77059d2f2e37582ce97930c041674bc791120b3a5e2c2cf01061b025e1c2cf14ae1b025e0c6c7059d2efe16782d50d812ef616784d30d812eee16780ff0d812ee616785cf0d812ede16781f50d812ed616783cf0d812ece1678b410d812ec616789410d812ebe16785bf0d812eb616780ed0d812eae25382ce975316b44a44ba783b225225d2ca3712912e8e358894897430ae44a44b9f909a25225cec4b912912e6e070894897332ad44a44b978e4e25225cacaf312912e4e3af894897230de44a44b8f9292203407c4b8d9292029c07c4b8b929229e407c4b898dde25225c3c949111e03e25c2c949025a03e25c1c9490be603e25c0c94907e603e25bfc949005a03e25bec949072a03e25bdc9490b2a03e25bcc9490a7600025bbc94902d200025bac949138a00025b9c18d059d2dc64f282ce96df19741674b6d84d60b3a5b5c457059d2da60008a6312912d9e00086d712912d9600082e712912d8e2b6800096c319bc0004b5f900e00025aec3eb00012d6e000899107912d66000860507912d5e00088cf07912d5600089d507912d4e000864907912d46000844907912d3e000807d07912d360008a550791) (ReplayFast.packedGroup 6 0x3bbe2028ec69ddb3b747554eeb99b2337c24c832513461a2c3e4850f164a2ab2774c91109353b9e2bd88929dcb20bc48288249dc7302c60680049dc3038c76fc17107953b766ff8c6e9caf395c68e4edb87861ca2765cc1719b2337466f8499105e3b2c4d14d0b8b16122434589051a153b662878d0989121a2c4828d089daf0adc3814e779b4239da76acdf90fad387e70f83249da70c443c94cb399660c92768c57b0a013b3e45087e29cb31e1c7564e5f9a3a397c6908e5910a93b3615b8ab69d97386c313868b0962143c3cc4ec98f922012763c4b10c4d395672a8a469d8b37444cb4e599a3e39641dd4d1f9b3e347a761c43f1d830fbc1814ebf80ee1a1275ec1731d7701dc5074d139bda344a688cabd15f9344e22e87f91a2605846884eb99c06089a75bcb331a0b0be4683c19d1a0e34141574eab818a244475589809d6b1e1c4184eb3894a0e841888e9f9d3e1a12758c787086a3abe33f85009a6334c449a80489d5b0a740454d03880a340c0614eab8cfe280c28081850f0e3a9414e82dd01153aa66e182ca9d4f16ac3b34ea595aa36dc39e4ea390ae2322750caa30b4214245078e9f80ee25640b988730b7a130a74ec4c302e601da659ccd919be126468cc9a31a0234643134e579cae0a3a637cc6f195e32cc0fb4e9b9c0a202274cc123147d3a5e69782509d2b2074075864116093a4e44185b09a0f08ec0ad8d0709613a4635a8e8312b13a3e22982db168939de0468af51cee1fc2746ccb905c2077c30a87f31cc53a2e35c8e89958e094c743c77308fe3472742cb0113913a0e70c8509103a2c1432080eb148e043c3f9822d0c2a196c26f8873077e16f442b84c3119205cc220807703621a14544831100761e4c2528aa302ae188468789ed1a2e2b0457182731c960b82740c1850116280c24d8e7f9302244273ec5ab03e139ee6a78deb1aea2fce5838bf30c8539e66f585a31aea190a73bc8a1067d39d645682629ce7367c0f54e718fea05c409f4e6f92b207f4439893e9cc7398c5a689c909d23494284881d160a19040758a47021e2562736cc1f089939ae4b58bb905e1316e6d08cb907721eac19e8ab3117a181c6c88c5b18be327a734c5c318960b2a733cb6b1bc20e24732c1ad17320a2a731ccfd12ce046c6928509103a2c1432080eb148e043c4ac4e619c4e2b0272fcaa30b42142472ec81d12b22c140878641148e03aa72dcc3b0a7d39661478e57960a19040758a471cab043c4ac4e319c622d2a729ce0105ba26ec6cd81809ca30f2c72481e49c9f0f4c0b889ca9a3f37244a24d1796ae345c68f4e4d9b020bbc446843c9a1f1d3420d862115461e4c6874e4b987e310c6934e499466080a723cc6519a613941a888b69c8b0f0c5a54e4391422a92720c21112e22acc3f185809c7f0fbc2404e3d94660f4a71dc5ab0bb138e63bd828a9c6f22841144e358fc6272c5598a3312e20f4c1088dab0d6538ce3948e3187860052717c3d90a56002a716cc4518862b045ab8d1f0a7e118c68789ed0f2638a43a64e2b95c62b02714caa30c41389e57182729a3b077c4c281cd1a3934c63368d309a0f268c66b8cdb1a0e386c4178c11182e3892683c7990a1e0a4c3458319080a341a712c499064a3404711c3190809388670d882e9c3f0a4c18c84050962108c3138aad13462c9466b8e1d8a1e1a2c24c4e1b961e1df2680cd010371340e68180ba9c33246c68e4d219362348270bc76d1411385605a8a849c271bec1854e11912e140a707c5fd044138361fe80369c172c743c64e09873a245a703c59b03913816511869c9c070a8441b4e01893e032a6ffca9b0e2137f619588b09bf7147c0a74df98826013a6fbcadf0e9137d61b288de9be7157c0c74df193ce19826f7c26f0fed37b622d80929bd704544b04de98bbe081a6f3c3dd00313796594879c9bc70eac4934de194621aaa6efc2b3108d37762d38d109bb707446884dd9945a34426ebc6a51a2137561558d109ba721046884dd19a2211e43604dcf9a2202c43604ca7994e34426e6c5f91a21372e10e8d109b930fe46884dc7806634426e2cb191a21370e3c48d109b830e6c6884dbf922634426dec5991a2136ee0e28d109b730ba46884db79a2221d46894db59a2213846894db39a2204446894db19a22257c6894daf9a2217746894dad9a2208146894dab9a220f6c6894da99a22005c6894da79a222c9c6894da59a221e6c6894da39a220ea46894da19a22208c3604d9f9a22121c3604d9d94c234426cdc6d31a2136661728d109b2f1db44d74d958eda187a6c9c76d083136463b685350791363e3e18d129b1b107c6894d8b80ae344a6c4cae71a25361e3a88d129b0b0dbc6894d839a2600e41674bdb97b6344a6c0cd130f1e0b3a6bfca9d1a2535f63898d129af70cb46894d799166344a6bbc5211a2535d60a88d129ae726ac6894d718c36344a6b7c2311a2535b620a8d129ad734443cf8d129ad334441d68d129acf24a46894d659a2616a46884d639a2607546884d619a261ab46884d5f9a260ad46884d5d9a2621246884d5b9a2212dc6894d599a26036c6884d579a262ac46884d559a261c846884d539a262bbc6884d519a260a9c1674d4f9a2620e41674bab9756344a6a6cd13057a34426a5c4bf1a25352655f8d129a8f1cb46894d45868e344a6a1c76d0429)) (q (ReplayFast.packedGroup 6 0x143c6e78c711716392c1398c451886304424c89590d1621cc2c585bd14a6130c344817303be01dc7598e830d0a055c35a83111f2a1b647168fd50bf600d45718731017e379c2938c630422366442a4fd590f6284401a4fd39ef61fcc026870d0b2e17dc057876918ee3f3c1af8345197a268c68083191e7624d402485b1157a2bf440a898112220314116865b051228fc750850f19c2193419e84090bd6373c6388b8b1c9632bc6548c4518861c74474852f093206143458ea51b3a162c70d8e0514a620bc4ac81df1d663a0c0ab86b51f2a1b6458d8de710f6084463187309fa317b40454fcf98e2305424c8f7b0fe6013438685970bee02bc3b48c1912b220bc7e78e1b147e1a2c2878ea09f9f31dc63a8c7311820d1457e835f102a2e0c0ef89810d6a24440628e829f9b38046578ca902c6375c46a4ef197ce3bc27b8cdeb1b3e37847b8893c9f971b541df4fc9977e2ee40bc807b1a9e2fcc6ad8d429f23306c60c8c151f213f1e5a88b4f0ed60c6c1408b889f8b37941434faf97d2353c6ae8fae9f8736040998bc9049d397e709858717de1dda72bcc3f05c218543f98de503be395c72f89eb07753f060ef85090b422a8c690871b10a93efe21784ee9f7b2f246c0890b085e21f41278f419e8211a2744c10f1d113eee7098d651ab62c2a637cdff12a231ba7b4cad71ed13ee64098dab14fd343e1d084a502ae343c0ca8c751a4d3ede6f380529f6b2074582864101d6291c087865b13c621cc43785bd1aea3af27d9cbe317ba30142dc856a9f632b8c3324eef93a23bbc3f888a10d9e0cfc7c34faf9276356c0fd8d430b1a0bea715cb4f16ae2d6c5c08b011a46349c310827318e638aa7d6ca8f0fda2f027d5c9cf0a8e0c6c2458281118e093c0398b9b17262e227d4c09b1f4f19142a34fa58a8e19144634fa391822bf27d0c81513013e7e5d582549a07340c1924f9d8eda08d27c4cdcf1b32319c43b82109ecb3d946914e7f818a205473f4d2d8e5610d433f85010f0e20c466e8b5905c205240ef865b1cc61fcc30a80c51222260440a8afd157a0d7c6968f8912b13e6e6fd8cab195a0c4a7ccc5191ab61c227b7cdeb1edd3e5e5c08d23026a2074582864101d6291c08789589f2b01442b281951a2e106c5604d358cda13cc1da80e5049206ac18380310d32269c455883105c21e1c69a85010b6219fc39584349f27046c274896713922d3467e4f919c3e3c0e7a38e209a17342c7814f8f900210da7c6c61504d13e2e582881c9a132fa46f58d4f160e05d454789750f5a350c6b2893a9a57143c5ee8be1182a30646958d090dfe0b340618d8903e53e2643983110b7a3a7674e86849f0f37dc57a8c4d0c5d348e55187931a452fce6f58bab17e53e166f58bab045635f412a4eef9b421b3c0464f3b9e763bbc69a4f8398060fc408f4f81994e37c449c4f7f995a32a466986dd116d388e60d8d2b1c460c927bec22d0cb53dee61f8e6303bd3de603c8d5d1201343666e8cd91a030a4c6808e1b1a193dde6f0814b10f623e27bace8b12b138e65ec887b1c713dce29583d89ee338c44a24f6f91c2347a7b6c4cb1b5a293a7b5cdeb11c20cdc7b04f639be236047b14f69904213ba7b3c8a50d9a050a7b2cc671b9e2e2c6f3887b0bca012442a88771b3208427b1c9691aee18f27b0cd9f128a3d7e7188d289ebb3d447198d289c930f4c7248d289d9f38046578ca91d4a2c0c76782289bd337a42224f5b9bc22f2c30b81ac9eb3278c4374f5785261bfa7aac1c3120629427a9cca70d6605ac49c4f51995232ac1214f4f9ba2139466989969e9b0cf459e8cbe9e97329c23688fb03b93d260d88a889d630f0c4a14d3d86be3adc12481ab060e00c434c89a71a7a20c469b8eb09e8f335466d8d19893234641924f45969e3b527a1c4371e8320041a44f3f85ba3ccc57a8f3d9d9a23da79dcbe706493ce626185449c33142470c86b49ce339c46dc4f379a5e2cd2765c02f0d9e2bd2778cbe51de13c267848c111c3d3c2e0e18f0a99bf337c4d186271d9612c279acdfd14093af62618ebd07753b2e66e8eca9e67366c4dd86f49d973b2c6088c13105e0c9470d8cb3880a0a4c18c4ecb9d9632ca798cd8d168d3cb62c58f2c9e5f143c2448f2d8d1624146864ea197ce2f947504f2b902a04ba794c31b00123072793c9730b613c966548cab0fa53c2678184b10846189c55689a31e120c92791c6cf1e1d3c867008b469e3f16ac0fc4f1d8aba21ba78dcd350b613c363a18f0c9e3323fc78bc67f1126098a763cec713453c564ac88730b793c4e06184991a021bfa788c07508062c0a787cdd50f0a39da786c6911cd53c2e19180669e132c9466d8f078a1e20bc782c90509113c0e2c58293063210141924ef189e6341c336840f196e3bc2775ce1f0cda13cc1da872b097a16c41af89731dd62012771ce011dc53a2e2ed8e8a9d13079c7444e87939a3a1a682cd05004934761478d1c9d6f3adc15d4d079a0e1b92780c72907860942684c58b1a113b96772898e9dff2ab459283249d4332e465e840f13460c940918b25100a2ab43e44e57845a196c26f83bf10ae232422085831cae3a8418887f30c4218541708e4b1c4e38b277ec2e11df718543f94ef99ba2334c6ed89971ca60c7477bc3c30c193bd647b8ef38a56000a756c7870a663ab2778c3251346) (q (ReplayFast.packedGroup 6 0x37ac5d58a291ade190a79dce130591345e7258273188a310c3a68ae313da345c5604d01997a268c68083191e7616c47bd87f3009a1c342cb85f7015e1da4725827318ee3384326833d1f9e0d7c1a28a3f1d42143c37f8935157a2bf440a8289130204bc48880c5093608b432d8f2d1fa63a444ac88730b7a130c0b980770d0a077c1888e2d15c63acc293822d0cb6256443985bd098605cc03b868503be0c4472582731c5a2b8c3108c3f18e2310c6228e830d6a343c7158c8b141e207458285450c8203ac49f8843078e09643f584090e320ee42f58dcf195a32a47548fe11fbe2f0c64a8c97194a1cc459c814b16da21dc45b8f651e693f7e70a8b7f1be209646578ca91fba29046d58dad1b8637143878dc71bde0eec42a81fd018616cc7ef824d1a8a229470282fd11aa0612754c959045a196c6458e4b188a310c4398ea90b7a3e54261815702e6129403b83a10d0a0c440ef4ea9845a196c43985bd0986210c38c83b91b9e32b4654881d160a15147548dc70eae3f745e18c95192e32943988b3916da21dc45b8dfd11fe39d40d64ea98bd60ee4116865b10e616f4261817300ee283c7f0884308ea10241e2871501863aa442185eb17163e22754c8551d5232bc6548e1b1b120bf406085869c37061408b8ea51b3a154470284291ad6161c416808a9d530eec6cf8ca11d5231c46228c431c360bf46a388a502862e5c35a8e8303bd386e6e78b8b195e32a461f8185022e3a946ce84290422318c6ca4ea99d5232ec65c8caf1952383453e8fd9030a045c2148ea49d233f4c7bd87f3009a1c342cb85f7015e1da463b8fcf06be0d1451f8ea10a1e3cb43de83c7159e32f44d18d0106323cec2d88abd15fa20544c08911018a08b44f1865b09360a2437f8ce10c9a0cf420485eb140231c461f8f931a4a392c1398c45188621bc6c08e911ef608b44f1886f1d42143c70d868b093236046578ca90436300c7eb8fdb185212d40c28d3b1d4a030c70284291af2161c54b808a9d2320bc4ac88730b7a130c0b981df00ee14247598e830d0a055c35a83111f2a14147168ae30a4e3a447bd89e3121621ba748ce911ad23ed46bb8d7910aa030c6cc8aab06761bd45eb88e1087a13ac3984e918a0a36045c587e112d221546f38f889fbf2eac39c8179123a110c2868d12991730fc7c98d250a12077a7eccd8905fa161a7f0c84317163f843ab80c31afe3e2442a4fe19ad2210c6e78b8b1fba32841dd8d7b1f1221527ebce07022e39b46c681849fa73dec3f9804d0e1a165c2fb80af0ed231dc7e7835f068a28fc750850f1e5a1ef45678cbd1346340418c8f3b0b622af457e881513022444062822d13c624d46388c45188601247e98e071fae3f8465e8c7713463dec3f9804d0e1a165c2fb80af0ed23f3c1af8345147e3a842878d0106323cec2d88abd15fa20544c08911018a08b4796865b1c9631146218fd91f2a055c75981de9fb3373c65e8c7719c2193419e83b913463dec3f9804d0e1a165c2fb80af0ed23f3c1af8345147e3a842878d010dfe0c6479d85b1157a2bf440a89811222031449a80491fb23f4c6438fd719160a246388c4518862b3c52987bd1fbe12643458e1b105e077c7488c3f1f2634942848e07018a08b432d8e4b04e631145bf8ac112b22b8c36c8eb31fc6149c43d8fd1194a1cc27f1ce070d1200d27f0c86f1b023f847bd822d13c621bc6228c4312b22f5c0ef8e830d6a14147264fe1905e386c345849912b2300c5eb81df1cda3a0c6ae86b505de01ca796cf2d09113f7e7038d83180639b46c68a6903093f561778bd5087a2ea47ea4fd18db23f447ee8dc51b8e2154061811d01460fea7e8c6d91ef6031411689e30fe6013424d886f1b020bbc282843d07f600d43f08bd51c0a27fc6fe8fb50e62022c3a58f5c9fbb37c43594fd39ef61fcc026870d0b2e17dc057876918ee3f3c1af8345197a268c68083191e7624d40248a3f1d42143c7e98fd78b2620bc70d868b07e212627e9cf7b0fe6013438685970bee02bc3b48c771f9e0d7c1a28cbd1346340418c8f3b126a01242d88abd15fa20544c08911018a0a2451f8ea10a1e3384326833d081217ac7e98fdb1fae20ba7edce1b1fb61a2c60184989fb338547ec8e071fa53f6670a8f7b0fe6013438685970bee02bc3b48c771f9e0d7c1a28cbd1346340418c8f3b0b622af457e8289147e3a8428784891fb23f747ec8c89190e32f463b8ce10c9a0cf40af8e150f9a26e46e38f7b0fe6013438685970bee02bc3b48fcf06be0d144d18d0106323cec49a80490b622af457e881513022444062822d0cb6126c1448a3f1d42143c2048a0118e2392c1398c451886304424c89590d1621cc2c585bd14a6130c0b981df00ee3acc741868502ae1ad41888f950db238b457185270d123f542fd80350e62381405f88551f9a1bd40c283671fa13f764178e1b120a1a2c3de84991b06300c7368d8d14d2061269dccaf195206146ce8dd70aa13f6670a8f7b0fe6013438685970bee02bc3b48c771f9e0d7c1a28cbd1346340418c8f3b126a01242d88abd15fa20544c08911018a0a2451f8ea10a1e1224670864d067a10242f58caf19523f5c4178e1b120a1a2c3de84991b0630247ec8d3a9fb712246578ca91c36241434587bd0932360c7368fd99ad636340c28d9d0aa13f5e116865b1d42) (ReplayFast.packedGroup 6 0x5c42eb8cbe993f05c42888c9ea28305c438f513f82e22d2289ec171161944ee0b8872ea27305c434d51378a56080465f51358a5604f464f4b598a5629ac5ac4d918a56212c6c851338a5619f2898c52b126144be2958736a25b14ac3f2512b8a56128a894c52b0951449e1e183d7197d36e61e1808f1b7144961e180dd1b21448e1e18284a2430f0c434511f87860a6a834c0e9144a41a288ec0e902fe2f025c4c0e911e22e2288dc0e905f6350a88cc0e91585445e0748734a22b03a40e0511381d2092a888ca8313b22f02736ca830aa639b2887ca8304ed44365418176a2172a0c399510995060d3a883c5d304da36e2882c5d3113a327a82dc5d30f8e416a881c5d308c22d62880c5d303ae364287fc5d3054543f61f7864d19c143ee1f7820ea1f30fbc08050f787de14f27f6c707063e3fb27fac70707623fd287ac70705022e22879c70711b943c63838a90a1df1c1c1d250ed8e0e2702875c7070d0543a6383844ea1cf1c1c42d50e58e0e1582871c7070bdd307632883d118394386328801b1acd437e328867917114376328825f1cd9436e32889751a8543663288864a1af194416350d58ca21d4a869c65102cd434642a82a50661433e42a84a50a4d348642a8aa31a413ec65608731083606527c9cac10e623ec47c950cd9142275c67050cb9142004c65f50c9914229946dc50c79142181c64f50c591421c946c850c391421352860c2971fd942fe2488feca17b235c73650bb830639b285cc7bd1cd942de0818c1ca16b174460e502d8b8a40b2859c3551acd42c612e8bc0a15f152c5e050ad93f62e22855c1a5171142a62b98b88a14f111c7fb50a5910a350a851c07b1a8542860be8ce0a13f0d64670509d8a9e338284dc95b197d42664c98c9ea12f1abc6c85095924a2ab2849caeb100942461098a3ea11f2444062508d894a055a845c0f10c8d342642b834c9a3b2c1468e4d1b8aca346a738c9ed1a37118c68d4e019c0239c40c04f5d9bee3d727d7cfaf1a113cd66f58f349d9f382c7674ecb9bee3b2a791cdf717d233447914f679bca3d9a7ecce131fb139966f08e649e23382c7884f339bca3cca798ce011e6142267018994a10f380c44f50859c061822841ce01000942067058074a0ff382c1c34dfb9bf60c4a83ecdfb0a1541ee6fd8898a0f337ec4c350779bca2a5283ace0d09fd41ce6f085baa0e33784522506f9bc21ada836cde1127941ae70686f2a0d335a406650679bce0daa832cde711c9418e7028670a0c338144fa505f9c0a09e282ece05033d37b66f6814ca0b72e3447550599bc223e282bcded0c3141566f288a4a0a7384c2c350519c021542827cdcf04214136709885ca097380446a50499c020602823ce0b0ee1411670588fca087379423b50419bca02b281fce0b0b0140f67058b02a077380c09450399bee10b281bcdf7048540d66fb8066a067379437a50319bee18ba5accb5909cd40be7098b0aa05b2fac3f7502b9bda0642814ce130d79409e70980f4a04b379c49150239c162c6a810cde50285407e6f28320a03b382c10f501b9c1617ea80cce0b07f5405e7098776a02b37dc05550139bee11ca808cdf714f5403e6fb8282a01b35ac490500b9bf612b2804ce150849401e70a89b8a00b382c3c550039c1600d2800cde105153ffe6fb867a9ffb37dc4074ffb97d224ea7fccde114093fde5ac88ec9feb2e344974ff39bc215f27f8cde10d013fbe6f081ac9fdb30844514feb9bf603527f4cdfb0d453f9e6fd8a2a9fcb37ec41f4fd19b4202327f1cdf70fa53ed66f081e49fbf36047ef4fdd994e3f727e1cdf11f8534ee5e88bf29a5738046954f9f9bd63e7a792cdf71e493d466fb8f509ea737c47a94f0d86f63c3273dcbd11cf5347e6f58d1e9a2b37c468a4ea59c023a927b6ce131ed93f6e6f28fb89a87353c6a14e6d9b0639b27bcce131ef13e666f28f989faf38044a68d650b95399e5ec8e669c372f1c2d18f849edf328c7b74eeb97ce3baa796cf2d08753e267008bdd17c20ef46a585ca9ceb329c6e28fdc9f2b37ec54c89df044a1a8a79acbab1af62c1a76bc185140626027a7cc1f195a32a47238f4f1dae12a27b2c52b0d0d3f7e6f88073051a18f27e6cd9b1f99348e68b86211a460c440ef4fe19bda22ba754c3c3106538ae4c18bc91ec5343e13d82ff1a01396e2aa89810fb62052742cc7318ea34a47ae87b31b220fbc45e4c5f8f662cfc1f788a11296181c64f8c5f175a17225a9cc5f0b913e4e36f82ed09d23e4c5a98b4f1d093e4e72d8f929e93215c46484411e912d6e01883071a1b06ac778c2491d6f3adc07283b51de20c6468684f316b619b2745ce8b12b13a0e1da84bc9d671da4716c0af1a7b17dc7bac5970e1a33f667e84551ee934d60c58efb9df634d47c88d3c96b73e441af4efb99be34d267ec04d0fe6104467e4e639cc61fcc30a8c4505c134960ef8c3d1a49398e0ef8c3d1cc533f67bd82e09a171e64685850e9887310c77d8cfc9887310c1704e2783be30ec692cf930a12349267ec1df1876398a68dcd1b19f93e5e7488f970c413a467488e2716b62d3c7e94e9196ae3cb45604fd39602349a796cf2d1fa603e44fe83c89fa73f4c4a4890f01f13f4e0008a1d07913cb67968fd300021a541e44fd392920e6407c4f2d81f2069c1e44ea19bda0c344f44fcf978e)))) (q (q (ReplayFast.packedGroup 6 0x494677f8ec8a49f3e8479581451dd149366c69228a4973b5c77450198db24062924cd772041491e0e7918aa48b470c04e8faca487319c8da5241980a42ba91fcdcb1cd148f65a88b5524772c048b94eb398ee3aca91cc9a1236548de57b874310f948d65678c090e3a159c85c8d5d232148ce5b88d4b214548c61f890b8a45f28a46894f2f8b163cba916ce1d182e3882915cbe51ee948a68418f31099237fa913ce551d2948965f28e82a447423c74f52219d92487290fcacf0b16446470e8f570056361485e521d97ca3a6290dcc712401486690b8c1b183230548498ec91d16335c66d8ee4a42f479460d8efea42b2bdc7b4521397064832908d0cf18e24582907cbdd17be40743e0901aa41b34846388ed2a4172f8c5ee8c050ad548265c18c711c313a7e1168efd0cb63a7c8f352079b3240ca902cd172195480e32d8e9ea40347e45c191611a42433c7698d1723ef3a7475a91f6a3ff306460a91fd9eae3c4c66a8e20a3eb3bec78a8e9d170638a47c9cc711da547ee38d8c711a423f2c5c28b8318e647ec74e8f151df6035c7a491f51f2547ee5c18ed298833e4c62087310e9a0652620cc3d1882349a8fccfcb1e9147de32d8f14a3eb458486751f3996e334462f51f18a0e156c8f7d06d1a7334e47e24f6b9b32328c6338d1f1ed61eec8f6c669236947ae6338dcf18ea32dc65c8cd118be41b46948c510cd236448d051e99b8645da8f3cb831a45385e5c38b851e5a093470b51e5983230542c58ed8a3c7478c5c18c711da5478e5c28e2923c331d46398e611fa5477e5c18b851f263b4c71451dd9942329475e8e271a4a3ec47e94f3f9bee26ec79f4e419716373c7204d1b80e214fc4e48ac10e620a9445a87bf1a353f566f88e0b1fa939de5f48df71ced38d66f88ca71c69385e58080711c2d476e3338de117aa3d8c7a188f89ec3328c6f58f609ddf33445f48eee9e1f37dc5f48f0e9ce301c429f89c91582106c73851d980e214fc4e4873100a2346a7b5cca31b923daa8ebcd811be20ffc31e4f69980a3da2785c5631bee3c2a7fdcd51100200347fd51d5975a200435d8ac8a3a735443228b371ff547466a986450f9e1d62762cc1f02e22a4c76251cf999a14ac4318b52a39b2eb407481e91591472e5d68a8314922b22827cb8b0ba60bdc82751c987de12cc06c51c7999a0fbc4a58b52a38b354c383805f0eb1470e5d68707098a2b228e0cd510ca21eb47fd51bf9aa619442138758a37b2eb43288859159146ee60f88a10a263b12806c8a10f2e40328dcc8a1108a03628dbcccd114203ec5a951b5971622844b8904ea36735440f68ffaa3632eb41618ac8a35f307c18e8ec4a35b307c05e8ec4a357307c3818ec4a35333342688b52a34f2e2c2f5904ea34b2e2c440904ea3472e2c090904ea3432e2c278904e9f7308e46f287fb0ab63ee27eccd7f1fb13ece4108b711f6539466518deb1b9631946cf8de10e9615244bf8e5105953d566cf8deb0ac63d527a5cdf111723d2a73ccbab179e39e277ccc1f0dba3be2635cc6b1bc60c9a8cfce11036946765d58deb0fcd466e5d58deb160d39365eb8df11c9932c67048cb1019d3b565f18ed4a33338245ef865e9bdf37bc05b51979bde20628cacde316ea254a8c9cd811be21f828c8cd811be201ca8c7cd811be210f28c6cbab1bd62c1a8c5cbab1bd6190a8c4cd811be2093a8c3cd811be218f28c2ce0f199200828c1cdf1194e16d28c0cdf1194e29028bfcdef087145f66f787dea2f737c465381dca2f3382465884a098bb377c62e8a0ca2ef367c6f589449ce737ac73951759b3e37ac5284e699bd6367c7344b799bd6367c1654cb59bd6367c2e14df9995a37e465a884e9bff37fc5bc8acca2e701c429f89c90e9a39c26a0cb791a813d165f18f449fa32fa40b889e11fa145c65f4852b0cb23f428b7cbe90786099c7e8516d97d222843f88fd0a2d72fa40c48fd0a2d304243bc84829a3b003c4c485a49d771d14486849299ff2b644be86ed13f2019467f81649a6b25640fe8d350daa1ed2744c9591d1207f27e5c9591a6a3f2a684cb390776342475d4f3996720eec79c8d1c9d7f2ce46848ebe9f172ce479c8f8a9d0f2ce40758e869d470eec75184410b05459e1dd8d1d01d61902769c1df1da61ad270cce1903bd3d267a481dea2cb077c18883a0a2c7077c28485a0996732cc1924e8b864a0e9c19c4e83881e012444189349a0f103c1af8d071d053dd620780491a0e1e9a749ce93081d3a6674c840e9c5b0d7c2aa8e2d157a01b2682c35f0092341425e4ee786be13cc7414d119a220d7a759ceb3068a0d7a778c18504c63bc47734d3d9a7a0a240c24ed1830a3bc47684d0d9a1a1bdc1314f2b84c63cac7ba4b5b85c2022c5ad8a2102913e36170886f1f1a3a2a75ac2e11d6a05228b0c03b0d69457e24c80c30d16226a772cee509313c16061882f1e0a226a7abcf5701853ade75b86370aa945763ed85549dd3022c7748cfc9d933b244d1515b9346016c0505159809213cc3d34f1d809225cc49a4efb9df63c725e0c8010c9e2f026a1c80109ea350a8abc801117d45564008468a2a7200402c515190022be28a7c8011195359e32283df1acd3fde32287551fed453632281251a85452e3228256a293191457651478c8a1d8a8a2c6450531450e322826099c305c44698ce0997f) (ReplayFast.packedGroup 6 0x4b765ef8bdd20054b6e7708b78a5b34a54910921725854b4e94a92211dfe2f5469192d30296260c96b918f06923e3c7f852d78b1617c41c98ed8a5ab32f47638d0b0fd62f5480052d38fd62f540a58ff0a5a346ec2e09026a5934b2c65e8f1b1d8e14145d490030e3a4b22967d2cb14a62b3c5c08b831b0246448c78d590a0a2ea4801809d14e61c7485791d517ce42d2965ccbd1e364b2c76352cda5862b3c5e48c77197a260c78a918f0cb608b48478fa11a223c6c81d8ec7259717c41c992c997ce3c0c65952c796463f2c7a452c598e238ac8b08fcb1e914b0e63b8cbd1a163b1c78a8f1b0cb639fe6888e7f0459365e94a92211a2e2e0c8fc91f5242e45843f5908d25722f545b69000a57b4af487fcc711a2e38a47698f151d394af65ea8d1719163c5474e9165219e4af43ee910b1c563e2a95ecb6d1cc94b0663b8d37086a3abc6388e051a2e32f47638fcb1a163d243f58acf16464aac116908f25824aac1168cbd1d8e342c5678c771a6e10d470292b51d3a49b46bb8bd725764642960d0cf21a245948b092b91d3a49b45ea92c117022dfc95c8cbd1d8e342c3f58c45187e4ab495e8e58a58318fc96092bf1cb14b066558ca9187e274496082a901a243fc76d8d96a5832f5463b8d37086a32b465488b719a62db46808ff9174a14748c78f171c2a26b484052bf97022dfc6228c3f257b399c738822f1fe14aee5f3926519654ade6bb908f1f4232f47638c771a6e10d47578e05195e39644e892ad13363aac17e890722ba2f5c95b52b9988a392c61f91d99f622d445aa8b5723b14ade31f8d0b159e1e647ef91911c2a42041198d011c42334c7ab8dd323554ad63f58eaf188a32bc7258c3f22ca348c8468b7f17023ec45b692b11cb24ab44cd8eab256639c41178ff2a567004491952b196da2e045bf87eb1fe608bc12692af9a8a4a42956c9d125494aae7bd929d8cb64a747ac529f9dae17b472c4ec198ee3dec68b8d1125463e84847822d0cb63d6494e9225024e433c954d1651e2a3a7294ecd17188a32f47258ec71e2a342c74e87eb159e4594691908d219e2dfc7d88bd516da3d8c5d28ff89efb320c64388430e36035c7be8c8b18ee3e4494e92a9207634447d0908f045a196c78a8e9d1a4645948468cbd1d8e342c3f58e4b188a2dfc7d88c9b1f154aa665e8ec71a161fac63b8d371c0a31146578ca91c9629d458880a317ce340c9548ea51bae266c760915d1f42423c774822d254a196c78a8e9d22ca348c8468b7f1f6216145b6929ea55332f476381271a161fac63b8d37086a322c6228e4b1dae423c116865b1e2a3a748b28d23211a2dfc7d88c9b1f154a7e94f8f2aa5434a84752529d9f2231dc68b90cf22ca3a7478a865b045a423c7d08d1120762f9c68b90cf22ca3a7478a865b045a423c7d08fcb1e9231c48b08b2321a232f47638c771a6e10d47578e05195e32a494e8ed71d4a266c9538e59071a1b9c8ae92a11a0540ee65c922aa54f392c6228b7f1f624a9c952529d997a3b1c6598d17219e459474e8f150cb608b48478fa11c963f2c7a48b2321a23114638916116fe3ec46858a5318ee34dc21a8eaf1c0a17b407e8a1512ee39648ae8d03254e4a9405287b9253a374c6808e25131a40ec70483f120054a7665e8ec71a16294c94e898d1c421b642c99002a54f423c5b68e38a54b3b348958cab195230fc6cbcf5120620cbc6cb4e39997a3b1c68587eb0b0a4a7c78b4f7d98ee34dc21a8eaf18e2345c78d922517ce3df494a92211dfe31dc69b84351d5e31c47028f7b195e32a47528e391d3e48048478b1101463e848ff92a122b938e67028ca9195e3a9463b8d171a223e84847822d0cb63c5474e91651a4642348678b11014638b49508e4b16fe31147d8929524423bfc7ab858b0fd62db471c4f7da546049c90090cf1a2245947d08e9d211e3df478a52a39a6e10d47bd8d3d1dae488e9118d10a543375c760529f8a3a2f647fc4c9b9796052c7f85107979646be0a58ff89d831024760813f227e3bdc28a8dcf188a371c94e8317131a340433991af1936441a94ecdc720763cec676929b8ce63402912c66d252a32e4912529997a6125c2f352979a2e322c74e8ebd22ca2f4c24b8f35219d4a567bd8fa31d663e849115105a20a2eb466685d30d862d4a949ccaf1952376c82852918b72428a883d1072393354c8e4528fa36a2cfc8365221997a32e4910528d97ca3a4a945d07725134514463528799a2021c8b8503b995e32ac81d52858bc223fc840528398f631e48625281a3f22e145c191e118e2458293fcbe71e8e19b293ecf910cd949ee5e98bd724da3af293cc36d08ce420293bc71d0be242e293ad0cf1556413a939cefd1ca9364663a8c731b21478686791e0a4e32f3490a526f87fe4622936cefb1e2933ae6758cf720fd33be67d8cef20fd49ae63e90fc9a4b354c1e182b101b1389e6458e271a4a431280bcd89202d49a66388e18a4cf1cac5f28d071d26337c33652659216086c781526384e227ac8678c40a4c33ba47d08c771a21497e5b58b311cc9417e790908320be13241b990e71bfd417e79090830992417a92ecfc524b734bc8d15259994609c46e58b171a52495e7188b78a4ab17844e882dd206e3a944538edc9d0331c470c4cfd99fa00442dc8e809a7f34fc67e4ef59dea3f12929cd752315)) (q (ReplayFast.packedGroup 6 0x32f47638d0b159e3f2c5558f7d1ec606cc95c92c51d7d3d8e65e8f1b1d8e342c56787eb17ce32cc97c8b231ec643446bb8e7ea5db35e47ef91911c4200ac7a352c5a5f22c8c84692c521a139fe5eb92fc9ec74ae45ea8b6d20013df68b28f631ef9486e6888f15260f3e8432d908f04593df684692b8a58f3964116530998ee3dec68b93091e364b1c9848f7d260e12bc3449224a58f4b1c90d80d71eb247d473f530998ee3df47bd8f91261232f47638d0b159e321c6388c771efa345c6459307095e0cdc976822d0cb63c5474e91651a46433c7158f8aa6134b1c90d84af01ae3d64116908f1f423444344903aa5db32f47638d0b159e3e4469b84351d5e3f2c8478fa11a2240ec4ff81c71cb24bb40e38cbd1d8e342c56792f91a2e4c246858acf1aee46445e48ebea613433c8b08c851d7d4bb66f88e051a2e45948678d77024e028c9769190a58f42348b28e9d1c0a32f463b8c71190e320c9638fcb24da3d24421871b22c243445c18f150cb608b48478fa11a223c6c5f3903b1d8e049c58880a32542340a90dcf7d03664ae2950cc771a6e10d46578ca91f423b5c950915ca60f2f9c983908d22ca3f2c90d8bc91d7d486e65e8c7725f2423463891611706459474e8f150cb608b48478fa11a223c6c7638cb325b22b3c7be921b2076071c064918f232217a42828d5d21723c0a90dccbd18ee4be48468c7122c22e0c8b28e9d1e2a196c116908f1f42344478d8ec719664b645678b23155643446bb926523214c1e95c929524423bfc7bd9307211e3e8463b8d37086a3abc64392b917aa4a549108f7d1bfa38146578ca924364ae47be8f1b261232f47638d0b211e31dc69b84351d5e321c63892b917aa4be47be8dfd1c0a345c6578ca915564a9414892b6a54b433c8b082911cb24a944cd8ea525fe3b5a984ca112075486e97d8d11242e2b3c90d908f1f424bec7be8aab1422489290dd21b1aee464470a81c7244a0a4472c92a5133618fc75290812546241c8ae8417026e3c5a983c22d1d3e196c9838f7d197a3c6c7638f151a163a747b18aab142240ea983d307197a3b1c78a8d0b1d3a4c1469153079e2a3a748b28d2318ee344464392b91efa37f47028d17195e32a41488a11026e4c1493092251e56162c55590cf254a266c31f8ea51a7a0bf44838f571c5a343c20b9080a60b2b3c3f58bd516da41645d292f5230e497c981cd5b21454c064d68d00a5ff1fac5b6905925ea497c9194f63959e1fac5ea8d1722ca348c8678f63174a2db482c52fda4ca464297dcf9119be344297ccfcb1e914bde75f8b6d220d4bd65b38c45187e2dfc1178e70a5e7164c1f8897b23f93fce3ea811e9fe33fc45db8ff2a5e34a549108cbd1a16485c7638f151e36196c116908f1f42344466c8cdd1e5d4b2660284eea53f12d494ecd8d21714a9e6bd8179178e2fca760cd450499409666e8cd919664b4e9678e24a5bf3c4c7ab92cf98223882966cbc71e6932165e48983231d4bbe7108e1c9b2f22347268ba920053df663b8c871efa365c257833725de3a7493692d914a6321474e8bd725d1321678d9225190a423c7d08d1117be2f744469002990b08b432d8f149b2f3df463b8f7b1a2e32f46cb8aab190a3f2c7a48c7118ee459474e926d22c22e0c9668f152586196c116908f1f42344481d8bd7259d321684692b9190a4a549108bd525be2db496a52df97ce489477f8b6d25be348c9698fd525ae1fac8004c859eb249b48fa822d1d3a423c6918fa11a223c6c7638d0b0fd64b849714d979efa31c46cb8f7d190a321c63b8f7b204a4b0478d8d111f42423c116865b1eb24af495c92a9211940967be8c771a6e10d46438c711c0a3dec6578ca9204a04ec3008e371d4a3b0478d903b254e049c53a8eab045a4a72953cfcb1e922c8c63b8d37086a3abc6388e051a2e433c868916522c23a7478a865b045a423c953929ea5d331dc7c88f150cb608b48478fa11a2240ec96592d9159e3f2c7a48c711a2e46446bb90cf22c24b3496752ef9ef6345c8f391651a46433c97791e71a6e10d47578e051ef632f40938a7501464ba497692611cb23c6c1168ec71eb2342c6bb92cb159e294c9649192a5d34a549108f7b191632bc65492e919163dec65e8ec71a162b3c9788cbd1d8e342c56781791a6e10d47578c8b195632bc654908f1cb23e8476b8d111d4a266c76692f30a4a1d2c8188e0d1e6a3af49368e2b259d4bce2a48f50a5e308b432d8f591e2a38ac7c552e99e362f9c68892a324c23bfc7d08ea5211e266c1168ecd0cb63d6478a8d7725d24bac7068f351d7a25fc7ab888d0b162b3c8c852efa07634447d0908f045a3d646bb92bb997a48947638d0b159e2f5c95d9190a5db34dc21a8f7b197a32bc65492ed1e363b1c5f38d0325de4bac19f8e371d4a3b5c847822d17ae3d62976d1e71ef6322c6558caf195234449518fa11d4a423c4cd822d1d9a196c7ac8f15179e3af42a492eca5df322c4bf927aa5db1d2c81b52eb995632a481c852520614ba60bc8fa725ae231c8c852e7980a4b963ea84eea5c72db473252e199162f2c7c54fd597022db45ea8d811faa2e045bf8b6d17aa36045d28ba7045e463c126816f0692442c6a791c317821be49704fd59ff21dac3ee8aff2226442c05991911faa35645399244a5c329cc80152df97aa3a7496c87eb2001) (q (ReplayFast.packedGroup 6 0x36645b68bd903664afc72c8c6710ee22ec71c8e4097733c6c74e9165211a2ee495c4fd588da15bc68053119b863f725d0cfcf1d792ee674e8d171c5231c47698cbd1d8e342c3f58c8b16da3e2c8c9cbcb25d3052c82c4cd99e2a196c116908f1f42344466c8cdd25dd43fe7cc8de320ad39fe78a865b045a423c7d08d1119b2337473f52898b260fc478152fd9aee4bf2691cc7724454b6693b8f02a55716248118ba31f3139fe2c983f125dd3df65c08b7f1efa3e646a28e7ea6132e045bf825925fe4c341265025a04a486a95ed165219d4bee97d86892579488e39584351ef63cac78b9222a57b4bec95e8c7726124aac74e92d914a64bd46888fa1211e08b432d8f14a5574a549108be71dfe4bec95e92ab01ae3c9419b93091a464c547d0908f045a196c94490ff25ad4a2668b9165219e35dc69191e725124ba48c8919320462ee42828ba102621be444a8f29228a1c749888e6ca51305bc88586f92046401436c93058e3a3ca287fd2ab19163c5468b83371d3a45948678acf01ae3c947158f8aa5f74af495580d71e4a0cdc2578d17191632f49128ec725f6342c7d08acf211e08b432d8f151d3a459469190cf1c563e2a95ed2bd255612bc344903aa5d3345c8b28d23219e2ea46bb9192a56b2f246bb9190a57b4aac06b92bd1e364aac25792b524da2f5c97452b5a55612bc81d92bd197a3c6c7638d0b14a609645f38cb32612345c74e91651a46433c7b192b5203a2e8c7cc52b59e362f9c65e8ec719661c747a385931c414af619b92aa9ec7408c80286d91ec54aae63892aaa5ab14bc79052aba5564a9495c92d5257a4aac95292b925aa28445b692b5256e489494a922117ce3bfc97882590fd62f5498492f91a2e31dc55592f722c243fc867865b045a423c7d08d11170a2e1c82c92491f322d7c76052b597aa2db495293091a2e32f474e91651a464ad474e93051a454ad66858ec7244a2aac86792b51aee2e945cf918725123e6295ad05923b601bc5d091451f314af67928a1116da4c2468b8cbd10861c6c9128ec725f6342c7d08259211e08b432d8f151d3a459469190cf16fe2e047cc81db049a351459890a2a5ef31dc97b52d5a5aa423c116865b1e2a4aac95292b9257a4ad45b693091a2e3a748b28d230e362dfc5c090cf1faa2bfc0379113228a02cc7cc8ba303b640741268d4510fe436a7eacc8b220e3e2a96ad2ab254a4ae495e92b526124a549108fa1262a2f9c74e8eff25e2294c97a8c771a214bd65ef8bdd20394ad695a92fb1086489295acfa1211e08b432d92b510864892958c7eb04b24ac295ad3091a2e32f47638d0b0fd6096478a8e9d22ca348c38d92b4a57b4aac95292b916da4c2494a92211ef63c945ea92bd25ea4a549108be71dfe4c5474e92f114a6483c63b8d10a5eb3e848478e9f17ce3bfc97a8e9d25e21fac80052bda5564a9495c8b6d25564a9495c8bd5252a488495e8e9d17ce3bfc97887eb20014af695592a52572479c63b8d111f42423c116865b257a4b5495c52bda44a2aac95e52f5a52a488477f8b6d1a464bd496b8fd5220e3d0c64252f597022f546c08b6d0fd6294c7fc9107174e4bd47ea901d1a9e0e4c2f88a73216e47348575315a3ce31dc6884f259ef6345c7ac91f5045a423c7d08c771a214ade97d93071e294a9697c908d22ca31dc6388e9d22c24bde5c1921a9efb35ec81052e188523b5a955cc71255640ec9708a111906321c7be930925f22c8c95c908d22ca458474e926d0e36434478d92b9211a459474e8f150cb608b466f8d37086a3abc2428e591e362f9c95c908d22ca3a7478a865b045a423c7d08b8116fe32f47638d0b04b2337c69b92f91646311461f8f9903b624dc68d915d1a8a2dc481090a31afe0044681875b25414b866418c87255640ec7be8f1b197a3b1c68587eb1f964c2497c8b2325c242348b291611d3a49b438d90d125ee3c6c74e8f150cb608b48478cdf1a6e10d47578cbd1d8e342c9878e59254a2e045bf8cbd1e363b1c6858a5304b22f9c97c8b23188a30fc7cc8ba303b624dc80e8d1b0a5e351495092b6a5c34ae47be8f1b197a3b1c68587eb1f962db4970900117963afa970ccbd1d8e342c12c87eb2612345c8b28d23256a1c6c9368cbd1d8e342c3f592e125c54b6e96d8f24a6273b847f153119aca407a95bd2b720414a967d08cbd1e363b1c6858a5317ce32cc66f8d3725494c3e5c08b7f04b24be45918c45187e4bfc68d930d9a8a4c2e5b89290a5ff076c7cc4c9b9936348a95bcd7f1a054a9695286d909c638848ae8f470eb61c746818b1520094a9665e8f1b1d8e342c5298cdf1a6e10d45f38cb3203a408c38e852f1e8e3b5c710862d1432340a95ad0cf25633fc45cf8f98a5573df4955884324da3a748b2908d03664ae2955cf7d1e36337c69b84351d5e32f47638d0b04b22f9c9848d17190e2aac42192ab24da08b474e908f22ca348c7d0908d219e4ae495892b5258a396273fc1db04994b162148571187314cc76b915d1a06351c49b8d7f203d3df66388f7d20764b2c65e8f1b1d8e342c5678fcb26124be461c8a11257242348b29161190a3afa61cd03b259632f478d8ec71a16294c5f38cb325f240148118c39257242348b086d91ec7388438e8f4698734b2c65e8f1b1d8e342c5678be719662f548c78c391c4248d47a34f7d9e36) (ReplayFast.packedGroup 6 0x3afa96cd2d926964b2c6528c71262e32f478d8ec71a16294c66f8d37086a2f9c65992fb1a2e38a464591651da630e496c934b2596329498b8cbd1e363b1c6858a5319be34dc21a8be719664bec781934d1ec530e668192891ec630e4116865b1e2a3e2a965cc8b259649b47c552d9a6963f2c75f8c711e3632f47638d0b0fd6345c71491651da6423495c8bd925c54b2e6028f1b17ce4c5c65e8ec719664a246858947159e2f5c9659191023e357461b92d8a69b318c68b8e0501461b9c4bb934d1dae423c774822d0a92196c7ae8f1506ce4cd261cd08f18c63abc70293431dae17b461c85491cb14d3e6979206a69b319c6578ca914d24c9c28a8ea4a68b345c53a85ed268a433a781cb1514323c0a9a5d33f262d4d266ed8f7f0dba44a48d553479ba646ea9a2cfcd1dad4d0e6ce8a6920964d0682785149873318c68b8c3f0bda049c72c8c39219d4cfe65e8f1b1d8e342c4a38be719661a249448bcd180a2bdc08f533d9df23b5a99dce3d23494ce64568ff8a5974c5c65e8f1b1d8e342c56792cb231d4bb638e8c09162a4bb2825ccaf195236746eb904aa5834b0465952ed9b0a42e2997cd85265d4cd674e92bca64b2f9c65e8f1b1d8e32cc9929334a66f38ec2a1531797164c5a676d08f047e3b5a960c2ff04f64b4a5d0cba11cdd4c6e81f8ec513954c5e98b903b197a3c6c7638d0b159e2f9c659931b1a1e3f54681931d24da3f547bd8f1b17ce32f47638cb31a162b3c6878d03263a3d64116908f10ee0d446388cdf1a6e10d4757825925f6345c7148cad19523a748b28ed325820aa47238d011c4a33b49988e051dae10a411f8e592612433a676cf1b19be34dc21a8cbd1d8e342c5f38f4719da4cc47678ed6a6374c5c6318c7120764bec6568ca9187e4c6c78a865b045a0d4443b933725da49b46528e35264e41fc1548e471a0233bc4d6918100163dcc8968c5d20e14cde81d887706a2301478d8be71e2a196c116908f18c6337c69b8435197a3b1c6598d0b195a32a4720903f1b6e367431f8f4f1dae44a471288b71b1a12d464b90b92652499493652c198c6413c6a68d9d1b323b5c86782fd25814cd66028cbd1e363b1c6858947179a48da976cc051e36337c69b84351d5e32f47638d0b159e2f9c659926517ae4bb468185331cb24cce4109320a663362460284b5265f1e0c85c532d9a8e4afe5218f30a65709447588f3aa5fb290c808531b99163e2c81d8877262e0d4478d8be7197a3b1c6858acf1966345c74e91652636433c97e8c7118c64bec7bd8c8b195a32a461f932b1d7a328c95f822d1eb24c9c71a8dc3055241fc7ee8e47001634047b9912d135a3174838532b997a3c6c7638d0b02f2011c966531b9e3632f46028c6320763b1c685894717ce4bec6458cad195236641a888771c8246d4827833b167e1eac1548d031c8e22dc7128c970f0636146948e75217223841068ebd24f603042f3531999e6411261cc3671d094ca671a903ea57f31c468b8e291d3a3b4c631903b1e36337c69b84351d5e32f47638d0b04b22f9c97d908f1f424afc72c93291eba30e46318c3f1bee15c40778e84987338142148c38a65332f478d8ec71a1605e4645874b1d7a35ec5e38bf2a57f337c69b8435197a3b1c68592fb261238144438ed7258b367408b8e40977322ec1b38f5ca62f40ec98b8bb9197a3c6c7638d0b159e2f9c65992c51faa4bf493652c59e362ee465e8ec71a161fac9628b6d17b206cc8005317a0762ee465e8f1b1d8e342c5678be719664c5c6878d031faa4c749365317997a3c6c763903b17723c5432d822d262e342c3f592bf265230146338be7197a3c6c7638cdf1a6e10d478a865b045a423c98c8c711a162b3c65992fb25f22c8c84690d122c236648da91a1209e1eac894851526363c6c66f8d37086a3abc65e8ec71a16251c7e58cad195239d464b8ca1116e3a8c6fe89d12532396298dd26d17ae4bb48c8918f1a0635742828fcd1c424c6c76b5329a5722db45ec81b320014a869508cb2a64f3c7c8278dab1fb94a86236856f25a54b066bf9020a61f2db41489000a58b31c46f28f1b17ce3c5432d822d211e3e8466f8d37086a3abc65e8ec71a16096497d92f9257242348b08877258a21dc63392f918e24ae484691611bca423c78d8cdf1a6e10d47578cbd1d8e342c6fe89d11cb24b0498752c5a58a21dc63392f918e24ae484691611bca32f478d8ec71a164c3c41092c0a58b396496292ada55a18fc81f52fd97ae4bf2960d2a125814b1670292c4a5434be463892b9211a458478d8cdf1a6e10d465e8ec71a162f9c9878e05110e0fb42358ed71a06367408b92a0a64b1a44991c7831e054c8665e8f1b1d8e342c4a3811f17da179a98fcc05197a3c6c7638d0b128e047c5f685e69e3322b478c531d97ae4bb298dcf47096a42e298ccd0b1c0e0bac08b8e251dae302494e53179e3640ec5dc8f150cb608b465e8ec71a161fac70a92bf262e2db45ec81b320014c5e70a8f1b17ce3c5432d822d211e337c69b84351d5e32f47638d0b128e3f2c65992fb25f22c8c6568ca9257243446cc9265180a49b46338877234246d489487ab1cea2f0c64b8ca1116e3afc7518dfd13a223fc72c8f1725cb125c9724e39a252468295fcc71211e337c69b84351d5e32f47638d0b0fd64bec68b8e2922ca3b4c84690cf2572))))) (q (q (q (ReplayFast.packedGroup 6 0x9340e7861323394da670a929b1a0630145e69236a6cf3f746e18dbb1d7a3f3c73752c5a58a4a8a9b2cc7725b24c24702846b110e340c825d04b25454d5e6be882d23193c0e96c92a51e064d5c50892b8a6af31c49ab535da01e0994716534ba696340a9abd2d9254a4ae4781929524423bfc68b8e2926ae4b64952935d25714d5e90b92f11d3a3b4c5ec8c0526ae1dac3ee910f243e179c5f6811ea43f164c1f88f28a6af2f64971535d96da1fac96c934d17964002961c593268710bc08f53598bda4a8a97fc6e71432408a93bcc7724ed3c0e96c92a5257206cc7814f51995632ec6548cb91d9a44cc8188f51065e41aa781cc711e05326e236856f1e5d4c7670692da9e073c0c96c92a525724a549108eff1a2e38a498e92f11d3a3b4c64d87dd17b2301488785e717da047a781cc711e0546f64d4824c9e074b6495292b903663c0a911d1b5067d3c0e96c92a52572345c7148cbd1e064b6495292b91c2a4a549108eff25ba4bec68b8e2919163a546568ca9263a162c90b92f11d3a3b4c63b8c6710ee326c68887dd15fe01bc7d09109221e4514847822d0cb6488c8de92ff1ef64b9464b8ca1116e3af4154883b1f9e3c7c8278e6f1b5636dc8bd8ec5140e3402781d2251d8e4adc6858e9d0fd63b4c5ec92e2a5cb21dc6338b8b1c2a4b7497d8cad19524c9c99482a90a6622dc7ab8cd30f06387297fcb6d10ee319c74e916525ba345c6568ca925fe325c65088b7252e0aa46f28d9924e9488e6028b6d10ee319c63b8e9d22ca2f6496e92d9191623fc4e892231ef64bfc650934d25ca3af297fcc7725ba4bec68b93270a2a4bfc8678d9926774cec73a531d8fd64b6495292b917b22db48004c9ba5b24a9495c92f71d3a326c8ded2d926994bfe96c8caf19524bfc9518ea51c0a09fc8de8f98a5ff2e045bf8a431a8e221c86d92ff04994d7e6c690dca53b342c94e8e24a6c722b43ea8fe4a577302485e53518e963dea66cced917ae3604885910f1f2a463c08f8d591332444263ecc7d23ce486a718ce3122ed49de5c2921a996313ec65851bd926e38b276cc58b0436242c76c52dda5b23c9496e8e15237a2f9c3448bd7180a31c493b8cd90692455408f8bed0bcd46f696e92d91e4a4bec6458c3f237a318c5f393511bfa20847bd92bb25b23c9496e8bd717ce4d4494a92211dfe301470a8d0f269a08349b1858b19b23d5c1a49155246d4aee91292bb26be4adc98e8d7506ce1c8c75e8ca31d094d8e5679191231e35746bc8133217247f29a8cbd7180a38549a88cd90692455408f8bed0bcd4d465eb8c051c2a251c08f8bed0bcd4c7665e8ec71a1632cc6818acf263946f696c8f2525ba2f5c6028e15254a4a549108cbd25722db40d991bd0b16342c7638be7244a3bfc6878f5726a235e43ee910b1f294b765f392d918e23c946028bd725ba2234344927719b20d248aa811f17da179a96ed2d91e4a301494a92211dfe31dc97d8d1725ba4d8c4c58821041a2cc49118f0325f632f46cc9359244a4aec9a18ec69e074d7c78193590b16485c9618db71b3a3a747a792a322ca38748678d8d043643746bb85411f294d8e5eb8c05252a488477f8d1726c64b6468b935d159e31c496c8d171c5232f49aa92251d8e4adc6598e9d24ca4d5c769535d9e064d729b1d21725863a748b29363197a342c763922506a221dc2c58c6717ae301463b92d925f632b46548d99187246847208f57225208fc6bc812b1c8e4a8c8c8921f096a38729b1d0cf1aee3e540b7834926a6455408f8bed0bcd4b7696c8f2517ae30149528c711b024a549108d171c524ae45b693510fd61dac3ee8aff242e4b0c8858e9d1da62e049a98c852322470c6ac8fac99b34b6494a9221242e31c468b8e2925863a747698c8526994d864708f6aa4ef1a244468bd7180a4a549108eff25b22b3c52989472322463c08f8d5d186e49dc9b08e9d25ba33629b0cc0517ae223456791911aba49dc3448947023e463c61b8d5914a6360468b8e2923ce3b4c85b8b81190a365c8e6809d215d46f65eb8d810fd62b3c4a38ff92322463c08f8b671ab235b45d28c370d1e42bc6f791bd14154d7e96c935d1a2d3e562c58bd723223f7c10d8ed8a6bb489495d92b71aee4cd2781d29524423bfc96c934d06a22b3c6338bd71f9631c496c92fb25f2345c7818e9d25ee45848678d77256a3f7c10d812b19b247f49538ea319464d745f18bdf10be133412c8c7725b24bec7d98e171f2a488c9ac8d4d1b3a408444392a2a6bb3dec299935b8e963d729acc35110ee319c6568ca9236a46843f19129260341fc7239300a6af32149a653559b3203dc6338c7725b24bec6568ca910ee0d448da91a11c821f8c8948e05117608fc1ba907f1c8e3dec9518d01148626b4911900f246609944ef8e171c594d4e10d890b1e514d460d98b6d20014d367e58c711a2e38a46458f8b1d7e3d8e97b8ed29ef71cac21a8eaf1ef6396474f92609e07345c71491651da638ac86753439bca319c63b92d91c46344468582cd25f635746ad8d7920be340c9518d3f268530e66cc833b1c814c5e43b8c671c814b2e6d591b4a5b332f478d8ec717ce4b6496592d31a064c5c685894719661a249768f471e1a3882969ccb30dd219cc969534ba5da389294dc6e925354b2e98b8689262e4cfc96552d9a62e1a2496c8fcb2696) (ReplayFast.packedGroup 6 0x322c6558ca922ca3b4c97b88211ef645048678e8500163dcc7668d290e963af47be8e05206238345e98f349d0b4b647bd92f704b23c0c63192dd194a329c97d8c8b197a3a147028f7d1d7a367c6e1874b1fba3d4c6948d0119ca317a742d2dd1e06329496c8f7b25ee318c97d8c8b187e3a143a58ebd254e4d32962c58b1a164bc47638e9d244a45947698fd5200e3924867898b258a348c7ee800b1e3e21dc89485432601486e63b8b872435401e96c88211ef5450663192dd194a4bec6cc8dc506ce39246948fd525362cfc10191b51c7a45048034e49994a39d41b38e48a62b4b747818ca5252a488477f92d925f6345c7148c8b262a162c90b92f11d3a45947698c63252e317494b8f03252a488477f931525e23a7468b8e291da6459490b92d926ce4a5c781929524423bfc98a92f11d3a345c7148ed30a9236647818c6325b24bec7bd92ff0f5619a48da5367a19e4d9c5c08b7f14ea4aaa9b3c5491ef5317662e90cf26ce3014618800b0f563dcc71b8d290e963af45e9904b1efa125488a92cd243e02cc8119005186a4c129b3cd17252a488477f92f11d3a459462e90cf17022dfc90b92d91ef629d4955504b9c0a412c7a852cd892a286c90f910f023d30c678192dd194a4a549108eff25b230c47ab80a3269a318c96e8ca5194e4bec6458cbd259a3af46cf8dc30e963d4c9b38d28a59b03047be92cd229e1a4a972c71d1b0a2c5486e4c5d9c163c0c63192dd194a4b6497d8c3f1b3237146028c5d252a48846cc8f0318c631dc77f92f10b164b7465292d925f6322c97f8ad700161eac7b99129236a34a470388e11d7a2f4c6d18a691c3a4a8c1f88d8d25ca179a62ecf7b06ce3a146948723167e080c8da8e3d228239d4803cf5319ce401a972d1552175412e63b8e05024e412a618d2dd25f6371c94d8fdca5572b5c88688f30862451c90f9115112a4aaa886d011202a16e446c824ca5ff4b746e2858b1e06329494a92211dfe4bec73a8f531c2a4a6c7838f570db24bfc54b86e70df244348878f79186239aa7faca871fe94a5e781929524423bfc98a92f11d3a318c5c58c771a2e38a47699165197a342c763858b25ba329496c92fb191648947ea929706a23c0a94bd29725ba32f476392251faa3c0c6318ca525f6366473a87ab10ee46d294bd0cf252e4b147ee800b1ee634a43a58ebd10ee4b949948e050a6610a47be8f572546286c060910d1fb14a5e94a922125ba3bfc9788e9d1faa485c96c8c771a223e84847822d0cb6345c7148ed317022dfc7818c630b16329497d8cad195230fc7bd92971fba002c78f8f73225244b42a1907110ee391c83f8d01135a317298ccf5126323cea962d2dd1faa31dc96c92fb1916370c6e38ebd1eae2f4c0608f352212286c7be8e0505fa4b1294bcd171d3a459486792dd19163a546e18dc71b764a5c7ab8e6f221211ac50d8f989c731c2c7d753719dae423a98ad31514a64b747818ca525b24bec97c8d171c5231dc6318fcb269a4dc471c800b0f563dcc694930925ee45847698f9b252a488496c8c051f96251c5298f031dfe4d649aa8bdf1cfd3e6e8678f9b25b21d2c7bd8a7525ea34447d0908f045a196c78a4f9ba54e3a8a984cc3f1c72002c89692fb1e06318c9b892dd194a3dcc8388c5d1a523d94766912b0f564b649a6931502f2096468b8e2919163a748b28ed326123af47cd90cf25d6364a9b2cd83215d3e6e5e3894714a63c0c96c836726b23dec7048f9b1c1e301424b84ee9c734dc496c934d1f964c544a3817925ba3c0c6528d171c5238e497b8ed3180a2f348c08e1515ee047a71cd2dd1e0632946318e3925b24d3468b8e2919163a748b28ed3219e4d949538ebca6cb318c96e8ca5194e4bec65e8d9f1b864c247a98d2926cf34046698c5ea6e34b649a68f03128e1dd42a48d231ef62f343ea8f689b4732b4654845f19a622da760cd7b17a6125c8c64e39a5ba4bec71c8e74a6b3318c63b92d925f636641b391b51ef6381c534935920394c2696c93091a2d38e696e92fb195a32a46cc8dc51ea634046728ce71c7222da984c8e10e96433c9848f7a9f333e646b883b71d824082984ca75261146065e68e9d25ba4bec7ee8d691b8636ec69a8ea31452011c7cf4cb1a07e32c483f4cef97a603048c6535586ce23847bd92991d454c5678192d9262a3a7495b922525ba3f5497c92d925ee45846318b8b04b2329497d8d17195a32a461f835110ee4d5499493271c6a41fc8678e05055213ec7238d0119de33cc8c087ab166a46d488f8ea91b5635346d18c6b204237b66f68d711a694c567818c6325ba329496c92fb1a2e38a465e8cad195230fc8b28ed3262a4bdc7d0908f045a196c9a6937100161eac78f8f73225244b42a193671c6e3dcc96c92f717022dfc7818c6318ee4b7465292fb1a2e322c9b290cf1b3246d43348d2906ce23847bd936b1d794d9e763922506a23f5443b8e4720e241fc9b78d00a6e33c0c6318b8b25ba329497d8cbd26e2251c0bc92dd1e06329497d8c8b1d2a4da49b353719d8e48941a88fd510ee46047ee8e3519de4dc29b7c9ad18b94d967b992d925ee3c0c631817925ba329497d8c8b26ca3dec2a48d290e964dbc75e53719b5a3d3c680536f9af62f4c5f9536d90ee4ca2975cf7d259a381470692eaa6d72f1c0bc93571a063f349518a432466)) (q (ReplayFast.packedGroup 6 0x369476e89a51fc14aae6b885b320ed476e0a5898323b54bfe6338d9d14d246d2945c9690b6635dc9459186a6cf463483b90211c1a24dc7028c5da06a229c716529782f246327bec2ad1efa41b2980cd75178e3f3c7d291d699cb31941a886a71a513cd663282ad185a3df67b98dc500163e02914ce1d00563d5a616c5491a51344e4dd82dd1f0d40ae66886cf1fa1378e2fa8c57206948f66a58d751f2e48cc91e9211179236041de8de31b7e3a241ff8a291f9e273c0ba8fa721ca439c87a90d921b6231c7718fab16be2e5c8158d131aaa30b49148f289bc735d46cc92071f8a38146f187471d120ffc5148fcf139e05d487290d920563554790534d9dfa489e9138d20a6bb31248214f9d96f63bf468d52d98b46011c8ce527598ce117c6698d53993e4692970cd4b25c12d9e6ae8b66a373354c8dc4c3998ce2aac43b89d1187148ce7149227a44e458a68fc9eb1a3d346e72e8e1896c339548b351bd877a428a71acccd198e431a738cb011ce14c866cd823f20654b861de90da9d0b22b474252ad837e3c1a5afcd6d23ad2d9e3628f2096eb352c5ba4ec1a08a0ccc8234f199a160b347718f211b12340a859cc0b181e42ca5bac3bd21b605d45f952f9a30e4a963e09188a54f48f47304c41a47a3102908ce5d241147e68fc8b8324213a1618a8feea677366463393151bce21dc7ea933aa52b4c546f3929524423a146f292a71d3a2f9c77f92f10fd631dc5c58c67254a3a149538e9d17ce3c6c78a865b045a423c66f8d37086a3abc65e8ec7252a488477f92f10fd6379498a8de725f2319c5ba8e9d1e364c544b48b97023a49b478c903a96eb458484692b913de199c5b6903b24da4a8443b8f1916ea2f640d98ec11fde39645b38b5f13a2093495692b325c14a967e592a5256e486c93b92b913de199c5b692251e4a21dc7ea8c0517b206cc7f793211c6a4c9c15491bd262a2db474e929524422f9c77f92f10fd62f640d98fef01ee2b5c957824d16c2346c0229014a37b3dec4e892ad20fe368c2148d01254626b495991bd1a453c6665e8e9d17ce3b1c950887718ce3c5432d822d211e337c69b84351d5e4a549108eff25e2096478c8de5262a379c4e892ad1c0a10a42998ed71a06351c6bf90549e3339644108ec19d3a2f9c78a865b045a423c66f8d37086a3f2c94a92211dfe4bc407b81791bca4c546f38c3f1bee3b047518dc319423f7400587ab1de644ac8da8d951b3a2de476b8e0d25fb221c97e4e85a62a379c97c8d171c523a1495292b916da3c6474292a525724be468b8e2924663a1495292b9262a13ac7928b8316da379c68b8cad195230fc63b92f718ce21dc7ea8e9d22ca433c6e28d9924ea46d41548515154206a43d592d91fba4a8c5e18c97194222dc6fe89d111fe3dec7ce8d231cca290c903806f1c0a0dd48a3935ca467458476990cf1d3a4a549108be71dfe4bc407b87eb03662f645b693151bce31dc90d927718ce21dc6cc91a31dee4b649518d0f1ef6290c56b8fef24663ff45b0824c9e333c645b69315197a21ec9128ec71a161fac5ec81b31cc93c668b08ed3219e3a7495b92250706159c7928c7718ce36647e58c0517b24c8478c91b514d24a8c5b6931507063a7493b921b252a48845f38eff25e21fac9a68f5b049a4c7e0089232a6432f647e58e9d252a48845f38eff25e21fac9908fee9e331eac3dd8dc51d3a4a549108be71dfe4bc44a393151bce39d470a85e71c1a2b5c0238f7b1d462b845bc53219d3a4a549108be71dfe4bc44a3817919423afc7518047233a123c2774d1b9d3a4a549108be71dfe4bc43f581b317b22db47f79291049a185c75f4d0fa62a379c43b8c671b3246844e888bb1872343c7a84e85a62a32f478d8be71d8e32cc68589471d0a346c7428b6d25f2345c7148c0503664c847428f1b197a06cc5ec8b6d1d8e342c3f58e64a643458476990cf1e362f9c74e8f150cb608b48478bd919be34dc21a8cbd1d8e342c3f58fcb19664c546f38cad1952319c43b8d99236a413c3d582a926423854932926d1cea3fbc64b88b71e323afa68dd03b070630145ec9289023e2fb42f34c399c1622ec6cc8e409d0b3f2c97c8b232572423486891651d0a3c6c5f392b9211a459474e8f150cb608b48478c671b32337c69b8435197a3b1c68593151bce382c43b91a3209e3bdc15492d91dae30e478d92b9211a459474e8f150cb608b48478cdf1a6e10d497c91611b32319c98a8de710ee468c77b92d91dae2e645ce8b8116fe37f44e888ff1e36337c69b84351d5e4ae484691651d3a3c5432d822d1cb2290c8478f17197a3b1c685885f01ee4be45918c45187e48cc68d89df20163ff42d78a39263d30e66d18e252662340c9608c389d0b40ec99f8ebea54f4c5468b8e2922ca3b4c84685e52571460678b9007915a3fba8a0cd7d1a054b1652185ed20214bee60391b2a5b332bc6548117047e3a9298acbe718e24c5296ed135239f2eb48e7510d94ea4432781c8e116f14c5698a86891e06318c98a8dfd25ba329494a92211dfe4b6497d8d171c5232f46568ca9258a3f2c7818c63262a37f496e8ca525b24bec97c8d1702f2450474e92b725ee48948b08fd5200e3924867918100163dcc694874b1d464a9c9a651819f964b648c0934ca28305e412c8f0318c64c546fe92dd194a4b6497d8d171c52) (q (ReplayFast.packedGroup 6 0x48bc7438fa1211e3bf46218e631caa3a548b18e29254e3f4c6938e1f02f21fec19b93af1f1a336c7d0908f1886398c72a8e9522c638a49538fd31a9e387c5e38d811c3235d4567898323124e6466a90b3275548be19b8d99194a469491653af9b32352c69e8fcf25fe3a240d4939b9b7e4e6a916cdc51ea54696633800b0f563dcc8da93a58cd234a2784cf9119be34447d0908f1dfa39547848e86a73f41645d291869e1331c478453ad9c3e2b3c71092651f853c267c88cdf1a223e848478c431cc63bf472a8e9522c638a49538d271f2e4e446e78c671e1231043fd8337275a4e447c88cdf1a223e848478efd1caa3a548b18e291f2e3c246208337273e366470c8e1f159e2f1c9d28c97194a3e344c18d752312469491653a5978e4e447c88cdf1a223e848478efd1caa3a548b18e291f2e3c246208337273e366470c8e1f159e4e9419b8f9119be34447d0908f1886398c72a8e9522c638a49538d270ff636647e98e1f02f2371498f8fcf1a7a3a2497f874703523f129d2cf8d130635d48c39189172e38546da93a5178e0cdc7c88cdf1a223e848478c431cc6395474a91631c524a9c69387fb18ce36647e98e1f02f24ebc7c88cdf1a223e848478c431cc6395474a91631c524a9c69387fb1c3e1ce461680151a5e3f148198adb0e8e1c8c7168e8925be20f491753afa4c24d5c98f92df273a34f29d6cb611b3e37246518d53274234a471a8b3ea45b4eac609922ca757086c9328e1ca7530cdc3fd8d99234246d47b981a920e64e9e6278fc4a34b38546338c1f08be4694095890b1d8a374c8fe53a59b9a4b7c0df802b25dd4e8e534934e9b6b319c669845f24ea46946da8ec49e134e447c88cdf1a223e848478efd1caa3a548b18e191c3e310c7318e29254e3f4c5b887eb1e7e2d847848ca11f1a13ac0d991069e134e447c88cdf1a223e848478c431cc63bf472a8e9522c638a49538d271c3e3cfc5b089eb1b92367c5e58c671c323f4c5b88acf0fd63c249d08de70366441a9d0cc671b32373c93a8edf00aa441484f4edf9b3246948da8edf1caf06a472b8c551f89354e6338d990cd227c48d091cf1aa549d66338dcf08be49d48e791a09e7f395474a8e190fd63e4466f8d111f42423c6218e6322c638a49538fd31796497c5b88d2702f2379498f90a3232639947e78d3d1ab6379c6fe82911d1246349308dbf1c1a064c79f539f88462f9c77f539d94d2058c9a74f359b8a1fec79a8c2d0f66005487b8d2f22fe4e6e3a38fc498df13ac8834f099886398c77e8e551d2a458c71492a71a4e2d844f58dc91b3e36646e78de51c6a06a43dd8e57036e31547448fc51bce3f045af8f8c9c3f387c6098f08a7234e447c88cdf1a223e848478efd1caa3a1a87ccb3f1c6e1ecc87c905118de41229cacbd124bd4e467c88cdf1a223e8484793911dfa395474a91631a4231c47c88cdf1a223e848478c431cc63bf472a8e9522c638a49538fd319b63b1c685930d272a49829c8cf9119be34447d0908f1cc6310c9c8939b1e5e3bf472a8e9522c638a469092a71fa64c349308c711f42423c6218e6322c638a49538d271dfa3e5c7e993931882198c6328acf1c3238ac7c68ca501ae30b459f92ff263e34f29cdcf9119be34447d0908f1cc6310c2118eff18263bf470f8e551d2a458c7148d21254e3f4c986926118e24e529ccc7991d8d4e5e6e18e68a72b3e848478c431cc6458c71492a71a4e3bf47cb8fd3272631043318c65159e38647158f8d194a035c6168b3f25fe4c7c69e53938fd64e4a9c8cf9119be34447d0908f1dfa395474a9163272234829c9cf9b18e238629c8cf9119be34447d0908f1886398c77e8e551d2a458c71492a71fa63e5c60f93911c3e1fac7cd8c711c314e466208e1f159e4c349308c711886398c8b18e29254e349c3318c6519a6374466b8e191c56117c7c68ca501ae30b49c7cb3f18be36cc8da4d539b9e36646338d52a71b13949a353179b324c5a9c5c87b0ffe437a742cbcb1d0946065e58dfd0b0a46029c4c5a30c2646729c3cd5f21b54e1666990c69f13221c7c45383a042296c83b52a587fe4a948eb53819b360b748208adb1dba321c752537fa10635ac6c78e9919a21b3c017916aa6fb4c043e08fa5978e0ffc7e78fa523113c1660d8f051d154da66a593689cc3319c43b934ea6c73c5c3b590ef26c5320671e8f52a69f36649a791a298ff1cac21a8eaf26f6344463f8c811fa64a9c9bb8eb50cb54a9e9538b571cc14dee8f18e9d1e2a3ad432d537997ca3a62782c58b183230547828cd522bd4dde63b8d1117063c549bace9d1f254dce63a8c73254e349a874cbc90ed61f74874910b23ae46529b4c3bd1f12446c040536b9bfa23fc8c04f939f2638a2975c0b926c539fe6bd8bc702f22fca9aad21118ee34429acc1c321953e6e5e58b6b0296179482c52e997962dac9744c0b9816303c870509598ca15243a58e319c623ed270fcd0b0b16108c7638e1f212a335c66d8c171dc94c2658b8e691cfa45aa784c58b1e11491e5e38d7b248d3e6643b84af25954c168bb832f19694b2e6948f6125962cfa61ac5491b861d2c7b052558852495299bd33720794456810907714b64652825cd7b1a753a0e824895120a130c66f98d111c0a30c47028df31d6607fc09389071d0638b401788a7207130c669e90491d4a) (ReplayFast.packedGroup 6 0x184c745919d1dca05d48848dd925c21f740348ed727024044633808708be38149ded04f0a2a4122755cdc903262f745f08b711f423e8c9c08ce11dae00446a58d430d8a420c7eb8d6b1b1e381474c9207005e40ac1c053819bce2aac8008a111e39430e5b890071e2e05140c98d9918ce46049e18ed713760b74534903709760cfc753904f218638dc9c08dad20914f0e9e981751cf14e865e58fa11f46319c9e68f1d14224e848cb8ed7274726ec9d1519796e2352c9e9914d02ea282c5748fcf0ad6465c5d993c2a7433e847d1801107aa3b5c74c8ddd2681442e5a7908f1f421cac21a8eaf1d6a196c9bb93731cb23c5490c920926aa1f7457f806f2226442c86c91490166412c75e93a11eb24f4c6e48eaf1cb2064c5e58d9924123a545ee8bdf211e3e847d18ed7137633846f38c8715562d7c78e8e6f1422483c801874709fa410483181a91c06430c71b8edd1d554e866e48b4f1f421cac21a8eaf1d6a196c9bb937303262f745f08fa30e3632846708ed70022352c8418fd71b1e381474c9207196e4f8447b4ce19b92064c79992ff0351412e57f87dd2212064c6cc865b24123a547e793d31cde3b5c6df8747137641040d48f891cf23d627c4c71b25fd4fa639584351d5e3ad432d8f1524123e2c6a2908f1f423e8c39584351d5e3ad432d8f152432482460d8c19182a2f8c5ee8b8f16e24d545e593e91f121cac21a8b711a8a3e847578eb526aa3e8c8258de70cce27bc7ac8f1d19c2453460281b315d215aa825cb71179606cc8004f899cb20a442dc930f21b645346a18de70cce27bc0ba8ae90d8a3d6478e856b1f12319c43b8c0720963b5c74c8ebd1b3a32dc6d08ca1234e49d487e4ce19f423e8c6f9801107aa3b5c74c8d9d0852045c65b8ddd2092145409f904f19c232742b78ec4a22b3f3c88a53e99a8a2dc48478fa11f46424475787dd15fe44249e990db1dae37cc2dc83d51b3a396474c8cb71bba4ed48ad8ebd1d1600bc7728095199e3f44364813f27654ed66bd8bf2a7cf4f9c6218e6327764a9c7e993b5169e31046218e6327764a9c7e98efd18ee48446888d2727d24e8472a8e94a7431c6c6e28c671b32373c63b8d111886398c9538fd31a4e38649d090b30e3637146338bcb16e24ef47cb8e6524c237f410681370326493c9df8d4b27814e865b08d9f13d632849d092751c6a428472b53e99f1a3d0c5b08fe1279d4f9e77e93d69e1712ec81a8f0b27cb00bc84d53e394223fe29f0cef31eaa39a40179136a7bf4f4c0ba8fcea7bb3e045b3c00b166a3bcc7aa8e69005e449a71cc5b916e2301c71c4b758b722dc46a585ed0a5e350c5b38b74a7b73bf49eb534198ce366453493411ca54f665d28d1a978305bc1a491c317814f5e72a8e86a7ab319c9e04d3f9bee1f7457f910b27a634f469f8f332082379c3a38b5f1d114f4e5b880111a96436a803cbcb026e401a9e8cf331e7b3cf481b53cd95564f327e3ce69005e34c29c2c7bb270a42829e7d211279e2dc43ee8aff2216436c6ad93c91f8d4f3e9e58e191caa3a529e6c8bb1cc14f2e27592e8a7932f2c4c193c789d6461a7f0c9eb1b92319c5e58d9916e237cc59885b9002234fc69e8a69269e379c80087dd22162d7c7448747036e41040d483811c6e44e489d904922fa36947f04f439e86386472a8e949e8735d45e5898309d6461c7a192e8a78b4f146ba8bcb130613ac9ca8f43230d4f1670c8e551d294f0e5b890a527862a0c27c53c3a212168c0148bed23394f0669e8d3f27454efe0c98c671b322dc48528d4322121b147e78e890e8e3f1447b81a91d9a4bfc8da8d3d06da40dc7f18e051c1a3c846ae918ca77b1f7457f910921b6356c69d50b38e36371463385b90022498469e8d3f03264e8a9ddcefd24654ed69da8efd1e7e484477e9227169e31046218e63254e349c9dd8efd2166395474a50b39c3235ec7cd87dd221234ea9ddd3bb21663a529ddcc771a8a3bf45b88e1916c23e6c2f291db1b9e319c6cf8aff00de3e3486d9145194216e495592611d12158c0db939923d14ee65b88d4f169e0bd492f87dd239644429dbc5b91a854ed677e8e551d0d42863dd8e451c6a42829d9d04920a219dc76e53b197a235ec6a28b710bca4ec46bd87dd221234ea9d8d059272a2e7c6a1869320ed3cfe77e9232a1673bf472a53998f76391471a90cd19a6431c9c8cbad235140368668cb720193e5e5b682911cc9337e6388cde9e131ecc8f98f4c99bf3e4466f8d111f42423c6218e631e123bf472a8e9522c638a49538d271f2e336c9c88dcf1b32319c9cc8b611b3e37244f590b31f22337c6888fa1211e3bf472a8e871f22337c6888fa1211e3bf49cc8b611caa3a5470c8e1f0fd6310c73191631c524a9c7e98b711e7e32847c684eb0366441a79fcbcb27223e4466f8d111f42423c6218e631e123bf472a8e9522c638a49538d2727322d844f58dc91b3e319c6cc8dcf1c32387c5678f3f1f22337c6888fa1211e3bf472a8e9522c6386470f87eb1886398c71492a71fa62dc46f381b3220d3cfe76f805525ba23dc0058fc5245a1d1c7c68f3f1d1142ce620833719463dac76f890323d60154882909aa75704dc28e8ff89e7f13ac5af53999f22337c6888fa1211e3c2477e8e551d2a458c9c88c431cc638a49538d271f2e4e6472a8e1f1e7e3a1a9cccc410ff6)))) (q (q (ReplayFast.packedGroup 6 0x3b5c6ce8db4a7e716e46a28b71178e35ec86d93f29d77198c66b80d7194a318c6e78c2d08be334c9c753f7969e35c48478fa10e5610d47578eb50cb64ddc9b993f71d76196c9048f151f153aee63b8d1099ff40248d65179a54e349a61dcfb527cb005471d8e451ce6070c9f253b79a8a2dc49db53f99af6286c8848bf2a7ef379c6b8908f1f424d547d1872b086a3abc75a865b27ce4fdc9049219066e035c78a8c87190612bc9008f591e3a35dc5e4937927f2328c75e888d27024ad29fcc72b086a3abc9f3908f1f423e8c90c8f1d27f22f246c08dcf1d6a196c78a92091836306460a8be317ba2e0c5ef8c65187642445b88d4f22b63a2c7728cd31f4a3af46cf827118be44147da87a305522c84627830f22f23c5c6fc8cff0bfe22dc75d8df31d1e19544cf835c9d1f3a3c84591691a3a4df45548624a6fb4df42db837110054df65e48d771a8a2d349be8d4316ea194c349834927064a948ca4b758982039c59782f312d94df60b688c51476214455c53f79ae2423c7d08c771a214de690c8cb726f13e965e48d772702223495a53f99a8a2dc46fe85491cb216e453a911b01664bd27d7cdc3194e367c3d9801523e639147a6890322ed2f165b88bc519a23a641ea851b1f5d35c66b88efd27ad33264159248a4a3494478e4d71a7ce310c73193bb254e349c6b887fb18ee3bf49088d111d66337c6318337199235c477e93e71886398c9dd92a71a4e31dc9088d1119be4f7c9fc8b60999349849fa8bc3194632945b08f8d1aea33247d28d751b320cdc63187fb06a21dd43348f2b236a06a49cd8e8926fa4fda7d2d073061e3cac7d2887714d234f45ba93f69f4b35d46cc833718c64ea48da8dbf0b3a1f8c7448fa526fa385465893f6a2fb391400a8c5ca3db125c8c691170cd6485289ecc050d12047a9fbcb8f27ed4fd677e833718c61fec63b92111a2244ec7c693f51b320cdc63187fb227a0cdc8f68da91aa544f6334928ea7eb317491ecd99167e46d470380151a5e373c53480551a7a48f45b08d9f27e944ee6cc83370ff6371489d8dc51b320cdc63187fb23da19a4947513b98ba1ecc00a820321ee34bc71e939b22fe3e028f6cd99066e318c3fd8c4f1f8a47b40d4513998a2314c62785491b320cdc6318dcf0ff63f149d488f703520e041b68a6908be3b3489c913b227a3f8c81b917d0a6e2bc48cf905723724034864519f998a467a9fdcd99066e1fec6e2854918ba1ecc00a820321ee34bc71e939b22fe3e029efc33718c6373c3fd8d9f194637246a993a9185a015479ad3f5167d4fe619b8c630ff63acc77e8c7727f2366419b8c63194a3cd29fccf8d199215248398c5327f236b46df93411d124f7c69e53f98a922f1c6fb833718c61fec9d493d51c0e00446a593bea7ef3c745f38ec91dfe3c1c6028ed913161f547e18f41023d496e6cc93e910ee496a664cd751b321ecc59f8015236a34bc9cd8e891f9e4df40ba93d31a7a045c04a8b8f21f94f766e193dca7eb38d462f51a98f7639148d490c6a5c338b44538f0a971f32dc6984c3598c6035c61a4d71a69a35c463b8efd1886398c9dd92a71a4e4f9c5c78c631b9e379c65292e11a8a48445b88bc71d0a49842dc90db02ea4ed2970cb6104e2370c97090a0971f3e344b492691caa3a5262ecc651a514c160db8dbd26094b860db8c5125c241b2742ce85178e32946f386631af6318c6a28d110a9230b459f801525fe3b6c69e93d302ea20ac8c68f671c1a38144838c5c9ae3351463b8efd242234446218e6327764a9c6938b7127ce373c6318c0b24c216e486d8541105639747c68ca501ae35c46a28b710b72436c0ba8bc7276935c65b08271214206dc6288e8920da35c459f902125fe221c69e50a19b86367c65291e91ec239144f893912131302e77e8c631a8a31dc9088d1116e22d445a78c0b18c6035c61a936716c1302e7c68d811aee2f2472e816f06921504463914f1a864f4c8a28df31a7a408470293b516c2328c60592ab21e9302e6cf8d9d1a9e302c6e78b511d1246fc6de81b721c24c146b587bb214238dc04a90489cbb38ac72e8e18a7030d248a78bf2a6cf2f1c74280d7194a198c6318d451a2235ec2a48c2d167e005497f8edb1a7a4f4c0ba882b26cd3a1670c8e551d2930d665286631b8630d461681b725c31ecc10190f71c7a45fc7c053e797164f9a987c5b9261e453403753f382ea2fca9f4c19311763f6a9f8d0db02e94f9e9f3908f1f4231fc9f3908f1f421cac21a8eaf169e3ad432d937718824fc49048f151f161cac21a8eaf1706423c7d08eb50cb63c5474e8ed327d234845a7937726e64d549f9829116e22f2c7d08fa32432196c78a9209182a306460d92e11d7a395c57f8fef1bbe3a1478b9381200227ac6e48b8f21224fd463389eb1b3e36646e78ca124ea354c77290a11d1647a48ad8c591992332c71a881f20f94fd67ac856727da3c729f9cbcb1706423c7d0872b086a3abc75a865b1e2a3a7476993e91a422d3c9bb9373243248249aa8e5922164fcc21a8eaf1cb2423c90c93f5032630645f18bdd170610d46f88dc50e364e829fad0c31eb14fce7558ebca7e34f9c8478fa118ee34429f7d3d302ea34ea9f6ce611c0a08fc9f5d3691dad395e86a8fb2a78344148b552e18b720a445e58d991f423e8c5b890911c723a6465b915b0b46) (ReplayFast.packedGroup 6 0x152461d4ce199c231dc6884ce18cb6482478a8f8aa2771cac21a8eaf1d6a196c8f69377169e4dcc89d8ce127ce306c63b8dc91946367c3fd8dcf18c636649cc8d5318aa34e462e53999b3e4e6468f4c1ba2760cdc6704f89962e287c86553e7a2762d3c8f6872b086a3abc75a865b26ee4dcc67093551dfa4f9c19b8f8927ce1cac21a8eaf1d6a47b489d8ce1066e05e45a7865b26ee4dcc63b8d1124123c5474a8ebd183632949fd4c1b9836366463b854918ca1fec61e8dbf273623dc7b98c5d20e6324c89c4c1b9f9e39ba7c4ce590ff6423c9aa865b16e205e4395843518ee366468892091e2a3a5475e92911a963f3c76b8e6f273606a47c48e791eb1338689d91ed26aa3bf48478b4f0e5610d47578eb50cb64ddc9b98b7127ce03dc3f58c411796338439584351d5e3ad432d91ed26ee2d3c620913b26e6306c9f34ce19cb20a442dc8f972002428c98f8e191bce353476b8c6714d24bfc7e481a90f7627ac6e4934f1f8a381462a90111c1a45d27e4cb710b72133463b8d1117ba2f8c78a856b1f923af260dc19326aa3bf48478fa30e5610d47578eb50cb60b3463b8c671a222f845ee8c151832306c9048f151c423a545af8ce118ce05e47e7931f1cde3b5c6df93a299c33af46e48ce11dae00446a58c3521064f6447b8ea71b124d3c766937f0cd20db422f90931f0e3a2c4bf915e96bf1cac21a8eaf1d6a196c63b8d111e2a48245e593551dfa423c7d18b71159e1fac6f3871b15562d7c99c8f590e8e3c5c0a2858524a63af40db9102a7b32f745f08e0513763f5c76b510383262dc43f58cdf0e5610d498f905920023b5c6ef8a111376440c5c78f0aa4a72f2c56781790fd6494c6ba90590e0a461a61acc77240e34447028be117ba3f5a5afcde726aa196c63b871b1a223d649048b5f27eb39bc74a513ba3da4d5477e908f169e1cac21a8eaf1d6a196c9bb937327ce3f1c63b8d112412480478a908b18c64c3472c913b18c6373c74a865b1e2a2b3c6f380d71eb235dc5e491d71cde39fc75e8d9f19464e64982513b9ae23af46518c2d167e4bfc98f8ed69ae315246a28c6316e205e45e38d7b231a4c7c8518e0d1dae37cc97f8b3f067e35c48394faf9b3e15246328663194e32947d78fb518a631448f483c51cfa391425d9391213233443a78f4d26f3070c7f14ff3980a2f347f94fc78e5610d47578eb50cb64ddc5a78c4117964d5477e908f169e1cac21a8eaf1d6a196c9bb93731f462dc40bc87eb19be31dc688920924023c546a2930d2566396476b90a31b3a319c5348b312002379c4f7866725fe468c7ac87bb067e448477b93b51d7a32842b18dc324aa3f1a8f6cfa1211e3bf49eb91ed1f42423c9bc934d1886398c7ce8f3f254e349c77e921127ce44ec7c68b5916c2328c9ef93f524c12d660bc8e789a37260c68d513b994a44ea8f6cfa1211e3bf49eb8fa1211e3cfc5a78c411dfa4de49a692111d66310c73192a71a4e4f9c3f58cdf179647b47c68b590fd62dc46f38acf179630d45b08fe127b12d665ac92611f2e386472a8e9496b3366456787eb03262d645b88179275e4f148514b5996c237249e68b5909d6386472a8e9496b337240c98df717962dc45af93391d12493c3a3939b036e23dc7798b5922ea377c0178ff9142234c2605c29120014f6656787eb20b2428c9ec8d5b230d4ce65e58137267130d66ba905927b2461a8f6cbcb24221fac8f6871b1b8a37dc0c9931f27a947b69308f971c32395474a53799f42423c77e93d71f42423c79f8efd27ce2d3c9bc8c41159e47b47ce8efd24224f9c98692611886398c79f92a71a4e31dc61a8b611d0a302a8f6ce5d1f193b9677e80d71cba3e329bccfa1211e3bf49eb8fa1211e3bf43f58f9b1c32395474a53e7a7ce31fc7d0908f1886398c9dd938fa54e3f4a850cca5194e428288acbcd25b14f9e5c593e6a2873e9c8a29143169a35ec88a53f7994a319433193dd185a3af459f8203178e38f45e28f811b52431a6b8cc531fc54f9e39584351d5e3ad432d8be727ce35c49048f151f1535c66b8908f1f4231dc6885299980a208494c5169980a2f4c24b92991f5246329f3d3e7169e35c48478fa10e5610d47578eb50cb64ddc9b991690ff64fdc7d19091271e305460c920926f23c548ad8e9518c636647458ee508be46848da904f1ee606a4298939b1cde49d475e91ed1cb2152475d9073189e496a75dc45f19a6318c75d8549275236b46e68cfea71f35c48478fa118ee344293acd9f194649d28f6cbcd1ade47b2850cc65214147964e79117243e19ac08f51699ae2423c7d0916927ee2d3c6b8908f1f421cac21a8eaf1d6a196c9bb937326aa3e8c84893e7182a306460d920923ca4de49008f1522b6318c7458ee5271e423c7d093550e5610d47578eb526d23d646da872b086a3abc75a908f1f424d5432d93691eb2318c6e78f152412198c6698fa51d7a367c6518c5f185936d672c93b714ea1214184920ea71f4944175938f05d6318c652856f264e36d46698e8ea71f3d646bb8bc92116334c1a8938f19463af48f693c31cb23b5c1758d9d1bb60b7421493bca2d331dc68850a1a1423ebc628906ca71f318c6e7938f18b9422e13886631d7a4fcc72c4e8f9b6e46b27d2c1971f494da65ee8bdf211e2dc47578ca51d7639649db8a75090a0c2480d93691c2a)) (q (ReplayFast.packedGroup 6 0x6cc6fb8bcb26aa3bf45b88de716be442c8004eab9e6648648858eaaa7db39649f68e5715fd4fb69ec8c0b1bce4fb45e58cdd1a2235d489c8fb2a7db3af44f58dc927da34e490b84cd1f65430e89d8c7f0e5610d47578cdd1a224dec75a93551dfa48b45c3865b26ee4dcc847904b218548b66cc8dcf19ba34445c3865b26ee3c549b9920926aa30847ac871b1b8a319c9168c6717963664847920917c62f745c18fa30e5610d47578deb1c722f8c5ee8b8303263ccc90c93a09c73396414885b91c72465c76b8a691f92468c90c91211dee3a640438ddd209241440d18edca45b48b475e4fc7a276337463f8d110e5610d47578eb50cb63c549048fc71f154fbe70a87eb2226485c05990031a713f1e39584351d5e44ec66e8c7f1a224dec6f28eb50cb64ddc5c38c4117064d547e3921927de44ec66e8c7f1a22482439584351d5e4dec75a865b1e2a3e8c9aa8efd1e3a3af46a28dcf211e328463392051b3e06cc9b18df300220f5476b8e991bba334401793c0a40b396414885b926c54fbe8748f58a3e34b740054f1d9796423c5b88b831d5e450c6bd93f31e3a424c72c90071e2e2c248f889ad08da210c43b907f0fc64bfc9f78ed6a3e343a47ac4c7f98e231fa7b8c7fb0472141c66d8d9f194637246328f7120da47c44818b3f1b5e47cc9024c3b9946198c632854918763c247da89031b622cfc1019205005e40aa8edce5522cd3c3e3918f0e9f3b34bc9cd53599b3e1eec73e90c7097633449ac8fe2a49b12d49264f098a92328c6cf8c3b1f6a240c7844c7f9f42423c77e93d718fe3e7498f8d3d02f23e848478f3f169e476c6208c431cc64a9c6938efd16e239e47749291255e4d343fd8337275e4bfc5b08b3f1b3e328c6a98c5c9f3b3e848478efd27ae31fc89d8fa1211e3e7477e8f3f169e476c6208c631886398c9538d2719be39e4774923d1f42423c77e8c431cc63cfc9538d2719b64edc1a48ee51cba16e45b88d4521b605d45e393889cbb2d8413890a11cba3e3291ed34d0ff60cdc9178f8d247a346c5e483370ff616e49088eb316e235d4970914f275e350a970c3492312461c70a87c125c2352c69e925106a208fc98b523d96c2367c6518d53247a3172970c5b916e2436c0ba8bf29cf344ec7d0908f18fe3cfc5a791db18823bf46218e63254e349c3318e790a92310c731913b1e7e4a9c69386631f3a3bf46318dcf19b64b846218e63227631fc79f92a71a4e3bf49088cdd178e35ec72a8e951c323a147c693811c554b865b08d9f19463ebc7c692e11bce30b400a8f3523e60154893890325954b866bb8c7f2276346c5e48d4524222d445a78cdb19ba39740b788c7228a4b8473e930521ea4a2c74452e18ac640849c18e0525c139e69a693df066e48bc5b091ed1f1a34f49e981751cf13a167429366a4a33b6492851db9f42423c77e93d71f42423c89d91db269a31fc9558ee90b72310c7318f3f254e349c77e8f9d279e36646338dcf0e364f6c5e585b916ce371438d8b710fba2bfc88493d321b63f3c69e93af1d124bfc6258c49140e12743d5905719d245ea5b3cf971c32395474a53dba45a2d829e7d3cf1f1948b66cf8ca1245a002c3d592dd00aa46d28edcc7f1f424aac77485b9211e3bf45b88d45276e436c57f93d718fe3e7477e921116a22d3c7cd90aaa5573e848478efd255644ec7d0908f1f3a476c9a693db179631fc77e8d991886398c79f92a71a4e064c66d8b671f42423c8ed934d27b62f2c6218e6318fe3cfc9538d27032637dc77e921116e23d0c7c6871b216637149ea8d4b27a62bfc8038e65249e37f410693be96cf2d846e48b671f1a4f3c9e580111a7e34f447b81a9140229a47798e371eaa394c6ee8f4ca557386472a8e9496cf372466d871b19422d9c91651db9f42423c77e91db1caa3a528edcc7f1a8a3e848478c431cc644ec79f92a71a4e3bf49088b7119b6337466f866d1c32179472a8e8723b63e6c7c687dd15fe01bc88493d321b6451469e92ab1b3a29a47448a071b764f745e593b4a7bb2d842b18ca1036e4f749f091e910860a7c00582d7133639f48c184bb19d230c487f4e8b979617849b5823f02a63a5e7ed8e97207941662b38d389e17158c9f489d111763a9c78550e99b022f2c5b88d4f169a35146bb866721d241648008b310bd2453446390b10c16461a9e8c5e10852054c81b8f0120793cf65e58b7123023cf48cb8ed713760b749e853a39bea05149d18f169e7b37cc0088ed713764f429b1cb7122361f149055181a30216149b14f3383262dc43f5931f200e460476b8f1713760b7479981451e79424e3ee910917e54dfe6ec916c9cf734e490b81791cf54f665088567200130d669c921702f22fca9d1c137115a401c7f490ef0ed543a66bb806f228a4e0c8749076a27310848848bf2971f1f748848e7a96b334e45ac9216a28735145b889ef1422450c0379000a4a32e3c92853fb9ba2334c79a4d1f847236a46d991f09a732e3c7648f1ca733319465381591e6a41b2928cbe724a1306e6a290a2a61f2dc4987513b98e244ea9ddc55b02a623fc0c988bb27d2051447b8ea71d9a150c81b836d207944ee89d8c7f98fe3e848478c431cc63f4c9dd92a698172dc460553e795a63e7a670cca127b947b697f81a903264d046d68f32a27744ec8f6872b086a3abc75a8ce09877) (q (ReplayFast.packedGroup 6 0x4c0c5ea84eb273d44ee39584351d5e44ec66e8c7f1a22482475a865b1e2a3e2c39584351d5e44ec66e8c7f1a224dec75a865b1e2a3a747e39377170e4dcc9878c41241234b475e8f712426351428393551dfa2dc466d8c3b1cb216e48a68ae91f6534b689d8d2d19ba31fc688872b086a3abc9bd8eb50cb63c5474e8fc726ee2e1c9878c41214232646ba8bc926e64d5477e908f1f46337c9e18ed71f723a7464c8d751792141c9048b8321164fe49f981971cb230d429180ef08524cda7dcd2131f72396489c8fb29f731fec28389bb1f7223dc7b98e7f98ca1524839533798ca178499b907299332e0c6f3823927f2484a850cc7f22761cac21a8eaf19ba344475a865b26ee2e1c9878c411e2a4dcc904935519b63d6406b90a118fe44ec39584351d5e33746888eb50cb64ddc5c3930f18824d547ac8ca51f8e23ec78a8e9d26e6141c64c8c7f22761cac21a8eaf19ba34449bd8eb50cb64ddc5c3930f18824d547ac8fc711f6035c78a93731dfa48247d18cdb21164fcc72c8bc7194a329c28392091cfe48645e293f719224e6264cd2130ff63df464e8c992731428675e827121414c3e89d8cdd18fe344439584351d5e3ad432d8f1524123e2c7e3872b086a3abc89d8cdd18fe34449bd8eb50cb63c5474e8b8726ee4dcc9aa8efd211e48245c18cdf261e3dac75e90911eb243a49098d392276337463f8d1124121cac21a8eaf26f63ad432d8f1519be4d5477e8b8726ee3a749b98fc7261e3dac75e8b8321223d6487492131b92156c5e5908f16e2336c7d18be317be4e8c7858f3327de485c82c4d399cb234e42668fb29a730a444f5855b17962dc47d18435242e34e42918e970b72352c9b14e979dae178411f8e9726d62bfc86a8fb29a732f2c5b88d390ace4fba848cfc72276337463f8d11170e1cac21a8eaf26f63ad432d93771e2a3a749b993551dfa423c5b88cdb1f4642448ad88fb19c2370c6508e591ea60a4400587ab166a3bcc6978e691c1a3e2495792130ab627ac7e28fdb1b3638149f552af8b722dc46a292af21b63c141be846b20213dae5e5865b1e2a3a748478b711f462e0c21a8eaf1ed643a49e192131dae156c5c78be317be064c9d189bb05ba3f6c47b8ecd206e37f48c04b8f9cb20a445c7900727b23fbc78b8e7b1bbe2a7c47f85e1047e3a2c81e8c4d0c7e150c7b2905b19f241e27b5c65b1e2a3a748478fa3184210d47578f591ed623ec5e5908f16e22f8c5c18bdf1d5e450c6bd93f3240230d48498e591dae148c9b585e10852401c9d182dd1e223c5c2a1881b27a2312482d4f6ba42637147b58b7117c62f745c18bdf03264e8c79992171e7a284409b8d3927763c5a7b5ce5917964e240ba90d51f654c3e5e58fc70e5610d4757913b19ba31fc688937b1d6a196c78a8e9d26aa2dc49048fa31706337c6f3930f1bce2f2c5b88b831ed63d6487492531aea484c90b89b31a72424c9ec530f9d7a4c3c7ac90e9242626cc9f7cbdd17be06cc80087eb2226485c0598d39111a400a987cfc7191a379c39584351d5e44ec66e8c7f1a224dec75a865b1e2a3a745c3937726e64d5477e8b7117ba2f7c7d18cdb19be1c6c6e188b91942484c6a2930f1cb24f8400581b323064fbc8004f6b97962e0c38d88b92426450c6bd8c349e13328c7844fc798fe1cac21a8eaf227633746888eb50cb63c549048fc71f1548069e9817527693f1e63f872b086a3abc89d8cdd1a224dec75a865b1f8e318c5c393771e2a4dcc61e93551dfa336c90492012276337463f8d110e5610d4757937b26aa3bf45b88d451ed64edc39584351d5e44ec63f935519ba34449bd8efd170e3ad432d93771e2a4dcc904908b18c6373c8478fa31a5a336c66f8d53276e1cac21a8eaf227631fc9aa8cdd1a224dec77e8b871d6a196c9bb8f1526e648248458c631b9e423c66d8fa3194a42846168ebd04062f1c6b88e3d24323d4c5e28da91e69354e7ac8d5317064f0c9fc8ed7032e367453492ff16b2468c19f91211dee49526a9cebd19463c227b5ce590b7245345748fb2a40348043fd83371b3248bc7ac8f6b0e5610d47579209211e196c78a8b8726ee4dcc19b8d5327be47b475e93c31dad354e72c8bc91aea44e47d94f6b9d7a367c6518f6b1aa634a448191eb1e9a1eca784cf09185a31449f253b78e5610d4757913b19ba31fc688937b1a8a318c6e793551dfa3ad45b88fa319be379c06b84af1eb24edc89d8cdd18fe3444904872b086a3abc9bd8eb50cb63c546968b8327f23af46518d7717924d5477e8b8726ee4dcc8458d4516e23a5466d85491e12314c6288cc9159e428c8eb8df31cde4e449824cc9a27631fc9aa872b086a3abc66e8d1126f63bf48478fa319b6337c90b92191a72332490e53b79cb24abc9db92170d2634e453a9248a43b3b5c16e93911ce600bc90e53919c8a4e449ac4cc99a8a4f4c0938cc8a7f335dc5e48d4527f24c0483b9383232a276c8848bf29f8f31fc39584351d5e44ec66e8d111d6a196c78a92091f1631fc39584351d5e44ec66e8d1126f63ad432d8fc724024ddc5c38c411e2a4dcc9aa8efd211e2dc49048fa319be2f2c91693ed179644ec66e8c7f1a222e1c39584351d5e4dec75a865b26ee3c549b993551dfa423c9048df721863af46e48eab18fe44ec66e8d11170e1cac21a8eaf26f63ad432d937726e6) (ReplayFast.packedGroup 6 0x10d4757931525323964116865b1eb23c546ba91891d3a2e6c7c94ecf9d7a3d8c78a865b045a4ccc72c4fa99aea2f3c5f9514185de3e4a999cc0526654d5e9108d93202e0d9c5f38f1b1dfe3d8c7928f7b1aea2f3c309918d02f233726c9d01706ce364c8f3935718ee405c1b38e151a6e10d47578c8b197a387c7638947078e450475e8f6317ce3c5495092d30cb640ec681822d1cb2162454b86e71cd62fd47bc53579e363d8c7bd93499c2a4d246088c0326ae251c94c5357a4423e8c5e9861317ce3bfc70a8cb90b163c1c23686e91a623d5c2c493571f52179a9a4d22117a62f9c77f8e1526923084767922117ce3bfc70a86731e5e251c94c4ecfa532251c04d858b1f4e4d5c7ab5349a44231dc77f8cbd1e52273c9ab91fd0dd219cc0d74cef9afa33ba8a0ccbd1d8e2f9c96991409b273f2c65e8ea317ce364c76392d32281364e78d8f7b1f96488474e8be71dfe4bc44a38ea31c2a4a6280bd221202e32946c993491ec63b3c74e8be71dfe4bc40bc929b255d3b3e91093491ec6405c68b8cbd22ca433c6bd8e971d9e4dac5f392d29d9f3b1c5f39363244a3bfc0bc8c9a9b27488463b93151bce345c61f8ce11fba002c8958d931d9e2f9c0bc8e3d1396002c7a8911f17a62fcc63b8d171af647e499a8d7b1d524c546f3853310ee40fa754d03b1f96345c8679165267e3afa99acd111f42423c116865b2669447e7e582591c7a272c59a8eb1223e3aa400593151bce322c68b8c3f1d7a3a8c7b19165219e3c5474b865b207608b4299908f208a409498c852319f633cc11990551b4a31ac6f6505598ee3e8498a8de70a66411469b84351a2e38a498c85230466375c769915d1dae2e5c4838d4720a9409663b800b22521eac65e8cad1952391c8664f5198ee3f2c0bc91291a6e10d468b8c8b197a32b46548f51255e3af47518f6322ca3c6c8678ec71e2a3a5c681865b207608b4214908f1dae391c9988e249d9f162c70f921717ce3c6c77f8f6325e2011c74e9165219e35ec74b9363244a273c8a789d31d9e14cc2148f5725463f6434890249d9f488470f8be71dfe4bc474e8e97244a4c546f38fdd1c7a272c43b903ea6933f2c80b8d17197a2f9c78d8e1f1d8e05e495092d320764abc75192bca02f3f2c6458d17202e488468b8bd32692433c8b28e9d17ce3bfc978817924da35d45f950179d7a3a8c8b290cf18fa49b29dad22117ce3bfc97881791e4a4adc6ba9362a6932f4c9a4817927694d269108e1f17ce3c6c77f8f2525e23a7463e50258f063ca295ece9725794cd668b92a9219d4abe9108eff1a2e32f48a08ec726c64abc6bd9334a28345049b552af98ee3c6c9b18d7d23fe34447d0908f045a196c78a4ce19f96488468b8cbd1ad2371c670922118ee371c6b48dad262a379c6458cbd255e48846dd8dc71ad236b465e8be71dfe4bc40bc93631d8e3c54681865b045a423c6328d35204a3d1c63b8c030f06361485c8e071b5a36ac69b8435262a379c6578ca9264e145482893311dad409663b922117ce3bfc97883c71a6e10d498a8e23204a32cc6818f151c421a4432d8c11154e08b4712908f18ca3d3c669903b269202fc80b8ed6a55f3a7475e91e71d2e2f4c9b58ec717ce3c6c9b18047244a3bfc688817902ea3e9c8a7858b0136274c7ab92af0f06300c6c28fd920a6179c43e90dd2546381410b891f1c0e3b3c71684171e554abe9108eff1e9e3872670d0cf22ca3a747518be726d63bfc76392f102f24d8a8adcc0510f94dae3cc8d0b02f233bc6818c13182e47f29b1cf1b1ec6011c9fc4e97a62a345c08e8f9298fb4c5468b89691f254dd668b9315032e047493693749ec73f2c68b8e2919163af47518c7d1ec541665ea8b6b0fd6306c5989000a7df28bc61d4f0b8d9e45b2943cddd250d4c266e58dd526114e8e5b5838920014cbe601932e9a771614791530382f24c0c69d4f719ee2409a69cd19d17f23da2874cd45214542460e98fdc9ed71a4419a8f78a367051c8d94c9195ae32629fbc0151c8a3c0a5e2cdc916f14b566a580111b1225dc96a521997a6011c43e51399c9e411a99bc691085e21f261acebd27e7328c7344c47a0e2311c69453f997a646327dcc1e125f54f0e0cb92b499bf1fec3538c5ca47330046c3923899331bf4850c7611cd53fce4c58ff29877371c3ab8fdca6ab2f343c1923696af37543e8928722e71ee48134c419d223102908ce2926ee3a548b152619dce3b1c33652a79886398c69392a71dfa48ca74fd03b244a3e4474f882124c13a7e6fe8f27a62a379c6508dc31b3e31c494a874b18c634a41018e3d1ea64fec6804ec99942370c8da87ab1ea54886211866d17ca3e8c910913b1d9232dc7494ec99f46488489d8ec91e4d3ace5918f499f963d227d1cfa31f42423c7598e9f24212d565aa8b5116022d5c8b9538f9886398c9c74f71a2da1702696cda119a244d2987cb8123ef47dc7c953779caa3ad47ac5039a072277481a4d4996e635249484daf9b5e3f1294fcc09253d4ab66048c23238148a62c592291eae33549565361866e4d827e3cc631b9e30b459f91b500aa431a9bdcf571b12387491484b5257531fe6c692ba9f33318c6518f9899bb208476c9168a4df35b49374ee395ca431a82fcee320bd4e7e6bc8fdf232200ac7944ff58db23fd29dccacf0fd62f546c08b712772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d468ff8f151ea24c1a79bd17b1e6e410a9dad3b51a1d4d5e297901aa44b06cc2f34d0f98e24a527b1cc71252934465f38cbd1e363b1c65992652665448e6389294a76b4ed45f38cbd1e363b1c659912306a240ec94485491a221dd470f89471bfa34dc21a8c8b180a179c5e98ebd1e2a196c116908f19323c5a9dad3b5224637f47b18d0f1aba35f46bd92251c3e05e44a38bd30a9234448ce8c0517f213ba912d2250c2615247bd52259e4a48946fe9356a44b48945f38eff194a4c546f38d170b1648849788f571d3a459486785491ef64d2473a87ab1c6e3f349518c0513e219a4962852f268e23cc0348e1d243e39b2912c3512449343e8918d0f1ec637dc8ad8e9d17a64a5a8adcf632246184c8ad91e726c6273c5e98be71bfa45a41a8921f26d5343e2a48f7aa2b7387c0bc93f8a76b448c9da91411916405c75e8bcf1aea4dac89193b51916405c75e915b179e35d48f38dfd262a03bc7bd861322d2364c3b78d0ea02f45045b2835120754ed68918e9d1d46456c5e78d750a924a5a63ecd1722ca31f486752979ef62f9c77f8613252e4bc29b5d2251c3e05e45f95123a2464dac9da8d1723ce3d8c5e78d75262a3e4c5cd8047231a343e4e78fa7118e2f9c9a9918896cb479c7a88fa1211e08b432d8f14a76b448c9b58f631be24ed474e536b9a2e448c8ad8ea318fa45948678df126d640ec5b28d0f1a212d968918cbd1e362f5c5f38ec7196649948ad8c8b1c3e251c602887d15ee34228adcf1b17ce32f47638cb324ca2f5c70f894702f235d40238f9f22b63d1c6018bf910f9456e5eb8e1f159e49948c489471c4230dc8ad4b6996d22d9485751239916448c75e926d194a32f47b18f1b1d8e322c5f39017262a379c6848c65264a4cfc6948d032076080c71e8c3aa2472f4c64591231c3e05e466e8ca524da4b647c54cdd9eba3372891ccdd1e363c946528f5da02e4c546f38cab197632a465c8c65185a3d7400a8edb22463f8c29b906a99bb344466e8c0517a6387c0bc919d128e4d2c4108bf909dd337678d8f7b1e4a3374410935699bb329480b93151bce48849a48cdd19c23f740058f7318ca34a266ecf1b19b94d5e5e98179233a251c6028bf909dd4d2e69b84351d5e3964116934aa02f378498a8c8b202e37941b39357194a3ea4833901706ce34449a28821271235d46c9916902f23b645f38efea68b34dc21a8eaf19163dec72c8f1b045a387c32d81791e2a4d12833d0671df614a478a91091a224e2499d8f8aa713322c9c48d08a68b364c75e4d119a6e10d47578c8b15ae3964116865b1e2a011c75e4fa9a62a4dac7d484851a2235d43e091689f5334dc21a8eaf1a2e3dec72c8f1b045a387c0bc92331f523d62688cc8b1e4a3bec78a933f1f154dae6458ebd1d4645049365357a6ae405c1b38d37086a3abc98a8de7191632f49b58ebd1d463d8c5f391651e36387c7638f1501ee196c116908f1cb23e8468893451e36387c07b86e7081a12147bf53459a0637348a0926d1cea1eac59a83b91c6e3ac49a28fcd1dae1214521931f258a403c94d8e0d0aae45740308f6d204e26346994d119a6e10d4757901706ce322c9b58ebd17ce3d8c78d8f150cb608b472c8cbd1d8e4d5c688936b1a6e10d4757901706ce322c75e8f150cb608b472c8ad71a1234dc21a8c8b1d7a3d8c78d8f150cb608b4847901726ae3a8c81d8c771dae0cec7d08eaf06ce396470f80f7262a379c68b8e2914864c7c94d840111b2429c8098ed3037645741b1861d1d864112688cd03207634442068f1b1e2a196c116908f1f42387c07b8d37086a381411f83751dae45740c38a432025344681d93151bce4c5a699cdd321f94b1624292c4a2834c548a08d169d873b0c6994c7786764c546f38fcd1c6e1f8c08b903ea7133d8c80b8d37086a3abc1b38c8b1d7a3c6c78a865b045a396470f8947179a2bdc7b450a797322e5c853536ba6ae405c1b38d37086a3abc9b58f1b2712396411680472697196c78a8e1f02f2322c7c5933b978e168c8ce538999164e243098f1b1c3e05e46c9933b1f153dfe80a901111b216e494d533b98ca4c546f38f1524da196c73a822d00161eac84791291c6e4cec78d8e1f01ee32f47638be71a6e10d424292c51dae3dfc7e6934aa6774cec81d53899e36387c0bc8bc727114a6e957929b04994dae80b83671ef64d5c65e936b18ee388c6888fa1211e08b432d8f151a160d9c7678f7aa6d73b1c9b58cdca0cf419c5bd906499bb2f9c77f8cdd0b164c546f38e7500161eac894861318ca30144108be71dfe4c546f38cb924c1337666e8f24a4c3366497f933b1b4646d49518d311c3a381c96283f11b1a43741be4cdd9aea3372773cc771dce498493f93651a153e8e63b9260a70b31dc9c24d319a623e8a93eccd124cd4a8e63b92a29a0b31dc3958d0524fa4562683cc771a0d488690b9220a1a33acc86851619e924582751cfcb1d45427663b909ca13f31dc84f50fd98ee43f2866cc772199447e63b8ee69a133f2c6844ebf9f963afa77fceff24413d4663b8d109a6f31dc69b536b97a6184c0bc919d128e2fe47b4529b9a2e2dfc7c952af9a2e2e047c9529196e24a42767cc8b1f162f1c0bc93889b2735d45e7918ca6af31dc9ab8d931c2a405c1b38d37086a3abc645927b1d9e31dc68b92331c3e251c5678e151a6e) (ReplayFast.packedGroup 6 0x15483f903f213e26b42998f171cb2262c707531da5ba319420e8199252a4d1c83f852324d5322e80b8cbd1d8e4ed46cf93151bce322c98e819913e24d0c5b29165211a4c749a18351257223fc4e88c4513e206646fe90171a2e48cc70f87eb197a3b1c9da8d9f1a6e10d475793151bce401c9928d032582383c72c822d1eb2329c65091f096cb3e2c9368ca719424a848f8d1f12621401e5b690071a454d0e622931d13e206646fe9017180a32f47638cb31c3e251c9da8d9f262a379c6459343188a4c7465e8ec7196634dc21a8eaf16ca3c5481d865b22464a24116854926654d0e7c5933f1e4a329c6508dc325ba002c7a993111c4238549a15333a6663962622d31d22ca423465e8ec71966387c4a38d37086a3abc6458c451c9630fc5ec8bcd23b23e2c1a885490eea2d9478a903b0cb64a24116908f1cb2324478b531da2ca423480b8d17276a367c98a8de71916311465e8e4b187e4c745e18bd9179a47647c58c6516ca49b46e1912d20763a5c86788e11a521ecc10193fb190243f298ed165211a405c65e8ec71966345c91993b51b3e34dc21a8eaf262a379c6458c451c9630fc98e8f8b1d3e4fdc9928d03258233c47128c111c424b1c0d9898b104247649328ca318ca3c5c89789ad12fe39641168f59194e30ec0058e3d19f24b72963ccbd1d8e32cc74f8c8b263a3e2c9fb93251a064b046788e251822388480b8c051a2e48cc70f89471a6e10d49638cbd1d8e32cc74f8c8b263a3e2c9fb93251a064b046788e251822388480b8d172466387c69b84351c1e499465d8e0d14723f9465e8ec7258232cc68b9233262a379c8978e21182238946698dd309ca3b147a789cb1eca4a527f2cf17184a3f949da8dcb1a6e10d475793151bce32ac654863f0a8609447668f1f1d62343c8188f6d1cb233d4116917b1eb13f9643b9165059a217c69b8435262a379c68b8e2920fe40fc70485231c0a0cec3e88ed3219e3b5c5cc8d471fca214c7984cbb980a251c57b84eea58f4ccc7f985e724ca3c5c706912e99f3272c02a907e9a1f4ed46e58d37086a3abc98a8de70a66343c72c8ca3045a3d4c7ac4cf19ba63d3c6874f6582a641fa897d3151bce26b489793b51b9634dc21a8eaf262a379c31f854304a23d9478f8eb11bf633c467c8f6d22f614cc963512f90ee41fa963d2c71eb1499668b9233211e3ba411692651eb137ee6558cad1bf5383e70f8ad7180a251c57b84eea7ef3a7c645931d1f16459480b8c05197a3b1c6598e1f128e4ed498a8de7195632b47928ca125424c44932800b1ef63d9441093f71c1e4ed498a8de7202e3c946508cbd1d8e4a849888b351d62002c8978ef30f56370c65d8c3f1c1a2a5c65a8d031bd241c470f82cd1a2e3d1c09c8c2520523db46eb8e0506764a8c99690ce9c1f13bc7df8e0f0faa38846918dfb935a37ea838d0cd19a64e329fbcc05195632b47f9811f1a46383c2178dfb135a388274fcc8b263a3e2c8b29017180a32f47638cb31c3e251c9da93151bce345c99f8f251942370c74f91231d2e4a243448c65219e179c4708e0d27ee34a274fd01719164c747c5933f1e4a301470f8947276a3a7c8388f27276941c67bd8ad715ee13ba99fd33f20754c768b29017180a32f47638cb31a2e387c4a393b51a6e10d47578b651e2a49b432d8ca11b8608b4896903b22463a5c9448689219e4ccc2f388e1263a3962896d3b51942329c65e8ec71b3e4c546f38cad195230fc950931100161eac71e8f73225244b44e58d0f18ca41c472392dd219a015483f8c8f26dd499679393b4a02f4ed469b84351d5e4c546f38c8b17ae405c9328de11ec5499665e8ec7196649945eb8c051c3e251c1668f911a6e10d47578ff315ee047c89e887d1bfa083459888211c1a4eb470f8acf197a3b1c9da8d37086a3abc66a8f47253a42e46ae8d6b1b0a462468183ff1b963d7c74e92b71e2a34d481d865b02724b041169029211e396489f8f171dae14cc4e59284a75b38849d68c111aba35a46ad8d771af238947af905f1a06374c74e92b71e2a40ec32d92c11e9e08b495c908f1cb24cf486850179d7e3e2c8a08f6318fa405c5b28f1519463194688903b0cb62ee49635285935a4a127afd3b5262a379c7b18c7d1946319478188e11ebd4abe6388d37086a3abc9578e9d24363c5432d822d252a318c7d0930726b6396496d93071f424a545be8c63276a328c9578e9d17ce32f490d8f1b1d8e32cc98a8de71c2a4a24932903b26da49b296dd333179a3afa983d295255e3a7490d854906a21dd4983903aa6b74ed465193151bce4d6a7d0d295276a34dc21a8eaf255e3a745f3921b1e363c5432d822d1f4239643a58cbd1d8e4b6c6818c631946423c77f92f1262a379c2a48c2d167e390c97f8da31dae4cc47124e339c663f8a7d0d2af1d3a486c78d8be7197a3b1c96d8d0319663e842068e051dfe4bc41e38f6b26453e869578e9d17ce3bfc97883c71c0a486c2068f791e363c5432d822d211e3e8465e8ec7196634dc21a80d3066a45747108f4725da4a7c81d827f1dad4b6e69b84351d5e4abc74e8f150cb608b494a92db1cb23afc9578e9d17ce3bfc9788947179a4852983cd37086a4abc74e8be724363c6c78a865b045a423c78b8eaf1cb232f47638cb31dfe4bc44a3928919214b6e9da8dcb19461d2c4bf854925b5)) (q (ReplayFast.packedGroup 6 0x3b647d68c7f1ac6354476b8e911d26456458b82ff16ad38ce87e8f38977b2c0499f4cb99b9a372c6908f7b9d7a458a9a9d3b51dfa4f5a8aed1f702f23e9c4638d7717ce3e5477f51f7a76a05e49878d0b244230347d184351d5e453c4b48a6f215647dc5aa4df996fe37e2748cc0902f22f9c77f911725ae1c7485e50fd82f243f4987d3b51a1648846068fa3086a3abc9878e90a1fb05e45f39221181a35d47d388c7139e43f48ae8c6126a63f0a8aec179181a43f45f392211aea2f3c7d388c7229e273c8ae8b551ef605e45f39221139e4d4c8ae8b5502f22f9c65c8c0d21fa35d45e78bab24423e9c04d88c702ea36046f8919123122ef49378b91181e438461390b1133248627bdd0ab13064d4c8c4515d82f2303487e93b502f2342c5f39221181a3e8c21a8eaf1d6a196c78a8e9d1aea2f3c7d388c7139e3e4c4c19353231130365f38eff19ae336c79750fda76a05e468592211f4610d47578eb50cb63c5487e8e291f16458a87ed0fd16024cfa6fccf9316a943f65f390fd169e2f3c5d58fa71b0246c45b88c05216143f60bc90fd18c2162c77f8e1d16a22d3c6ba8bcf17563e9c04d88c7244205d46c08df11db2300c8c48bbd1f5a266490c528d9d8e4a32630ccd51e0e3bfa87ecc171aea3e9c4638179139e48849a98fc29c934ed419b8c67032647b476b8549211e3e34652922f1c92371469493a90f66339c87e51bf9eee31025bbcc1525da342c7d14b8797ba2f8c2b54f2d982a30649775317999622da9d9c99b05ae4eca926cbdf17ba406a8ffcd0323fe3e8a7d5c6cf22e12ef65de8bb71f554ca64218b8b26513ef66f88fbc9827304c60a924c9c17382c5559316a3e736848f94fbf979a3efa68fc7fb1926347a91acbd50be248d2781cdc919463c0a738cf2d1ce14dce5c39372a36f2eb48db51d196ee4742607cc0f237d47165bb91c49a4b31b46924ccb999631846fc4dff97c230346ff4d41981a2f846a04ec79d8e19b269ed15d1a794e6665293989c83382c7204de387ee378a947cc63251d365e1778d969f330d447cc525b9556319c92d52f19556398284acca321294eae5b693aaa753318c9d44f7d994a3df2616cc65185939261568e48a5872f3496152b18bca4ac291bcbcd246d3dde5e58f76a12332948484f6b8e863daa698c49727f14e8e5ec93a2a0b3199c82c52d9979a4b6265ecd7b17e548c66019230a4df2f249374c7f896a31fa988cca12621306e5b58c1aa3c332f48f051fb9be247ea8f4cca123d132f665e8b54a4773a4491d533f9d224dca80bd0172119490e6cc845f248534665f3911f24ce19b465b8d189973162c70e8efe9953162c9108eeaa6ab300c9aa4cab886a3b5a89dd3b522754c566bc81bf1f853c6e80b90ce997b433c5bf901798e2458295fc4b5257d4ed65f393b4a38f2eb48e352958612406a9dad3b518e24a546519017197a3c6c98a8de7195632a465c933f1a621a249788e0d15ae3dec2a4874b1c6630b2978ccbd1e3632e499f8d3118e24a5477f93b525e232f478d8cb9267e34c46389295276a251c657845f1912340494980f7276a31c494a8ca3262a379c9ba8dc31ea63c6c74b8e9d24ee4ed4638929519464abc98a8de7234a44349a85293a52623849178c051e4a2f5c44685e6995f0f1c4a380f7197a3c6c65792a319724cfc69893b518e24a5465190171dfe4abc98a8de71a2e45046e18ec91b6e366495e8e9d24ee4bdc8b090cf195a334c93a8e150ce63f647a84cad9a023d4c0059129195a44344f88f271ef532b66389295202e3c6c9578cad195222dc88685491ef545067928bd7111a30142f352f1a5e23a7495e91411b3223847928ec908be48bc680529398e2345c95e90cf1d3a4bdc8b05275a64e46b2764d3b518e24a5480b93151bce3b2493a8d00995f32e465e933f1a62405c78d8eff262a379c6578ca914d23674949904f1e4a14548a0888d1d4a414474e8e051ad6375c9788f51078e35e4829533f98e24a5480b8cbd1e363bfc9da93151bce32bc654887706a24cfc721874b1ef62b5c6fd8c71252a4ed465e8f1b1c861d2c7bd8ad7267e21dc77f8d9d2546368c1548c7d276a31c494a8ca3202e4c546f38fd5264d31f67928c7d1d3a20846754da3997a3c6c6ce92a31a9a31c494a93b51c861d2c7bd8ad7267e0d4480b8eff1a2e368c4108a431a0230846758e9d22ca479c86792fd11e60df48738f2921b249326fdd1a1209e44a428a8da3180a20846808ec91e4a2f5c63e8e9d25e233ac4a392a30bce3a9409587d11ea133ae6388d1725e24bdc07b916125fa433a721d33f18e24a541a88877276a328c80b8cbd1e363bfc98a8de71a521ecc59f801504063dcc71f8e43236a391471e863f1b4636ac5bc8c051a0238347a98ceb1e4a37ec5eb8c7d1a463a744c592f1128e1d84277533f90ee4ed463892951946405c98a8de71b3246d44708b3f19c94a4e80b93b5262a379c5348d9d209e3b2428a92931a014af695e8d16a64b35e48c452b786764112645cae11789405e6388c63252932f665e8ec7276a367c98a8de7202e322c74e8ebf256e49b4992933f194e328495093111a06002c3d583b91c7a272c98e93b5262a379c80b8c8b1d3a49b46508ebf256e4cfc65e8ec725424c4471e89cb1e2a196c116908f1e3e4c946818bcd1a6e10d475789f119a6) (q (ReplayFast.packedGroup 6 0x35ec5e3918c98db3e9c04d887c98b7368462d50c997ce3bfc37486731e5d3c2e6688dd51e1531a66068d0b162e4a3262dc7ab18b631a463690c8a1cb43946b98be7244200f4255902f1aaa36147508f28a33330046c3887d205e452c04d4bb3a76a2eca613d1631c524cfa870d3b5186610d47578eb50cb63c5474e84eb18f144069da8c7318ea44028e2cc0d1a1600bc9464e4da3b2349a9cfc2ef190945769da8c431cc63cfc8bc4c2b95ee39aa5d9cc7518e6440279acc651e6a311a6c9d0e71b254ac69da908f16024ac461987eb18362f6492f52b1886a3abc75a865b1e2a4ec4766930d1cb24ac42b18f38a563179458087eb183637cc59892b11fe2381428e8f17028a161481b4c33981a342c9108fa2a69f002c7b98c46a29f329c4219136a39f273c0ba8d2da3863eb289bd3b519b621dc63391a1226e473c69650fd9d7a458c714933e9b6f03bc45d86a71b6d47868b291e0a3ef433c99f4e3396fe31e26dbd3b505d6390481f86631b2218fa720cc6305d6390481f8db70c7e1f8c8dd8f73192e34a27cacbe71dfd2da670a8cd519ae1a5c3c2928d17ce32cc710859324564ed46e98cd719a6139489b91aaa45748ac89d4e239c462f946834bc1a76a3ad2654cdd3207e150c3f18f1f2376325c61d4c21a76a30149bb916717a613bc0d9921118814e3e9da8efd24664e3a946d28d2275305e60b8c2123ab3cbc77f4c11a31e4ed461b8505182236048ea8acf06924c3c6549155086a301408f8eaf12de3ad45e0865b1a9e3c5474e91b0a3ab30dc2828d811fbe35648ea8b8b128e30645b48bbf12de047a5b4cc05215e2da48e590a916a23afc8d851d5a76a35646088c19261e32a421a8c051d5e3ad432d8f151d3a2e2c6fc8b89215642a433591d5023e25bc8884c799f264cfa63dcc7b18f245e2860c87f1662400a9a9cc171822335c71251b196023e4c99f50b1a36242c2873cd8102f205d47d388c717ce3bfc98790e726a646c48608bd71db230147ca918f1ab214147d68b731c6543068608e0d1f4e05e48738be71dfe026c5eb8ed9180a0dec43e50c1a76a44ec0bc8c0d1a163b1c860915923ee3e9c987935323622f9c77f90e718423cbc9108fa3086a3abc75a865b1e2a43f48a789d3118e162c0ba8d81197248a47ab8d79269e2dcc5eb8c0523123eb46198d630e8640ba98dd02f1ef235ac702931aa69f44ec9da81790b16342c5f38eff21fa48846068fa3086a3abc75a865b1e2a439c6108f2f26a647dc76390c122b232e47ab8d7924523e9c4638e3317362f5c8c450c185de09d47194cb99972374c669827b09ca4d1c2e09027067634847c59162a6a705e45f38eff1db24d4a8bed17d1cd14d4e9a993b522762f2487381331f4e231c8c78de71f8635dc6b481791a162f9c77f8c211e5e162c98a8f571ba648846068fa3086a3abc75a865b1e2a43f4763809b139e438c88b82ef173a2e64275915904f610bc8608e11269e383443e8bb317fa08629a9cb8b1c654d3e81487b9000e3bcc7538c3506764d769da8d991b224d749034c359d3a45948678d211882458c61a933ea1cf05e45f39221139e3ca4873934f276a44ec9a98fa7118e05e46858be72442273c79490e7184a49bc61590fd22ba30347d184351d5e3ad432d8f15273e32e45e48eff1e0e3a748b28ec70136260c6428e4d1bce13ac8ac91c5276a0bfc7038eb50cb60cec7b68e0d15ee21f28e2d0cf1a4231048b1933f1d2a3af47378271036e3e629a7c6a91c653db67b68c41267e318c3fd934e9edb4ed478a8e2922c63a5475e8e6f02723db43dc80071b223a9c4f59206a1cf4d4c5e4817917ce48844e78f291dfe3e9c463914f21ce38cc4c18c231db2300c85d50f3a2c62e4e7148c40a1cf05e45f39221139e3ca4873817917ce3bfc5c98ed921e5439e0bc8be71dfe3e9c46391171db2300c6a88f94a7eb4fd48b150f39f4e231c0bc8be72442273c79493531792308c88b92ba984735746119188972744ec9da81791a162f9c77f8f07273e3034763827522b20bfc5c98b9116f643f48ae92211f4610d47578eb50cb63c5465c8e1326a62f244e78f29229e01747d3809b21e643c487381751b021dbc1c283ff238a43846b18d6b1b16309c6c68e931f5a35044cc8ff310fa3da48cc8e0d17de2fc474d8b57210e3b5c69e908f1dd223bc7778e8ca1c3445c8708174a73f4d4c5e4817917ce48844e78f291dfe3e9c463858b222e05d46c092291eae49bc6bc8d85273e47148c48b9b1c662e445ca90e1a1c22eec85e4e33a76a05e46859221181a3e8c21a8eaf1d6a196c78a8e9d261e273c6fc90f4a6a745740bc8be72442273c7948eff18c2453c4e98fa70136162c88b93531c6648a47ab937b1af2361474892bb1c0e08346578c7f0aea40bc5fa8e6a98ff44ec0bc8d0b244230347d18435211e3b5c7638caf18fe3abc8a789d300ba396482e82dd1c061c048178e0d13423a4c6688ddd1fa21b2409f8eec995f453c4e98e5e98ff453c4e98e051cbd38ce9da81791a1648846068fa3086a3abc75a865b1e2a38cc7148f8b22c538ce9da81791a1648846068fa3086a3abc75a865b1e2a38cc5b88bbc9c6738cc87e915d197231fa6a8cd5d217931fe89d9353211e05e46858be72442273c7948c091f4e4c3c8d88eff1e0e30347638fa3086a445c0ba8d8117ae) (ReplayFast.packedGroup 6 0x4c8447b81a91de6389c0db8f6ea6f7326c6858c33086a303476384f71dae376c4b18f5b1952333c8dd87ab10864c427adcd8703c247025aac82116aa444c5b68f5b247616e45c85295a11e3ba477e938f1e7e45747c68e8916a216e45c881b71936370c620909104e2002c77991e8a6eb3014217869110fa026c8a590e50dc134066fb8be718c21a44602887d0136452c8a4914522aa3de48178fbb217e362422c8ba3173a41dc82e4fed980a2f9c630842f0b163bfc8e98f570d2221f43708c33086a3abc75a865b1e2a3a749879221171637e487a8a870db20cd47f64eed9ac60cd481751d39a162f9c6308c051f7a3f442178c33086a3abc75a8c0d1d8e374c8e992731dda3854864827b10fa3e346db8f5924224564370809b211e3a548b392270d12451c5de8d011cb24a549ba4eed9fa22f9c6308c051f7a49cc8e98dd3186610d47578eb50cb63c5474e9165211a4c3c7768fd117ce31846028fbd24e6474c6e98caf26f63a5c2178c05181a342c7638be7261e48847028533252a4564847868925864b3477e938f0dc2489c5a88b5d1ece4d5c8104e979b1e409a9bdccaf1ba630146858be718c23034763937b1b96363c8138533252a4564847868925863bf49c78a71244e2dc46a290daa6f732bc6e98be718c230cc21a8eaf22ce39546db8efd1b8e423c9bd8ccf252a1b3c7b8537b9a1630349464eeda14a31a47769027205238144458c8916024e3c719908f1cb239c472d88210aae3efc9bd9014a6eb31a47408a870db244ec7f68e1120994a4e9879221023a4d5a680c5b914ea4042644cdd318d23bb48138e0517ce31846448d0117ce31846028c33086a3abc72c88210b723efc04d9147202134067c68ca11cd21eec779800b2622321c7014c89980a30cc21a8eaf22ba396441085b91f7e026c8a390109ddb1ee46c887b91de617046348dd31cd2325c22f91baa14b301461984351d5e3ad432d8f1521fa3af48b38b0122c639545b88d211dfa351472c88210b723efc88790a4a4e730cc21a8eaf1b8e372c6db9166a6af026487a4d8f995e342c60685c11e164a3289dc5c1195e30346858f0b25194a566028c33086a30346858ec71c0a14cc316875b22b23b5c72d85930d124b0c297811322aa4a52657cc0d1a1632ba8e9cd0b17ce31846028fbd1fa230cc21a8eaf181a474c5e2913b18d2459c6db8caf184144ee7e891d3178a37346e98be718c230147de8c33086a3abc89d8dcd1ba61c8c81385c126fe342c606928ca27744ec6028d0b17ce318461984351d5e30347638e551dfa423c72c88211f7e29c48aa83091b1e381419d806102c6456472d8ed70b26044c9ab513b9d2a459c8b18e2916aa2ef47498f8d1cb220847df86e1013619ac8a38b9118823c0c77987b92276409a610cc33086a3abc75a865b1e2a3af47e091671caa3bf48b18e2921fa2c045a88dcd180a39644108fbf0dc2026c3359147172231046528e7500162cd4697935d186610d47578e59104244ee702913a9723444c5b8930f24423e5c9d190f51722446a749cca11f8239d400587ab1de639a47134fc19bca3f0289dcc33086a3abc8088e589b1f2f146e68dd3186610d46068d0b1d8e409c2e08cd31c060db436e8f711dae32a46c791c09f7b04cc7de4bc59b9a374c6858c33086a3abc75a865b1e2a30346f98bc522764ed46f98dcd1ba630cc21a8eaf1a16303476383d50b723a4c6678c211ee231a43c291671cb249ca5e2cb01271e43f48478c69178a37cc6e68dd3186610d46068d0b1d8e07845218ca91dae333c7764bc59cb21c8c57090270f723bcc5e28c971ee24a32776c1631ee14a9e9da92a69e134ed47845211a76a48426dbd3b526ed3e269da8f889e7f4ed479f4fafa76a3eba9f0d3b527c14d369da934ca5074ed49414d91a76a36427bacf75227544969da9124a2b3456489d4eb5a76a3ad284dd3b521353d369da8f4ca1974ed48654cbfa76a32fa84bd3b5212d32a6749913a96b74ed45ad50c5a76a431277ed3b51df93e369da8f8c984330cc21a872302c633f28e9d3b51fa22f9c630842f180a30cc21a8eaf1c2a4324673887d14e2026c33591191f863e349bb9211211e459c5de913b16e231a46e98c33086a30346858ec727a63b5c0b193f11d260f548e98d6522354fc66cd9287010e266c8244fd197ce318477f858b1fa23d5c9f8809b1f4e46329f8d13b276a334c6e98deb1a162f9c630842f180a30cc21a8eaf181a3b1c77f84ef10fa37f434481b3166225bc4108e151db245642728e03235a1eac3f193f118420cec5178ca8a7e34fc4257903f0a6639647c68dc721214fc69da8c33086a3abc75a865b1e2a3a748b2910118822c048678d4527e23a6a610d3b5186610d47578f8d184236dc72c4c279d2a309a7e8c42f180a1a4443e809b1f4e4632701ccd3237531fe72a8e951d01326e5f38c9b1dfd4a3e6ce8117251d32be3c2928c9d2314cc0c98dcd25e12e566068d0b1e164a327a0cbe71dfe3b646bc874323123d0443e4e8da76a30cc21a8eaf1d6a196c78a8ebd172a3a329bdd10f00d12eee9da8c33086a3abc75a865b1aee35b49fad3f51a414dfe66986cf26fd2dbe6a78b51261e48843708a7121ea2dbc7d64b95a76a30cc21a8eaf1d6a196c78a8e951d7a39543098e591df93a368738d75231934f62998eee9d37)))) (q (q (ReplayFast.packedGroup 6 0x3014914910116e245748478c69186610d475790451cb216e48458f411a8a446a880d15d211e31a46e592bb180a48a45e48be7186610d47578eb50cb63c5474e8eff0b16411472c8ad7220230cc21a8eaf24523014870937b0cd644645e48eb50cb63c5474e8c2317ce3bfc60f8f2f22ba423c61984351d5e3ad432d8f151d3a38cc6348dcb1bd64aec937922922ca4c3c9108e070d5212d486f8ed7190a38ac3e88de71eda47da611d0dd1846260c8d851019c3a474c6bb910123c13906305918e9e8330cc21a8eaf1d6a196c78a8e9d22ca47da845cc691b964aec880d1d12202001a9bdd37b1fe630145e48be7186610d47578eb50cb63c5477f858b2116305c099842f1e8221f408f8f571c1a011c6fe81b32576374c92b8ebd22ce43f48b18e551c523bf46208e590cc612bc2998e40a117342c5f38eff1e0e4dec7f98c05179230cc21a8eaf181a3b1c2c5908b1c1a011c3a18f5717ca2bdc654811f1baa37f40d990351b963c0472c915d1e7e310413884af194645f2822d0451e01336687393f59aea011c8cd50e1a61e2f9c61984351d5e3ad432d8f151d3a45948468b011c6639c45e48eff16da06cc870861727ea301466c53f58fba3fe2822cc33086a2f9c77f858b1ad6375c6e98ed71c3a12d486e5257986610d47578dcb1e023964774915d1e7e3c5c620830f04e212bc651925720dd3c066e592bb0a6644ec8135035a57630cc21a8eaf1d6a196c78a8ebd22ce43f48b18e551c523bf4620908f1cb2198c2578f170a6605144d690351e024112947c30f251d422e6028bc915ee21f2914cbc91a162f9c6068ec71dfe29c49148c051db2422c5388be71dfe3b645e48af72279422e8ac92bb2116383457b887ca11715046858be71dfe3b649378a7126f63fcc9148bc9181a3b1c8458e2b13064e7c64284eb27ea46248ac8d75186a0cec61c8c33086a3ba478b88ff1c1530d661984351d5e3ad432d8f15269a30d472c8b950f75422e2a08d0b17ce3bfc76c8a7126f63fcc9148c33086a3abc75a865b1e2a3a746068ec71f263a0463c8e951caa3bf48478e591e2e422c538937b186610d47578be71d023a5472a8efd1cb23ad432d8f151d3a31e477f8ed91fe6423c78b922903261c8c854508ba41a4f0c95a91590cce14cc62090a921162c0295dcbe71dfe0bfc13d8f2ea3a30cec6068d0b204e375494650a9981a342c69d928ca4532f9c61984351d5e3ad432d8f151d3a2e2c6fc862315fe15045e48d811dfe4c3c910858b1eae48a47ad8d79262a49bc8c8898318c246c45c490ad215238746a78b7123a230246c292bb2222359c38e860b1a8a08347f78fb6a7eb30cc21a8eaf1d6a196c6e68dc127e93a3661984351d5e0cec2998e8d1cb24d327adcbe71dfe162c7ab922926493bb675e90f2a6f72f9c77f882115ae3b646154f45866e41b280acad7030e40528a8cad722a240528a9cad7180a061c5f38eff0b164c8401380d318c238746c287831ef2274c3f4915121ba21fc7ff5157881a162c5f38eff2642318470e8c090b72455c8a9915116e23d142dc840d22aa45447fe858b17ce3bfc9908c611c3a30942068bf71cd53d162b58f450cae3ff2850c78321414c869908f6b1042274c8aa8f0ca6432084348840d066a3c3404d866b22963eec9908b0116e216e488d532190423c3404d914b1f4e4c3c60386e1238619ac538837b181a342c76386e722b21a446028c17081a30cc21a8eaf1d6a196c78a8e9d244238cc8ae908f264243f49bd8c271b0235e45eb8eed1e8244742828b7321e94dd661984351d5e3ad47ac93d6a64310345e98d7d2335301e60b840d181a342c7638c05266e29c404d8c07229632a47b58ccf26414cde5e69336a64330346858ec70dce456401384f71c0a305c2068df7186610d47578eb50cb62f347e88d7d1af235cc9909167214a39547378db71dfa326c9ba908e980f301c7ad4c27986610d47578db7184d4dd66df84351dae396c7de8d9b009606a455590429d1b37dc61984351d5e3ad4690922722c63a347ac4fbd9bb6258c8dd4fd19a162f9c6308dd1186610d47578eb50cb63c546068ec71dfe162c602842f1fa23ef48e98f570d2221f43708a71013619ac8a58fed22b24dd48828d0b17ce31842c58eff23a63d5c9ba8c0d1d8e3fb48ac8c051f7a3f447138d0b17ce31842c58eff23a63d5c6068ec71fda4564602842f0d2221f404d914b1f7a3f4461984351d5e34045bd833523323de48178ca91c0a35ac6c48ccf1dae258c74b8db71086326c4e8931a9d2f3a548b391631c3247147148eef18f534065f38c610b163bfc8e98f571fda3014217869110fa1b8461984351d5e3ad432d8f151d3a4c3c9108df921ea2a1c19a8d009c4f423c77e915d1f1a3a248ed8c9b1b7632849f0800b10864c42882cf6b26423af48b391631caa36dc7148efd1936423c72c84f71eb62d5476b8ca91882334c63286dd1bb63684652910523594c866028be718c210bc348887d0cd61b8461984351d5e3ad494a9321180a2f9c630842f0d2221f4335911314e230cc21a8eaf26f6396477e8f3f22ba3a2464d81b71c4e2c045b88c9b186610d413893d318823b5c0d990011bb6258c6f393111c061eaa713d1e91de6002c4219310a6433e346db8f592422396474a8e8916aa11ac27b8dbd1882489c76b86a711c2) (ReplayFast.packedGroup 6 0x489a64bc0071e3e17044218fdd271b325c9c64f699ed248846858be7183a30347638ff922b24dec5f28ca921ae011c9bd8c0d1a163b1c7fc915917ce3bfc9108c1d1ed22f9465490d70b161e0c7ab8dd51c2a30cc21a8eaf19a23cd472c8533195e1b3c7b88eef26993cd66068d0b1d8e2f946548cd11b422bdc7fc9159179a30149bd915d1f1a3cfc653933b1f4e026c2778dfd0366310465281d31e694d366e38c26a1af162c5f38eff0f063d5c70a927320c6435c6f98dd5186610d47578cd122e63dc400885332699435e2c58be71dfe1e0c7ab90631c2a435c86c8c33086a3abc75a865b1e2a3a748b98c131a96351c580938f23c243f472c833b15c24ab29a6ce59271d4ab64e88f229e03418c61984351d5e3ad432d8f1516e22c049c790fd1e0239628b9d24b1dd1418e61984351d5e418a925c5330fa2492a774cdd51dd245ca7b4c58b1a162f9c77f9221183a1e0c7ab8c251c2a30347638ff922b2435486990d9179a30149bd930f10422b5c7b481e125593da66548af71ed2026c7d39147269a2f3457b8f6901363e9c56b88211ff2301495f85a31c914afe8a38d690b16342c5f38eff1eae3034763915921aa434c86c8c33086a3abc75a865b1e2a2f946548dd519a2422c95f930f0ad63b5432b8ffca69b48a4939908b19a23fdc2b58ed50cae3ff28f2c0c720153fde6ea8c33086a3abc75a865b1e2a4afe6f985b916024afc87e8c691ee1422e7ad8c33086a3abc75a865b1e2a3a748b2908d261e48845b98b7121be2c04738908b03b60ca446c84011fed3fe65f392211ff2164c1f88c1c9ff31a245e68c051eb62f9c77f930f2442162c7fc871d155e387460e90df258610bc54386d90cd645548f290bf06124d3456b8fd126824c849bd86a1222a41a29a6cbcd0d123fe49108be70e3a30749878f5b155e437c2178c0525861b648aa8a87217e0c242c58eff1c3a4d3408e90231fda4c3c7ad9221155e437c08e868917ce1c7460e8c0525861b8404e866b186610d47578eb50cb63c5474e9165211a356c3a08ff5065239c443f911a9fdb2fbc7f6534d979a1a249878f5b24423fe455790df180a2f9c38e8c1d258619ac889842f013a4d347ad930f24424e2c8d7534d8db2455454390bf1c220c242c58eff1c3a14bc703937b186610d47578eb50cb63c5474e9165269a423c72c8ed71bb62ea461391f71b8a26ec8268fd117fa162c5f38eff1ff21c7470e9221183a1a2460292c30a5e30cc21a8ed726f6309c04d914b106a3ddc8648ef89eef3dac7ab4bfda0462a2c7ab90c91df14d369a6887f261e3d6c9108aaf21be1a246028be70e3a3074961866b22262f3404e915d271e3cfc5fe937b1f1a371438d858b1dfe38747038f7721b631046ad8c63194a3fb40238ede9c932b5c5e6919ca683047453a9022a09b2f9c77f858b1c1a1d0c7ab8d8f20992ea661984351d5e3ad432d8f151d3a45945d48c41219e484438d9340975330cc21a8eaf1d6a30345d48f591c92489a5d4cca50cc6367463180d7236a2cfc6164bfd8ff646fa7fcd2211eb64c3c7fc8b8b21bd3fe63448c0524422f9c7fc8c1d2586455418486e121c610bc5e68a870db242fc5fe8ba89ff33fe43448c05179a437457b811f22aa0c2437090e30cd635947ad8c33086a3abc75a865b1e2a3a748b2908d261e43c49668b710b72446a966ce7108022ea2878c689180a2f3486e8af7023e455418490050136452437090f121c62f9c91092cd21ae36346a08d851aca35747ad8ba917fa2ffc83b9293172e2e7475c4ff9a4423d6c9878b8b21bd418e6578c691cb2459c77e8e549d733ae48315077a00a400c2718ba320ee418a5d4d3f520062ea45d38390a7eb2e645cd8390a453168c7cf4ee999a24a1c8b88ed70d9e3ba2802d005173a406a96bcca51fb933a68138ce920994dee5f38eff17924dec96b92290692455457b913ca4532f9c77f937b25ae48a47ad930f24424e7c5c590dea6f730346858ec722b22f9c77f8ed926f5375e86b90d9186610d45f38eff0b16375c6e98ed71c3a00446a58c12a1e730cc21a8eaf1d6a196c78a8ebd095e43ca880caab26b9422e61984351d5e3ad432d8f1521fa422c7a052bfa71e423c61984351d5e3ad432d8f151d3a381419d87d123c23b5c6a392be9eb730cc21a8eaf1d6a196c78a8e9d1bf137fe2578c631a51420e86b90d91e42163c6ff9082a6f748a45e48be7186610d47578eb50cb63c5474e8eff261e48842c58c0526f619ac8aa91191eb62f248738c33086a3abc75a865b1e2a44049fa910126f619ac88c926f180a48a45e48d811be230cc21a8eaf1d6a196c78a8d4f16e23fe47d68e411792439c6ba804727ce4622720d0fd1d7a459c72091631cde38ac7148d211b823a3462087fb25e139065a8930f245248845c590dea7eb2c049fa90fc9eb73d5c7ad9315130630746c290bb0d5237e486f5101a6f619ac88c9229261e48848808b0116a239049bd866b22022c047fc8b51223248a498792211bce41146348dcb25762f244c18e2b23122eec19d91d10f72001c753935c977730cc21a8eaf1d6a196c78a8e9d22ca2c045a89263219e2eec62081b71f3141165c590de9c8332145c590de9ff32f249148d4f180a36045b88fad16a24c3c91081b31ff2119427590de9ff344648898bc91c823fe2880d37b0cd6)) (q (ReplayFast.packedGroup 6 0x19ac88c93b5181a342c7638ff922b2375c64d8bcd26f62f9c61984351d5e3ad432d8f151dfe48842c58e071fa2381c37090e3179a3d6c5f38c33086a3abc75a865b1e2a3a748b2908d1dfe4c3c9108c1f096a1aa479790df1856439404d914b181a342c7638ff922b2375c64d8f69179a4dec61984351ad235fc6b9884321de38147bc8ced19424c4400592951dae09fc0698e5a99db30cc21a8eaf1d6a196c78a8ebd23b6458c77e8ced1a4143968728d4f176239c4200832915ee2c4a872cf6918562f9c77f8c1f1e5e36146c18e070136452c3708dd71ff240bc829870121ca38147ad809b181a342c7639159193630cc21a8eaf1d6a196c6078d6717d6353472a8e6f1dfa281c6dd908f1cb608cc421913922f535366a68c0d1a163b1c8ac91671942453a7e8ce1d183a3f446038d5d1ad235fc6be8d7310864fa47038c9b180a30cc21a8c0d1a163b1c650931100161eac94a8f3723763ef46ec8ed719520b8c8e053e9a1fa3af48b391631caa39bc6908efd0e8e39649f488bb1d4e150c4e8903ea76b382470e8fd11aba35a46ad8d73276a210c650931100161eac94a8f371f7a3b5c8418b3b002232a458091e4a76b2f9c61984351d5e3ad432d8f15244235746bf8d7d21ba210c87e8ebd22ce30748b18e55180e348477e8e59032622ec9da9167262a4ddc6e28e60a3cb376462d4e099b0a437279bcc0d1a16333c94650ef9bae30346858ec71ff245644218c9b186610d47578eb50cb63c5487790fd1d7a459c8b18e6f1a42281c3a38d991e6d43be37090ef181a342c7638ff922b2375c64d8bcd26f630cc21a8ca12622002c71e89cb208e40fc70489ad046637f457b92951cb63c5c1b091e4a52b19ac3708c0d211e4a549f0915c9857026c7d38e1a9baf3da47fc8bcd180a4dec61984351d5e2f9c77f858b1b6e375c7ab8743185641742c58be71dfe375c7ab874326f630cc21a8eaf1d6a3d647b48bcd180a30846b48dbd1fa23a2470e8d8521ba454c370809b22964392610d37b1f1a30cc21a8eaf185639642c58d0b17ce3bfc6eb8f570e86309c8478eb51eb23da46068ec71ff245645e68c05184247142b18d7f1ae6489c7448747117606dc8ba8ef311ee2d52610cfd11c3a361486e91530dc2026c8a58c33086a361486e8e07096a3b5c6ce91c50ac6342c606928d14ba377487293b31d123bcc783505da2ce35f47e88e1d1b0a437425a915301363e9c8a4914b1d3640bc829870120b9454e5e68c05041a179a5aacd9920813c1e0db91749857162c6858be71dfe375c7ab874326f630cc21a8eaf1b6e3e3484792111ed230347638ff922b22f34602922110424c846158f07183a1b8404d866b1b0a2fac5aa8fa721ba310499d84b5095e459c76b8ca31b9e367489b4dd7a6f63e348478c27160230cc21a8eaf1d6a3d646858be71b6e3da46068ec71ff2456477f92bb1bae454c9bd8f8d186610d47578c2119fa30846858be718c210bc6068ec71ff2456495d937b186610d47578f8d1ed22f34602887d01363e9c9a6913b1cb1454e797915326f630cc21a8eaf1f1a3da4636937b1b1e1ee47798c27186610d475792111b6e2f344108c2b0dc2026c3358b551f4e310499d927322ce31a49f94c6da27639628a9d153181a342c7638ff922b23da45e68c0526f614cc6578ce91b9a49cc91380471d362bdc63651539cb2208456b8c2b01363e9c99d927322ce31a48149027131a381472d81870b162f9c77f91531eae45444138a4d15ae301461984351d5e3ad432d8f151d3a4c3c910901511e601a41be90ed221e43542f392991cd62edc5eb8bcd06f62fd43b090b51daa37e49398c33086a3abc75a865b1e2a3a748b2908d261e16e45218b011a8238cc87e8c27211239c463490c90f523e2c74991e09bf315ac35484b51bf242ac6a09087174642226c7cf8d186610d47578cfd95ae33f2610d1d31a162f9c630842f26f6309c5808f8d211e375c6068ec71ff2456495d8f69179a301461984351d5e3ab443e809b1f4e4d3472c8533195e409a756d2bb186610d47578e0d15ae3ab481351d3979a4dec6b49273008e474a7b4cc0d1a163b1c7fc915926f630cc21a8eaf17ce3bfc2c58e151ed2305c3488f571ba63084706804715ae49cc5e28f8d1cb214cc6c790269843162c6858be71dfe3da43488f57185e305c70a8c0d1d8e3fe48ac8bcd180a30846fb882109de026c7d39147269a325c8e89115214930867b48c17179a3f442c58d0b17ce3bfc3488f571c2a30347638ff922b24dec61984351d5e35bc86b8f1f19fa3e325e2d37b24e6374c61984351d5e3c7c8138533249639649e9938ea14b305c5e690a5178a30828e8c8211bee2f347e88d691ba64dec61984351d5e3ad432d8f151d3a31a48e8902719121f449c791e1211e4bf476b4c97982e2f347e88d69192d4d366fb8bcd1fa235a49bd8c33086a3abc6138db716024454644916699fb44ec72c50d7a0c6305c5e68fd11ad2374c9bd8c33086a3abc8e890270a6639648528c89271d3c7e00385c11e3e4e344218c3a9adf35a470a8c33086a3abc6858c0d1ade35ec86b8e591dfa4e3c8ae8f8d1d12489c421874706764a346678cfd035213949a34cfd96e2356c6b48c33086a410c6cd8cfd21b5435e6e98e15186610d47578eb516d214cc81387b9000e3a9c64b8f592202) (q (ReplayFast.packedGroup 6 0x4f8e5b6887b27c53bd63a389eb036e3bd48f450819b3e329465391e91ec21eec72289f1236e42629d3c7fb1b32318c6528fdd00162cd47b98d2f274e3d12715cff9159e38aa6aad11f1dd649fc7868e2097433a547fc81791e2a2e82750cff902f22f1c65e4d73866a0f1c39c803d1ae63a846aa902e9a8f3abc21a8d4717ca42048ff88431b8e341c7118dd51d624cac7588d070f5638f49c689cb259e08cc760532ba2f64cac967938d11861f8c2e08ec11e76187418b917ea65708cc4c6932b1d813ac66e38d071c4637547ee87ab166a3ac479d9027131a33048dd92cea3ff2f947118cb717ce47fc7ca50819d5e10d45f28d4718664204967823308da21dc42190470c7e1f8c6c892ff16024c7c76850819a8e3abc21a8be51c463efc840856f13a24ca2840c56f199e376464a84e523761b3c4e891ab0fc644a48989081116e105c6654fbf9d5e10d45f28e231f7e3764667856f05d646b483a884318ce4c9a7dfc8431f7e329c5f58be51a8e3abc21a92cf1a3208cc2368e751086384c757843517ca388c5f58c9519423b0443b863f0a8644cc8278ed11b32480a73ace751b3a44da73aced11cea480a92bd2571d7d480e5c18e131f2a34ac27b82fd16b6480c90650758ade3abc21a8be51c46333c8dd88110fc6376427291ab1c262fac6a38c33128e2f0c65090750e8630148b89279082e34343b0898b09dd44ce8999075250d3efe757843517ca388c65b8be71a8e30cc4a38c151f464a846018783265e1d0c10685e721422f0c68688ff265321dc63393289ceb28bc73a8e3d13963b026a3ceaf086a3e546198e0506ea23bc13f8ed11a562f947118be7196e3e8c68193311da23abc21a8e051f2a34ac65b911f24fe351a92bce1b1d45397e6bc802b1cbd474e5f28e229a8f2f9461983c7259e2f9c60f8f951a563e8c7758d031ed63882695cd2b1a96351c94051bb9bb213948dd4b4d969a458c7148bbc9a732f4c309894702f234e2977d163095e2e4a683c27b05fe4b3e7118f95196e2f9c7968fa31a324b3c6594e2397ce388c6838eff251a305460c8cd719b64bba780c7851c462f9c77f928d19ae336c5f28f2d1a0d4f1e6b68223278d43567798e691b2130266a28b710b72436a972cc0925c93fe65f38eff0b1630147fc8a7121aa31847808d0b17ce4354630842f1ff229c45e68c05186610d47578c0d1d8e374c8e992571f7e21f434488211c2a45649bd8e5916d214cc89d9026a6f730346858ec717ce43546308c051ff229c492b8fbf0d1245642178bcd10fa385441081b31bfa474c0ba937b1f1a38bc74d90d69e033d5c3a19336a4af43548e98dd31a162f9c6308ff915fe2f349bd8c0d1d8e38340238ad724ae38542c983e722b23c0478f8ead1dfa45747c68f3f23b632847348ef3001642449888c411bce400292bcad7008e383486a91d31ba6342c5f38c61085e3fe45388bcd180a30347638ff3023e44f46fe81b322b23c7c7568efd24ae476a78fd2bb21aa4dec78f8d8ea1ab3fe45388bcd1a162f9c6068ec71dfe162c70e90d50f061d0c7b450d59eae43545f38eff1e5e3fe457f8175179a4dec95d8cdf1e9630cc21a8eaf19be396465785332576342c7fc8175179a4dec60691d1195e3034685804724e64a346ea8ead1e1617028e8d1d11a1632bc60685c11e164a328e8d28d1baa409c6b4922924e53d2e77e8f8d1b8e3d2c0058b351a5e47440238e9b1086489c19d935ca3a3371c95d906323a13d2e77e8e551d2a4e3c5b88f3f1e96424470c8c410366399286ad1590d122bdc7c14cdf9ff229c45e68c0510422b5c57b84ee9c5f3bf48ae8f8d1e7e489c6208ca5212238bc66f4dd79baa4a327b4cff914e22f346028af710f9474677e91d09ff330146858be7181a3b1c77f858b1ff245647b48dd721aa38340238ad70e863d5c9258c9b1789492e70e935f1a163034925928ca1ab3da45e68c0517ce488486a8c1d085e21f404d8fa72676325c2c58d0b17ce3bfc86a8e1d244230749da8f57181a3b1c7fc91591bae326c86b51d1a2ba476c6508e691de6002c4219310a6bf12d49af50d79e3e435a64bcf69180a2f349108d0b17ce435460e842f10fa026c8a38fa70b163bfc70e93b51eae30347638ff922b2375c64d8df7192e474499d90a4a1ab375c2c58d0b17ce3bfc9da8f571b8e30347638ff922b2326c7b490d521a643645e68c05261e3f446ae8d8d1852362c6548af710fa026c7d391472452492c410908b19a23fdc2b58ed50cae3ff27e8cf69180a43747e8887f23813f466028f6921ba3f449878f5b24421aa486f84b51a1630347638ca9041a45cc43f8c0d1a163b1c7fc91590b162f9c77f93b51eae026c7d38e4921162bdc33591130dc2438c6eb8dc7179a3dec04d914717fe3ff27bdcf7b0f564fd46689107185643cc9b84f7b993630cc21a8eaf1d6a196c78a909127ea441c62088431c524c447bd51738b16342c5f38eff276a3d5c6068ec7195230147b490dd096a375c6e38ff922b2326c61984351d5e45cc65790631cb23cd2925cdc7193630cc21a924b20c63ba2615c00b1de637546e38ca718d232847348c5aa6e330cc21a91db1dfa4bfc9b84e498b4639227e8cf69179a301457b887ca76b3da46029237181a342c7638ff922b2375c64d8ca71ed22f34602937b186610d45f38eff0b16) (ReplayFast.packedGroup 6 0x3c547fc8f8b22c64b5c5c951c390422b5c6028c33086a3abc75a865b1e2a3fe498792210bce1b8453891c31e52342c6028ad71042179c88d8a7122f24b9461984351d5e3ad432d8f15181a3b1c2c58c1726423d5c9398cb918124a4c580915921fa309c9938ca118d2435265cc58b26423d5c6858c0515ae20842f3911b1ff2305c61984351d5e3ad432d8f15181a3b1c65c858b26423d5c6028ad71042179c9e98dc70dc219ac9728c33086a3abc75a865b1e2a3d6c6698c6921fa3af458091630b722e447148d2118823f049d34cd38b164c847ab8c0515ae20842f393d31b8e305c669915506124c3c37092e51eb64884968858b26423d5c6858c0515ae20842f393d31b8e305c6e98ff919a64c3c37091c322aa29c49728c0d1d8e3d6c9108de7271649d42dc91191ac22f6c8e090ab19521b645cd837b217e384481487b90b8244cc8b852759ba630cc21a8eaf1d6a196c78a8e9d22ca42347ad91dd24e94b469688b8b21e932e68ac8cb918d23ce2794cf291b0644645808f8b1d61446e04d91471f4e4c3c7fc86e1238629c44108ad7180a30cc21a8eaf1d6a196c78a8e9d22ca42347ad8bab223639c48cd8d57233a3eb45b186e31ff94a4e8aa83090dc23d6c987922114ea2e2c949901921554b466e986d92032400c7028e0725a144666028d4f16e23eb28bccd0b10422b5c6028c33086a3abc75a865b1e2a30347638ff92442162c6f88d8117ae179c3708a710cd645548bc91191a5a42d46028ad710422f5c2f3866b2232026c8a586e121d63fe491093211af24c9479491891bde3614255902ea16b3d5c63490b522324c3c7fc91c317ae36046028f5b244235646028b730d5244746b190dc9ab342ac8c48d5d1ab2491285ace1d216a304464d8c33086a3abc75a865b1e2a3a7460489692361326e9e98cb922b1491692290dca5cb342c4108ad7180a30347638f5b261e48842c58e1525ca456495d8f572642318470e8c9b17ae35e42f38a710cd6455470491190d5246248554c9b986610d46068d0b1d8e4b948ac8c9b1d5e36dc7fc8e86a5cb38544108ad7180a30cc21a8eaf0b164b9460b93211ba2334c7ab90c927a64a642f39225175e2ed45e18bd71a5a48446138d9f18d2310491f8c6523514b9670a882115ae301461984351d5e3ad432d8f151d3a45948468ff91eb64c3c2c58c611c3a360c38e92e521922f9c56b8c0517a64a64538809b21ba3e9c6ae918c97cf2f9c5e185e71f163a1c370866b22aa2d346db91c322320c247388d9716dd2f9e972871d1b06342c4108c05186610d47578eb51ff23034763930f17ce1b84538866b22aa470c9af90dd22320c246ae8d631b1632a45de8f5b261e488468a8d9721e92ef66688f59180a30cc21a92331caa476c74a8eb1177a4c245b880871f5a3b5c5eb913697cf208456b8c05186610d47578eb51ff2179c5eb8f5927ad4f4e61984351d5e3fe47ad930f24421b84335911927a62abc87a8be71ff22f5c1778c1097cf36dc74353d3986610d47578ff927a62f5c6db8e86a7a74554184866b2232208461984351d5e3ad432d8f151d3a4f4c9878ff90dc2470c5388c05186610d47578d4f16e23eb46c08db71d0d4f4e5808c271b2e31e28bccbd322362c0466c8c26a237026c7d3866b16e216e46988d5b223534b64108ad7180a30cc21a8eaf1d6a196c78a8ff9261e43f48b38b011b6e353c5b88bd70bce1b846968a70a5cb208456b858b1eae1b9c97287e914e245e47bc53879ff217a45988b711a9e4c3c0ba9387239d3e3e5ec8c05142221ec5b88d4f1ff24c3c9108e650ed61f7457f806f1f1e470c9e98be7243d4f4e88793d3228a45241848fad0bce357c6ab874315ae436c43f9076a4eb334c633845f24e9435e6e386731fb938be7638e6b128e342a89dcbe51c4535fe6bf80a3023a407a5b4c74b18594dee9eb8ea123b549e662990369c9b31cc63a8e4c9bc7179474053c797aa4f1a8decd4b16d646f2971d2e31881488e0c98c671b324f3492d88772446378a89bd08f1f1948965ec8c0524493f4e5558c67234547665808c7323b231d47e9520399ae336c7108e1ca09f45647ba8cb71d8d44ce1b68e029a573ad432d4e2599aa3892973cff9128e4b9a85bce591df942be5f38acf1b0230145eb8fdf232242bc10d91cd216d3bfe6958efe9e5b3cb477f4c6197ce318294ecbe725394b7e96f8efe9db33b6477f52c197ce4b02979d2f31dfd4b4e5f392d2a5432f9c9504e2597ce3892789cf131dfd387670e8efe99672f9c65950b597ce42d273acbe7216d3ca65f38f28a3fb47f477f4f579eae3bfa681cbe71a054c9e6e98cd309ca46aa811cd7917aa464280cc6d9203223a4811505388d6414a83ace05207d40b646c8401205945e65fa8e6aa1d308fc978538d9ff21fac58091631c3238a49c68d20a133367c65090989957198c6528c2ca0bf341482f8caa9dff2f9c77f51d596e2475498f90e91dae0f549678434a3ab2f9c8ea50e7a1ce2f3c65e4d2986a234a2731ca692341310e6218e631e7e45e27f8ca111fe1414604390509997021c8b653298e363f728c4d1892321411e6e68163204d46265cd91889f2b3ec46934f3ba08205548214c8da30632347ee4ec1960239a47438ca3271b3e6c620532b88be380a96bc0d725ad4b8e5e88a1125c53ac68b18e29267d))))) (q (q (q (ReplayFast.packedGroup 6 0x374466b8eb1273634946dc8da117d63d3287bce811d622c045b891631c523e047c78c40a59f2f949674f819d621c6c6e28d9918ce31c43fd922f194a46968d28f8121ee31747a28669189e497287bc7b3002a43dc697939b22fd4e567fc8c3316e231049ca9302a0a3377482851c599b63b1a7c7cff917b206cc7324e6398ce36747314d83926e3ada78ccd4b1e3135266a48c32a05737543c2902aa71f389465952719f5649c2712ce251c413bb65ec8bd31dd9431663a8c7321892e1e9108b86a367447c78a8f8b241130066198c010f5e46ca613cdd304f6409a990cb011d623c5475e52819bae478c9408e17248e3a8a634c3c718653eae4a38c32982f294c61952bb8d7e30ca7abc2cd186545e642f8c32a44313346194d0b81ee30ca606cacf1865375e0bc8c32a38709646194ff98fd630ce6198ff9086a3abc8e18dd7181a342c94692210b1645e47ab85332576305c6348faa9baf396477e93d6a577162c8bc8f5724424aec60b8c691b96303468587b91bae409a7d5ccd11baa3eaa910cc172386342c6028c33086a3abc75a865b1e2a3a748b2908d181a3b1c91091590d124c84613938f184e30346858ec722b2360c7c791c49b07305c8e18c33086a3abc6c1915d1c9a1d2c72c538f96024e3c72c874b15c247647a08b6d17b227bc80087dd2226443c76c8e7506f6047a6c1cc17238630cc21a8eaf0ac609c472c8f3f1881309e6068d0b1d8e45649908689180a162c6138d831c3a31847948c0d1a163b1c8ac8ff9216e2dc46138689186610d47579113223a36048e28e65219236dc7434f298cd60dec08f4d83a16e309c9908d83223a3b6285bcc33086a3abc75a865b1e2a3fe45808f8b1d61432660b8c33086a3abc75a865b1e2a3fe48648f8b216d432661984351d5e3ad432d8f151ff23e2c7584c278b1645e47ab8c1718d2372c5e18c2716f24324779800b1e51309e5eb8c17186610d47578db7184e3a547d751c5986610d47578eb50cb63c547fc8f8b1d01305e6858c05181a3b1c60b8bd3008e47149bf8c17008e2f4c5d58c051ff24c3c2c58b711aa2473c6308c2f008e2f4c9fc8c61185e2dc466c804717a62eac2c591791eae470c6028ff9261e355c6ad8d6f216229c48a653f9a7f23e9c9c3809b2591473e70e8d83239e4474858866b231a46746ad8bf9229935462c58c17008e35446c18d571c3a31848e6911727f147360238bd3180a19ac1bd887c9aa32dc460b804717a62eac6028ff9261e48848e7911d0cd6179c43e820d06f62fe473a8d511f3d4dfe5808c33086a3abc7588eb50cb63c547fc8f8aa38b456434493210bce026c3358fa7238a355c9fc51c5986610d47578eb50cb63c547fc8bd3223a2c047c58eb0a29b453459892c899b32f4c66c4c17986610d47578eb50cb63c547fc8f389db319ac60286891f062fb42f35179986610d47578eb50cb63c547fc917917a63ce48bc8c33086a3abc75a865b1e2a3fe476c8f8b1f5d3b66685917917ae2f645e18ed9182e470c61984351d5e3034763915d184e393472c8dc30e9647145bc87bb26fe32a46858c0d17d24a328bcced922f21d0c8e690bd1ac2355c922809b22960cd481752459db245e43a18c0506f621f28e6ced922f21d0c602866b06f621f285ecff9186610d47578eb50cb63c5488e8b011f163ac276cc58b18c2387476c90bd186610d47578eb50cb63c547fc8d83223a2c047c58eb0a17b3b642c58c611c3a36148bc8743180a19ac85e820d0bcd44765b88d4f180a3fe498791cd22393b6676c9245186610d47578eb50cb63c547fc8f8b1f5d3b6661984351d5e3ad432d8f151ff23e2c7584e4d986610d47578eb50cb63c5474e9165211a39327d7cbd717b230cc21a8eaf1d6a3fe485b8f5927ad42de8b18e291882470c61984351d5e3fe460693d71f5e42da922c58b18c238749228c33086a3abc75a865b1e2a3fe479c52459b0a45e46778bd31756360c6028ff9261e273c9228174a2f3162c8bc51c38b16470c76c8f5722f31a443c191789db330cc21a8eaf1d6a196c78a8ff91f163b646e38e1323864c844108ad7180a30cc21a8eaf1d6a196c78a8e9d22ca42347fc8f5b261e48845a68e711a9e2dc42dc92e517b2451a972d1631c523ac476c8c0d1a163b1c8e1932122b24b9462092ef18ca32941a8934f2121451e8a3806f2162399c5ed90aca28f451c8a4914d20223ff46a58d451152418276cd1c31db230cc21a8eaf1ff236dc74353218b16164c1f8917998c238728e1d1c317a6162c8bc93211eae305c7fc8bc325ca30cc21a8eaf1d6a196c78a8cb926563e2c758532b98d2374c91f932b0f7532e67fc8c33086a3abc75a865b1e2a3ce28bcd1c317a645e44108ad7186610d47578eb50cb63c542c58c611c3a32e46b492731eae36149ba8dc51b8643f475e8b0122c6455c69089d320a54dd68bc8ff926e932e68bc8c33086a3abc7fc8cb923862f4c61984351d5e3ad432d8f151ff23ce497291c31e52002c7b9858b18c238746858bd917862b5c6028c33086a3abc75a865b1e2a3fe46068ec71726327466889f1195207846c58ffb21761c748ac8f8b22352e4e6cf8ca72386002c5ec8bc3186610d47578eb50cb63c547fc8f8b25ba458c6328b92997336dc743511ba2c63ac49778e29188e3102794cbd9186610d47578eb50cb6) (ReplayFast.packedGroup 6 0x305e60b9018a00b305c8025023981a408a82fd08f1eae417a92bcdd724ad42be8578c32a31330348c44c6f9ff231ba992cc0d264940b68168c32a1433eac8504d399a7230ca760cff91d8148a66eb92289ae735cc6194ff19ff23fc299bcfab266d35567d58d54a4df30349374e5b9cb6423a8dfcff9237d4cbe9978c32a73f30349cf50c1982e4302634cefd256230ca94fd29f18654cc69988c32a5ab3d5c96a52fba5f630ca91cd239186544f67d5913c99df375c6774f6b98d23daa90ccfab243132667d58c98a6ab3eac9aa5303a60630ca698cdd71a613ee67dc8c32a7473fe49d15059a0b230ca9dcd3b918653fce7d58ff29f9f375c7e75291a52230ca9e4cc0d27914eae7fc93aaa7973fe49e54f9b9ff23e6a7cbcff91f2d4e4e9c98c32a2f3306c6194f33a11e3ccc61952e99ff24ba2605cff918154b666eb92d8a48f375c923530ba61630ca95dd30d18654b0e7d592c2a4bf3fe492f51939ff2464a642cc0d1909441e7fc9106a5db4bb46194b53a66230ca800cff920014bd660b92f4997b375c65e52b3a56630ca95acc0d256933365d68ccd02e20b445a9520b9bae3f3a851d0a318654c7e98f8c32a46b48d46195231a46230ca778cef1211d3b5e76b908e9f8730347e14fdf981a3f7a70dcdd71c353c5e78b908e9cb3396477e52379f5648da910d22124153d9e8e18f66a41f305c9074e659ff239925f9cdd717e53eee6348fba9f073eac7c14f859bae3e127cfcdd71f3d3ece9108fb29e1b3eac7864f319eae3cc2843d2bb210d421695d9084a33b375c8ce519b9bae466a8c8cc0d2321463e606918ea31b375c8c6518b9bae462a685d2210ad53de66348f78a05f31a48174f219eae3c8280fd1c3203d407660b901ca037305c80d4fd79eae3f5a808cd0b2021402e8bc900a9e7f3eac08f4c7f9f56179a801cc172005461e7fc90009fff342c7ff4ffd9a163ff2735cfab1cd549067d5887c9d8f3eac2774feba2f23faa7f4d1791fd13f9e8bc8fe69ccf3fe473352a7981a196c8b391db254e39ba9e1cc0d111a4f0a667cccf20a14dce8d393729f1b3eac606842f179a04cc485811f231e37f46f3903ea0a32f947114ee3a36e3b8a62cc02f18b239a419f8dad22d931662b18c589dbb3b7482852a7a4de3d62617cfab0bce30bc2774c439eae35746ad8f20a44f3d648ed53e39ff24f8a847d08f1dfb3bf491992271882310c9538f8d0e363b1a953cefd2466489c62081b3254d489e62192271dfa4902913c0d71f19490662192411aee0cdc9135241981a49045e48c431bce31fc8c34c43a482310c79f8efd238a310463291e90ff6347c7c6906d1a3e3e349208d75178d41b68ed8d9f194641b43d98b3f002a471c6978e451ede06dc62a8e891b5e35b471a91f31a52369a5e3cdd7178e011c9144da79b4e48aa836cc431e7e471462091e90ff63194623906d0cd227c46278dcf1b3246d48d081a925ba36a47e24d1f98863cfc8e28c4123d21fec6328ca51b8a347c6cc922f2349347e65287fb18ca141c68f8f7d20da4e6447d87b327f6331c93551e99dfa489c77e924118e247a477e8c431e7e47146208dcf21024dea8f4cf8d1c56386472a8e94a10332946328d9f04e2370c840890318a241b43d98b3f23e638d47a651c59d8e3bf48e291db1b3e319c6e78c431b3206cc9538f8d194247a48db91b500aa431a8f4cdc913d647a2953cff918e249049538efd16e231bc70c8e551d2947a60d487bb1f8a31548f451c59ff230cc953924117963bf45b88e551d2a3a0492f93029d8f30cc92092a71dfa489c9c98e551d2934a63fd83511b3e328c6e48d291ec21ecc59f8903218e33447a652419dfa4f5a6c0cc331b022f5c9204da7979231fc97c4daf9b4e36ba9c7d203271e3b1a97ccc0d25f13df63fd8f7c98ff260c63f4c1f981a461c8c78d7921ee45641c985f123f94a9e58092a697c743dc8ac52eba2f23abc6868435223e2f7c5f192eaa1ef340c87b8d03183e471496f50f79e26335c763525d9f56375c3a18bd903664894964878315ee2fe46aa8f851a1248228d3cb831f25397e6348d851cbd31667398c591fc539de6348f79205e38146b58e76a27732dc89d524d97ae1a2492691a724da493492e868919aa305c70a915d0db2400c6f38f8b21ed469e60c91a6a2bb3e2c740524d982e49745eb8689180a335466b8b0116e238547108cb31f462f7c904924d170e400c6f983d50022379c7118da122ba38145e98ce319ce19cc8ff877f1a1237146e88c3d1c9a3abc7688eb71b3638047418ef523921022726ceb50cb63c547c5515da4da3e2a92ecc170d12335466b8e1524ba1a2460f8c1922ba305c5eb86891c2a19cc93690090db2400c08e8d211f16458a8aecf4523fd49767108cb31f462f7c5c1924d200602fc75f920ca01349b47c58e80a347385450891a29e8b3eac6aa51a79f56307c3398d5523fd468e7d58c0517b248945f6811e9dd743dc74091631c520cdc6208eb116022dc47c750f79f56385487b8d991d024824967845f18ce307c7758e2122c638a475891a1236a468c8d38f73035214c47a28d691b9a37248ff900924ba30346eb8c670ff633941a893d7178641cc8c48c4f24da3d6492d8f391a622d6a92ecc4103663c327a2ce811d622c045b891631c523d143fd8f8f18813d169678ce31b32)) (q (ReplayFast.packedGroup 6 0x43da99fcf971cb14e567588b0122c638a49ca4bd197aa2f4499f518da266458c7148c41231a13ac8118fdf00564e3a8dfd1631c5236ec6208e191ff221ec8b38db717aa307c5d293e2a3272e948c75207a40e458c7148dbb18823ac45808b6b1c32379c8c952079c32458c7148dbb18823ac45808b6b21ce064c9e692070e4643dc8df9158a31b3d648c691da993f36846688c9e9b7736ec87383371d621fec6318d99241237dc6d48dcd1cfe49c46dd4e7f9cb215248f68e7f086a447c8ff8b53179a2f8c4c592e71c1a488a5a9cb531de24ea459f9243236a3464703932e9cff0cdc3fd8c631cfe152419b87fb18c636648db91b51f8e21dc276836d17862f8c78b8145061e4ea43d980151c7e43ec76d907d20f63f8c6618cf7230939fe59f8e7f185a4ea46278bc31e2e496c5f14b53980a2d4c9c78691246d2f8e4c592e71fe60e5c9798be2a7531dd41879072977f458c7149209177e47fa62ecc631b9e31749d289f125ba46826fbcdbb21ce37dc87383371d621fec6cc93a924e236ea9d4ce590a921c8c9d4903306da49e26fbcdf724e239626fbc3371d62366458092090a9247b49d48e0708be0db46fb8e051a1610d476b8d4b00223cc47908d891e25342e8ff932f1a31472e89d8fa29f7f262c9734df78a921fec819927991ee3dcc76692791cfd36ee75a865b1e2a4f5c79c8f591aea2f3c5f9533f9b6e459a698c88d27734f1c8ac50e79c32458c75a865b1e2a348487391671b6e38ac79c50e79d6a458c69090e71eb23a849eb53b1a2c6348470c8e291d622c04620938d27624ee491351339afa35e4913516da26645b2719cfc11c6635a46e18d31267e38cc6e391ff1b76447c56b8df71e2a34d432d84ab1d6a3abc7df8f6a9a6334c475e4fbf804e1b9c75b8fbf1a093dae7bc8f6b0f064e3a612cb71180a353c5a7913b259231fc7738761184a472c68583411da938ce7198b51169e4cfc88f8ad7180a208495d85b91e8a2f647338d49244a46f49d18c2f17123ff4808938f0f962454454878320c13d1689d933f223e3d148b28e3325764a844108c051f4632cc91d8ad7194e310471490cf18e23b4c6cc871b26ba4ca48bd8bc3192631fc617938f1c423ee41f88783140e388c68291ff10ee3f4c6ea8d251b714d766cc8c6700161eac59a9243236a34bc68c8e0710ee4d746828e0507e24012719d23b16023d148b28e33211a4d1c5808d9100154d1e7ca933f254220847e08bd924e24d1c69c8de7262234227cacc7518e63e527a2d2711d7d4cfe7d991e324e23afa8cdd1e323363a8a796c56f08da3cb29a3cb6d230d48ee91d8bdf17ba4d1c99f923b234e3a7478a865b1d6a2f745f08bdf1e8a385c6a3930b24f94d1e682934723f6002c7a28b011b214d1e9a391fea477447c89d8ad710423d1491d8d691b8e47fc6aa8d850f0638bc817523ba476002c95092d69c5f2fd4717523b9602364299fcf4516024cfa816c3f1271d2efe88f8ad726aa2bdc9c78d55266e3dac3488335177e0fd48168fbb214648ea9a3c589268d47ee9858dc717ba2f7c6528de11fba42446f391fb1a0a29d42c4901ca6171ba43398f2c9a8f3abc41091ff11b24d1c6828d471d6e009c0699086a68f1b9c979901aa4fb371c5808ca5194e42448288cd118b54a8689d8fa310424a849698d0523fe4bb46aa4f45a2763ecc7d18f4525a644d48ff4f45a2762b5c4108fb31e8a035c6e38fb318ca49f46528ca71fba002c3d58f73268e371c6528fdd00162b5c7d98c6524fa329c7dc8e231b424b729a3cd19268e19a4623930b18b635946008e229e8b47fc7a28b771b0a1e0c9978d051cd6381c0e9835117ea3de48178e051ad240fc72790909f73362c7dc53a598ca4e9262dcdd518b52fee1568dc523fe4b4c9d34fc1a276482475891631f462c0471492bb1a4237147e08bfb23fe4b4c6eb93a71881375e7588b011cce3a025fdc8211d622c042069163257634847148bfb0f0648947c08c4097f748246aa4fff881a1b9c9768fff271e2fec50c8f78a26b44ec7d192a11a0a1a249768f44975b32945d68dc7194e3d4c0058c6522692f2e6f181b3230d446e8b18e291882319488d4ce997a632f2798cd4b1e61427e32d8f151d393cc625a8f30984f3bcc3dc8e7d2276309c84f8ce91baa41427e7cfcf1a0a2c045b58bcb0ef63eac7408e951caa3d5c6eb888d0b260fc49c7911f17423d649368db71d3a4bac9068c05170e3ecc1ea8b5b1c461c8c0c98d3a974334145e5877b174238348f44ba19a0a375c1f88593271e447c5f08bdf16022f2c3bd8f57111a2e8470a8b6b1f563f3c6028b871be60f5400891871c46379c48a8dd519a22bdc96c91711ee23b1c00587b917de2fc49889029210e3a8c4458eb7238a48328f4caf7259147160b18ed69baf2f2c6828af722793d5e5b589ef230d48c638e92309f9f34148ff877b25e6406657b87431cd54bee1ea92fa97432dac7d58ba11b8636ec6e29019241a34d47e78ea297433a049368efb1d3a48346e48dbf1741406674e8dc524193eae43d9106a3a700bc8e952339c464c248ff52639602158c5ad865b1e2a3a748b2827116a2498c62092331eb238ac7c952e3988238ac7c953c78436242c9c751c3a4da49bc69a4d7fa38635fa606cc0d278d46f68de8c329ff33fe497152259f564892964cfab2591) (q (ReplayFast.packedGroup 6 0x3c3c55590f71a0a468c5bb92d51a323be47684fcfa2c638a46208eb11f9e3a045c68aab27194eae2c28d0d17b24eac7404f87a6c23abc21a91631c523a047c38549188216144e88d0d1a0a14745ec93e2a06736646e6872320653e1e7c3920926c23abc21a911f1b3a3ac498f8b009b3b3b446ce8e0d0f0a43dc9aa8fea9b3b29746ce8eb11d5e10d47408df518e2458c7148ecd14ba3ac43318efd1fc53b36620938d1f9e064c08b8fe31d9a361a7f5cc05266e4e3a6faceaf1bea05144538d0d1d6e031c4df80911fd618c48054f87a4124d847578435223e44ec7d18eb11602458c66886cf27623bf47c38b31041a47b463386cf19a248247578435223e44ec7d191631c523ac45809179188240ac6198ed11b3a29a46ee8e6321f244a489893a9262d47b669091ed1e1e3b4487b8f1925aa3814682903718ae496a7c3c6cf1d0248247578435223e44ec7d18eb11602458c7c38e051ed63f8c6fa8145114e343475b80911fce2fd48428937173e34847f491ed0e4628f44298f191da13f9e0488e0520163f9c5cf8b99147a421480e80d31a0a14cc87b4f878d9e48247578435223e3ac47918f86a0571b3c3c2902b1fc6080c6299072986743dc17e8f189dfb3ac4580833f25fe4acc76853b198e24d848b18e291d622c042b1866303264c7c6208d2127623b446ee8efd186629a46ce8e811d622c049868c1b25622d6c6f993b29ed7447c89d8e0d0f0a43dc6aa8f6b0f0638ba837d32f1aa93e1e7c3903721ee38340a28d0d21423552839d073192a41ba883cfcf1881361e6ee8a5d27654bee6c392faa6c33ac4580916326c2348495d8e59220e38648ac89d1267e3ad47148c7118ce46f46e78eb10ac612bc6518dff1e122cfa8decc41271a46f270cd33f1d622c048b193611a424aec72c85631a8a4824883911f1d6a196c7148c711c3204746e78c671f6a3ac45808fab23793ed662085491f6a36ac6d68d691b7a3a2421a8e051622049c72d8ed7114e0b7453490371d9a4eca744d01f0b663a247378f591c563a1a8ded0591eb24f5a9b0d107267e458c7148eb126c24cfc75889eb1b924824883911f086a458c7148b0119ca31048de933f1d6227ac6e493cca37b39648de90e91dad4d868ac8c711c324d846208fab10f63a1c6db8bd527c62e94446918ea20f4cfc8b18eb1220e3d847588b0118aa3ac45808eb522c638a49c9933f1d62441c4e88de1095e328c632911b167e373c784539398824e4c82c8f5927ad315695d8e589ec334846e489eb279a39648b18e2919ca375c6204ce59d6227ac6e48d9f095e0d446518c6519ca3d843d98b3f002a31548e38d2f1b5e38d46944f099946158c6cf8e351e113e5e5e68af725913eae7588b0116e228447d58e80a20f441c7cb523590f62f5491a93e3271e2e941c9918ea20f4cfc6388e191d622c045b88eb50cb6458c7149107267e31c46338dcf1c323ad432d91631d622c049b08d211a8a4aec72c8fb51b7a372c87b8d7f0b6639bc7448e871b763d62883cc4110f628448838e871b6e416491a8d211b3230349c78e050726305a7dac549194609c46cf8fb518a631448bb87bb078a39f48db8e350976431c668874f26f23d327dac549194609c46cf8fb5212a2cfc10191f3120638d465f5361994609c46338dc91b324d8419b8c5518a247ba7cbd33f1f2e36dc5e88c5d1d622c048b18e2918822dac7c78e1898bb3864758916318ba34846318ca31d6209c4682843516024aec72c85491ca2314c628830f1e2e397c7438dcf1b3e458c7148eb1236e431c5e68fbf0e9e2f8c7068dcb26263b0272fc7bb1cbe39ca728c54918c6328c6e78e511f6a43dc8f98f671ee9397e017922a9ecf0f5491c4bd1971a3a0262cccd10d9e31627cbd33f1f2e4cfc75a865b22c638a47588bd1267e458c7148eb11ece397c7988c5d18813d9e7028f6697a32f446388e191b32303462e8c409f2f31c48b18e291d623e5c7028c1f1c0a3d9c7988e5e983f310462e8f669f2f38648b18e291d622f444f58c5d18823cc45ea8d05086a3a1c7cb93ab1306396478b8c1f1a7648aa606ceb113d637246068e6f0e8e06dc82088f71de645d470693c724492f468b18eb11602353c5a792091a4249a46bb8dbb16e242ba6ddd1631a4231c47158e189e6313ac7404e5f9c0a3ac45808d05086a397c76b80111e62458c7148e8118ba31045ea91bd1cb24e3c3918505183d31766cc8dcf13d6367c6518c63066e31748f9922aa4d3458c690896924d13d9e8b18d211aee3ac45808d451ece49a299fcc71267d397e8ac8d051c0a26ec0b181a31cb243dc72d8e5f081a034c9c781bf1ef14cfe99f91631c5236ec6208bd11d622c045b590e71c323ad47cb8e592606482c70c91631c5236ec6208bd12606052c9f190e71d622c047cb8e590326497c99f8b6b1bca3ad490493c918de35746b48d5b226637f410693cd240e417c47b8ecd1a25482e7ac91db24164ba47328e891bce37f46df8f3324463f3c21a53039d6238648b18e291b7631045808bd124be2dac9818eb50cb63c5479c533fa2c638a46dd8c4117a2386499f90e722c638a470c8dbb18822f447068eb1272a459c75a865b1b6e30347378dbf032646fc8b18e291b7631048738e191d621e14748922b1ff221ec8b38db717aa22348c993e2a37f4f348df9159231a) (ReplayFast.packedGroup 6 0x31fa80cd1ff1c2a1a2480c515d9d6238547148c050d1231fc5e1915d1e2a196c5ad8ebf1a1218440179039242545765c1915c98f731ec8b04ccb9bba332a714ceb11c522fdc719926d15ae3014410927b185e31fc10d938f223e3ecc8cd91e31aea3a8a5fbd05110422fdc8ff840d1c5238cc9368ffd980a2f5c0958c7e97ef38a478a865b1d6a38cc6e58b1724da2b5c602882117ae3b1c63f8bf71c2a22346828b571da2290c7fe4e299d6249c47c55163a2ca47da5c0cb8123613b865988ec6a0732b846458ee120713a5674a8eb19d622c048b18e291f0e31047408b6b1f1d3e1e7c380d71f0e45e421a8eaf1d622c048b192bb1d0231947588f87194e32948b19179086a2c043318cab167e005410191f325fe34bc71e8ed7002246d48ac92d5200a371c81990d71ea634848ea908ea00b14bc34492f3253e401478981272486348295dce5925763e046905159987645628dac2031c7a2cfc6328ca5194e21dc8da8dab1b664b5c71a90cca2b345647ba923921ed30ee61d922aa19b15bc23690cca2f33e1c8b191791a423e048b18e2918822f647588b0116d6378c0d99186a2f3378c8b18e291d622c048bc8f571a0a12bc6a2517998822dac8bc8bd91662461a7abd1631c523ac45808f5718823e1c06b8d449eaf2f643bd8f569bc7458c7148de318823ac45808b711f1e3a026f1d1631bc634847588f87227648247d18bfb1b8a379c89a93a69bc7379c8b18e291bc631046a2ceb1160235145b890a31d622c041ea8ce91c4637cc7c38ca51f82482488f913b1f463194598887f19a241bc91990f71b8e4b4c6ea8fdd00161eac7b99171188e4b3c3348e02a59f371c68c92cf1e02383472c8b5b0cb63c5499090fd1d7a300c5e18eed1ea631940058f73188e1dd41a88d0d1a0a0fc464c4c039a9e44ec68c8c03259e499c6d08cc116e23b9c5b891631c522f2c5d68c40a05b164c816507397ea40ba7c3cf8722c641cc6908eb1160236ec95d8b5b27ae3ac45808dbb16e2458c8398d212412353c5a792691aee42ba9ebcf5927ad36ee8b190731a423e1c6dd8dd716b63d647508b771be64d8475784352412447c6aa90f722c641cc6908e291d622c048288f9b25863ac2750cea123b54b0e6518cd1261135569b08eaf086a2ddc9049355166235527cdcc411f363a025bbd0731d622c048b18d211a8a2dc48514dd7a0e63ac4580916325763482839d3611d5e10d48398d0522c638a47c38dd716b6196c78a9209223e2ddc87b92c3246a4d84757843520e63414904911f0d122ddc87b92671f0e375c5ad8e0d162e3a9a91ad2350d12301475784352412499c6688dd5223e44ec7d18eb1066e38ec823916b1c2a021c768852f1b364a74926938f06f644f2823c3370d123abc21a920924ce33446ea8eb11c76001c8b5904706da3b448d68d9b1a3148d66208e81246a3d649eb4e3b98ca1fec73e8e3b1e064ea468687611e72011c5e992c8a5874d8475784352412447c8398d051f071a245e68af71f06301434492c29b370fc494f4b77a6c23abc21a920924ce41cc682913b1d622c045bb92d51a323b446cd8e0d250d366e9b08eb116023abc21a90731a0a4b547688d9b2412447c89d8b77271e0cd450c8b7122c638a47dd8f791c0a1dfc75b8adb20864d84757843520e634143bf8eb71d622c0496a8ed11b364824933913b16ee34646ec8ccf223e49fc6df8dc9254e386c36e80871d0604fc7758ec4a54f4d84757843520e63414904911f22762ddc9c78a191f0e375c5ad865b1e2a4a9c79c5043a0864d847588b011d5e10d48398d0525aa3b446cd920922762ddc68c9267035238dc8245043a0863cec6f38c4121463fc47408ba721814a1e6cd8dd90dba4a1c9f882d71336068c76e50499bb21b740439048a0e73e1c6eb8b5b22c638a48398c4126c23abc21a9209223e2f646728c05036648947cb8c2f271e086c7ac93d699cb4d847578435227648247d1911f22c638a48398c4119ca37348284ce59c2a4b0487b8743244941ce90493611d5e10d488f913b1f463ac43fd84af20e64b0487b874319ca262c632820d1a1a4cbc9d48d1924862cfa839d3611d5e10d4904911f17ca388c2578eb10ff637341a88ce5131634341879073167e3dcc31f911f19a208348dd8d19259e4cbc4d692b721ed33967c38dd716b63394753cea717ae2f4c9134ea7980a3e1c6eb8b5b26c23abc21a9209223e4b2463f8c2f17f24e3c10d8f59233a476a6e6ce0d0e8643dc6e68dd50676409c3dc80071d4e44026ebd20926c23abc21a911f22c638a47588b010b72375c62087fb1ffe4d848b18e291bae31047588b0125223ac43fd8c651b9a4e72948ced11a964a427ffd0f71ffe34149778eaf086a482488f8eb1160216e487b8fff1a0a103489d8fa319662efc4108f0d1aaa388499890a1184a3b446868bc3251d3ffe2428ffea73b0cdc9ce4f87a6c23abc21a8f8720a13f4e43b8fd29f073e0c9c74f87a6c23e1c7e78eaf086a12bc6828eb10cc6379c904911f1602458c2a48e81190e320c19b8d211a8a361c768801125aa14bc09390f718863c8c80f875b1b05361e88f8d87250e1e1487b868901463daa7e7ce8126c23abc21a8f871f9e1b3c6688de722c638a462093ab2412447c89d8eb11602321c64193b11e1e3ac458092b318d2361c7684f0f9a42)))) (q (q (ReplayFast.packedGroup 6 0x3a8c75f80471aea48a281fcbe920a132d674a8e551c5232d481f8b5b1eb2341c74a8cb51caa38a481f8b5b1eb2196c78a8e9d1f764dcc88f93c71c1a46ac61b91fe9a0f2f946834fbb9d2a32d472a8e29207e2d6c7ac8fbb17d2414281fd03f1e0647fc8e98cb50e86341c7fe8b31247140fe758903f196a49b47c54f03a26a3c0c8e98dcb1ee2414281fcf0323a644d481f8dcb1ee2414281fcf03196a47fc81f8e45002a2f343a19337223e47dc58085631da24bec8f48fbb036647d462084af185947de8ff903f266e447c73e84bb1e0627448fb8ae111763b2c828503fa3fe40fc88f9337980a1d0c99b9355271d40fe8ff8f0313a240fc7688c58a07f47fc8e98cb526e63a7493687431a0e48e45988ffc98b331648284ed1960232d45e18ca30e8647a497d81b31f7647d462051f7a6e63a745c191f71e2a196c75a8cb524da47fc76891d305ba40fc8288cd11bba45ba81fcf030bc210a489a89d104a240fc6f3812b25693b4676882fd1dfd47de8fb8f1b18f535ce3488d729e0734147818c7f196a469c9368d05196a3c0c6838be920a1469e7588d051d3a3e2c8d38f83223d3c0e65a91ab1fb931fe74a8eb118fe3c0c6518cb51caa38a47ee8dcb247e2de43a58b5b0cb63d6478a8e9d1f164f0c8b14fdd9d621a247ee4c7f9d6232d43dd8c7f1d2a32d472a8e29227638348e98f89190d31fe3448c7f1b963f7263fceb1196a1a246028c7f1d6244d465186891c8a005477987b90f7646dc6328cb51b3e409c7028d8b1d2a328c65a8e551c524bd49078de71eb22da45ad4d8ba23e3e0c7c5926d1a0e362c68c927f1ba24e127eecc0518fd321e5ad91ff0d123ff47ac4c7fa3fe4bcc3a18c7f1ffa2f349368f8aa04f409c6ea9050996b367c6538ca1196a1eec8db8c8718ca431c6689050990f32d43dd8c8723563f7478590509fbb3ac46508dc3196a3f746828e2916b6196c78a8e9d1f16469c7c1911ea34f4dcc8d391069fbb4b4c779800b10863f7265acc872356370c65092d3194e367c89d923f196a2de49189283170a42448c18c5b20a1460e8c193ef19aa42748958d951ee2414284ec7b9213a33d48148dd520a12e165c2911f1a0a3e0c5bf5091994e319484892dd00152e1668292d31942370c64391ab247e4a0c5bf8b791c522e149b98e9d1e2a196c5ad8c8b0e96405c3448d04a02f2f345c1901722c247dc7ca8b6d13de4002941d2830f563232918ccd120a1362e6c5923096ff3ac464391ab1b8632845bc923f1c523e2c75f8f1516fe459432d908d16b61d2c7ca8b6d1f1e31e266accd51ba6431446185c122fe2b7481451ab962e4142643cc8717d24142643d1ff1b8632846cf8e2319a24b4c6538c6725ba002c7ee8de71086321c68291ab25da34645ef8bdd12f61a2480151ab9bb246aa683ceb11a0e44f46828c051f76388c89a8e2919a235e48ff8dd51b962d5c5f68f71223e39645ad8ed10cb64a7c78a8d19271e3e2c8b6932709ca0dec4858fc30fc645c47c68f3f1aba356c6f98e05041a3c827b8cdd519a21b3c2998f709af330146bc91910e8604ac61b9241223e2fd49b9902f1d3a362478a8ed11a552fb66e58dd5226a38a49b98e9d1e2a196c5ad8533204e3c2c2e04b579b96388c683913d1a0a44d45ab513d980a44f27ddcd071c4644d47dd8bed1f76341c8c88eb11c4638a40178b5b0cb6301478a8bd91f152fb68ff8b171b9630145ab8d05227b1a24446913d17da31fa8c8cd791c4644d4602874302563ff49209191207237f45fa8de71a0a33446658f790bc21f8c83a4fbb9a0e388c7148fbb1c1a2c5c01791ff1cb204ac6bc8ed1180a49046c490729f772c045b88d07180a3eec6838e231fae30647118d071fae2bdc74a8dcb180a38a4937913d1e7e34140d98b31041a498c69e8e5916b63b4432d929f1cde309c7834c1998323ac47118e291a7a2d6c32d8f151f153eee8ff874302563ff49208b3117ea3eec8514fd79b962c045b88e29111a086c4858d05271e34f488f8e5916b62f74768865b0022309c78a92211cd23a740d98ca3234e310269ecdd51a79309e6ea8cd1226a1eec613916d1c0a34645f08fd6a617223489e4bd9825648da94fc21b253d341e7588bcd17ae49b47c551359d2a3ac472a8e2920324b4c89a8d071c462f0c5eb8bd924f63d6477d926d162e372c6688b5b23623a7478586cf22ca1eec984908d2615341e80c8e151a0e3062985cb790e963e52969d01925a64c2c8e5513597d241425a7ce551d292d468d88eb50cb546c65bf8f151d392dfe5bf8b5123612e065c08f151d392e065a78b809833341481c8bed2279406675891ff20323ad432d8f1518323e2a90ccbf92431406675891ff0e86385480c911f226a30548ff5135986e44d49368f8a986f30145eb93251ffa49041068c37265e4e3a60ace15180a48da80cd0191a0a47fc60a8c199c2a301491b4c15982a30649c78e2923663cb45c189d120362f5c804501ba036474c3a18e15180a2e0c63f9241166248e47118bf519a21b3c6b586cf19a2474c80485631af239da6b5d3731d3a49b46bc9191205e379c6b58d8922e2398c76851b396b6196c8d9501b9d621d0c70a8c0524f649045fc8f851a1140668ff901917ba38545ef86892036028c3a1903917a63abc3bf8eb71c0a2f9464c8e2322ba343281ccc050d12) (q (ReplayFast.packedGroup 5 0x35cc9c75237980a48da5ebcbd72615413e8278be92455480e48592029b6f39f484d52038436480a757ceb50cb63c547c54bc19d5e2f0274aceaf1b6e3a525a8cb511f613ad67578eb49d633af47584e299c523c5a72cceaf1cb139be7378e949f173e2c75852df9d5e3ac475a865b1e2a3af266bccd719b64b7a8b1ceaf1d6a196c8b18f151d3939a67578eb11d6a196c7344e219966336c9a98e209fc7158c0a285851fc53b8e3a78ee29cd33c547c553099b3e334458b93091cd23b8c3dd4b5196a23abe7578e29886a3ac47148cb5226a2d6c32d8f151c363af289ad13523fe32d480c911f26e633bc751511f9d6244d48ff8cb5223e4cdc8138d09180a44d48ff87431afa2f4c7cf8bf924814066758913523fe1d0c80c8cb5187a2c046388c67180a4bec71192191706495c92e91df0a9232947ee927b1a0a30e465e920c994b373c65280d723e6311a90cd219223d32f665e8ebd1a122f6493652199d62301489a91ff196a4cdc8138d0917a648647c25027a26a47fc3c18691271d386e758913523fe386c7c55135a26a409c72a8d0524da3ac465a8ebd17a6011c74e9039205a447c8ce91e2a04f3ac465a8e29204e2d6c32d8f151d7a39546828f8b0d12011c7cb50279caa341481387231d7e3b1c78585c11d7e409c3ad862d0e4638147808dc725a639546828cb51c4637548148f830d12384488f8f9717be2f849408bf1210e2dc475b922100223b5a785cf011e164142763ccb51f061a2488f928116e20f549104ebf9d62409c3918e551a0a32d43448c051d7e34240238bd31d8e40e45fc902d1f3e447c6bd9212a04f3c046e392d3204e170478590509cab3ac489a8cb51c52395475e8f1524da196c9698dc716b63c047b890509cab3954023919d97a62fcc8ce8d5b17f22dc46028ee12145395674a91351caa38a477d8e291702371c9698f011ee241425c0cb5b0cb62c045c091b11e2a3a748b2908d1ce2329c75891b117023c5474e9165211a39c49238f8a994f458c5f28ca69df73d649368efb16b63a745c091b122ca478c84691cb1ce24b045f28f011c463dc43ca8d6917a6462a653ce2319a21e546538bc3008e4672653cdc7194e316c9f74c6598ca0d4462351359d6232d471491351c1a3c045ad865b1e2a364c75e51359d6244d46f88cb524f638a481f8e23227a34146838fbb008e3af46848f150cb62d6c7b88d3d1b824dcc8e193c7223d3eee758903f1a0e37c465a927b227a34147118c05226a38a47dd8eb11c5235d47cf83a324523e2c78a8d350cb637047b88b5a9f773af46848f1515ee196c9208b5b278e34f49b9911e9a0f3ac46f88cb524f6) (ReplayFast.packedGroup 4 0x4b8c5f58b0116e2353c75a865b1e2a3e2c5e48e9d1b9227ac6c0904f17d634c4095821b12164bc419d91fca09f49bc7378f9d209e4e7c5eb8f93133231042b3918e9f3b36645558f9d1fa531e675a909f18f131ce6398bc116a2196c954908c9fa736647e94d319a622faa8c4cbeb13062f246cc8eb50cb646246b68e6f2736379c6988c84a3132fac8c492f927714e7e5f5904f111a4e7a971cbeb1d6a196c95492e3219e48349e58c40a5c72fac82c92e297d72fac96c8e6897d731d46398beb1d6a2d3c5e68e591d6a196c9388f151f152d3e5a792df1766425c8928f59199a373c6338ca1193e4264663909a979b2f3475a865b1e2a3e2a5e6cbcd1d6a196c5f58be51e2a3a547588ca11b3e38846688ca921961eec98293551cdd367e6e78c671b3e328475a865b17ca385465b8e3519521eec98293551cdd385670a923699a3373c6338d9f1942334401793970f7646dc8634bcd979a3ad432d8f151f152f365e68eb50cb63c5474a8eb11b9e370c6508beb18ce301466b8e151a0625fc9848db7247d30166e78d9f194230147f98af7248238a470693970f7639f477184bb1fc5335e6e78d9f19ae38d44bf87bb247d38566e78e151b8632849f0928d00164c2498892f31086413a659c02b037e3894659538fa1962cfa9aac74326aa))) (q (ReplayFast.packedGroup 3 0x2db40d98c6e9d6b3ad432d8f8b1e2a3ac27c5cbeb1d6a196c78a8f8b1d3a09c46518c6724de2fac1388ca318ce04ac9018d310436242c1a884af1f3231948fe9259271d49be9378ff31cde38a46de81b7061e1dd4718538f92064e3a74ecb011d6a196c78a8e9d1f164b8c5f58b711d6a196c78a8f8b17923a746e489eb1f3a2fac6598d311a060cec9784f9da4de39bc0db8f9d1f262fac75a865b24de39bc0db89eb1b9238845e4898323124c9447b81a91a063bcc7c491749f273e4c620939b11ee3bcc8ba8e0d24494e6e5f587471b322c049cd90411bce302c8118e590e46340a5b8cb011d6a196c78a8e9d1f16) (q (ReplayFast.packedGroup 1 0x2faa6baceb51aea2faa75acbeb1d6a431459f8eaf25be36446338c791c56458c6cc8c7519460cdc47093a5234131d663a8beb1d6a3abc63c8d2718e6) (ReplayFast.packedGroup 0 0x1aea3ad45f98eb5179e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040042000000000020480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040042000000000020480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,34,58,66,77,103,106,113,157,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b56,b78,b81,b87,b93,b102,b120,b121]) rfl
