import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 72019286777859)) (leaf 4309361)) (.fork (.fork (leaf 4424177) (leaf 871577492225609516479219892256)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 141304224686305)) (leaf 4407799)) (.fork (leaf 136904298930329) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4374837)) (leaf 45501833335)) (.fork (leaf 136905641205941) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 443777786579)) (leaf 470758843163)) (.fork (leaf 841863304062539150880236142612) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 43891023967)) (leaf 52229017165851)) (.fork (leaf 53205321) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4292893) (leaf 1109271653573455062323789299776)) (leaf 4571537)) (.fork (leaf 105015642808479) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 5218508)) (leaf 133605897429091)) (.fork (leaf 911196409186092210184164016208) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 135805726941411)) (leaf 822053845287149898848545570828)) (.fork (leaf 455456154355) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4374811)) (leaf 4301323)) (.fork (.fork (leaf 54663675) (leaf 4456849)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 96211495673871)) (leaf 4571547)) (.fork (leaf 4424133) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4538765)) (leaf 114912455172233)) (.fork (leaf 137997233119323) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 53926305) (leaf 464584073995)) (leaf 132505178595473)) (.fork (leaf 70926889525345) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 133605898084451)) (leaf 124808194449539)) (.fork (leaf 444985893593) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 5021876)) (leaf 473980461859)) (.fork (leaf 1030033819615609698666218127392) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4538849)) (leaf 53330676293649)) (.fork (leaf 4235779) (leaf 4243813))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 56515293)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 42280214599)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 585)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 673482905652448238364382052364)) (leaf 111610833232003)) (.fork (leaf 4325697) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1163730740281207899548793618518)) (leaf 69827243532351)) (.fork (leaf 4440475) (leaf 42414448713))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 69827109511223)) (leaf 87421577486363)) (.fork (leaf 101716973494325) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 708149458509379421723259224078)) (leaf 137997233119347)) (.fork (leaf 4473321) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4342101)) (leaf 26939175854089)) (.fork (leaf 140204578824383) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 119311307448473)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57729796874249) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 4506083) (leaf 4489631)) (leaf 4243739)) (.fork (leaf 106114751783085) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 140204578824415)) (leaf 53778831)) (.fork (leaf 51407077454) (leaf 4227441))) (.fork (.fork (.fork (leaf 53598585) (leaf 123708011454617)) (leaf 4391251)) (.fork (leaf 68727597867061) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4522453)) (leaf 136904298930377)) (.fork (leaf 70926889607261) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 48453926946) (leaf 132506252353737)) (leaf 1119161876109595754168954421316)) (.fork (leaf 141302345244833) (leaf 48933703852041))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 139105067032699)) (leaf 911196408632676376074215096368)) (.fork (leaf 4276505) (leaf 4440451))) (.fork (.fork (.fork (leaf 57285435) (leaf 141304358904033)) (leaf 25839664226311)) (.fork (leaf 48856629288) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 454113813233)) (leaf 4473241)) (.fork (leaf 25840603750407) (leaf 58384765))) (.fork (.fork (.fork (leaf 4587973) (leaf 931005867666333557036501762104)) (leaf 43488321625)) (.fork (leaf 1119166712108040132263515553860) (leaf 4489709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4391293)) (leaf 66526426767385)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 980510172086854270676569718796)) (leaf 4489627))) (.fork (.fork (.fork (leaf 460020114175) (leaf 53332287299657)) (leaf 85214231765019)) (.fork (leaf 4342091) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342749209)) (leaf 136905775440087)) (.fork (leaf 1168683104938148213610415063128) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 643)) (leaf 136903762026697)) (.fork (leaf 4555201) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 39058595863)) (leaf 464718308107)) (.fork (leaf 469013799703) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 137996964618331)) (leaf 4210991)) (.fork (leaf 100617059360903) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4489713)) (leaf 4260177)) (.fork (leaf 141304358969569) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4571585) (leaf 437468783299)) (leaf 141304224751809)) (.fork (leaf 713101822022495500225963294736) (leaf 122610110881991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4456951)) (leaf 136905372803303)) (.fork (.fork (leaf 130303739125805) (leaf 841863304062557166928214392852)) (leaf 5021748))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4571575)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 57990033)) (leaf 123705863954577)) (.fork (leaf 44) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4440523) (leaf 47380054034)) (leaf 97318390243373)) (.fork (leaf 665) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4473337)) (leaf 53332690001951)) (.fork (leaf 58203051) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4260209)) (leaf 139105067180253)) (.fork (leaf 4210975) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4358445)) (leaf 469282267927)) (.fork (leaf 693292364427837485998026178580) (leaf 451160662759))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 70922862534689)) (leaf 15976151900248694787)) (.fork (leaf 114912858284177) (leaf 123709622395033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 53332555735117)) (leaf 54303183)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4489665)) (leaf 58384727))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 58219437)) (leaf 99513654485013)) (.fork (leaf 130303739076653) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 44531361898505)) (leaf 1084509830362490931464203714614)) (.fork (leaf 48051224604) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4465183)) (leaf 46440415236)) (.fork (leaf 51132727140365) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 47830836387863)) (leaf 98)) (.fork (leaf 124802288099427) (leaf 4506087))) (.fork (.fork (.fork (leaf 4325757) (leaf 134705544192197)) (leaf 4505997)) (.fork (leaf 16079734143533146123) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 1218209169838954549289179250796)) (leaf 87421443301511)) (.fork (leaf 443643552467) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 51129505521691)) (leaf 106115691372703)) (.fork (leaf 1129071441495703231432567619656) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 16084238292916330507)) (leaf 68725718556749)) (.fork (leaf 42334217707533) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4563499)) (leaf 95115071070253)) (.fork (leaf 141303956250817) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53286355050)) (leaf 4292939)) (.fork (leaf 1079557465668652625655670014100) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 4424185) (leaf 130304812884013)) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 85222151577731)) (leaf 4588031)) (.fork (leaf 647) (leaf 56711925))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 106115557138605)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 53221707)) (leaf 985462536780692576485103419406)) (.fork (leaf 4588017) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 1262776220732490710621275799678)) (leaf 136905641074869)) (.fork (leaf 615) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4555259)) (leaf 122606352326811)) (.fork (.fork (leaf 132503030849709) (leaf 33538661785629)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 136903762043093)) (leaf 66526426882133)) (.fork (leaf 4374813) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 109411541508227)) (leaf 443509318355)) (.fork (leaf 57662313) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 4587983) (leaf 4268551)) (leaf 67626341195803)) (.fork (leaf 4243835) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 926053502751125314043747418166)) (leaf 132507192058031)) (.fork (leaf 4358513) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4243787) (leaf 990414902064898750246649167888)) (leaf 911196409186092209084383756336)) (.fork (leaf 445388595929) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 140202833862863)) (leaf 4260161)) (.fork (leaf 131403384741935) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 633)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 140200686117023)) (leaf 4325759)) (.fork (.fork (leaf 4276601) (leaf 4506065)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 15971647750865510403)) (leaf 30238650343447)) (.fork (leaf 128108608643271) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 62127843434573)) (leaf 4342049)) (.fork (leaf 1247920940039705221736103870584) (leaf 4571545))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4571583)) (leaf 58384669)) (.fork (leaf 136905372803273) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 451026428647)) (leaf 55253571)) (.fork (leaf 44535388905489) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53025075)) (leaf 4440493)) (.fork (leaf 583) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 72019286745091)) (leaf 822024830477183337389646970892)) (.fork (leaf 96214716899371) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 140200551833759)) (leaf 476799378221)) (.fork (leaf 4424161) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 53385567)) (leaf 5014110)) (.fork (.fork (leaf 4374801) (leaf 109410601984131)) (leaf 4276563))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 445120127705)) (leaf 134705544077493)) (.fork (leaf 137997098901619) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 114912455614661)) (leaf 55646835)) (.fork (leaf 99515801968661) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4571543) (leaf 57629541)) (leaf 14844816416771)) (.fork (leaf 4276533) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 51132727140421)) (leaf 1247920940039705215139034103928)) (.fork (leaf 461496689413) (leaf 4522493))) (.fork (.fork (.fork (leaf 4374829) (leaf 97318389293101)) (leaf 871577492225609516479488393296)) (.fork (leaf 85214097530891) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4243741)) (leaf 51944013910)) (.fork (leaf 4325729) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 141303419248833)) (leaf 123709622067353)) (.fork (leaf 80823433846787) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(monoC true 16 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 70927023743041)) (leaf 138005018599603)) (.fork (leaf 4473317) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4506097) (leaf 577)) (leaf 250)) (.fork (leaf 4407711) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 127007486189767)) (leaf 4325661)) (.fork (leaf 134706081079523) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 836910939368709853920291733522)) (leaf 55433817)) (.fork (leaf 1059748007188411278803332268172) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 124807791796355)) (leaf 105015105675311)) (.fork (leaf 4522423) (leaf 70927023743087))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4473303)) (leaf 31339772813337)) (.fork (leaf 123709085196433) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 625)) (leaf 140200686117039)) (.fork (leaf 122609976598687) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 7129)) (leaf 85221614641283)) (.fork (leaf 55401045) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 100615985504407)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 107211712913411) (leaf 473711993635)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4424089)) (leaf 55958169)) (.fork (leaf 464449839883) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 66526963769429)) (leaf 4440573)) (.fork (leaf 1134023806189555049689116655690) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 140202699514015)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55530505150469) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4473305)) (leaf 54876693)) (.fork (leaf 4227457) (leaf 4342113))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384737)) (leaf 85218258313243)) (.fork (leaf 11545476112387) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 67626072694811)) (leaf 130304007577645)) (.fork (leaf 4407767) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4292941)) (leaf 119311441764553)) (.fork (leaf 4342093) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 7147429601283)) (leaf 4456887)) (.fork (leaf 4243837) (leaf 53002939))) (.fork (.fork (.fork (leaf 42817151055) (leaf 85221748859011)) (leaf 55056939)) (.fork (leaf 110511187435657) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 4489645)) (leaf 53332555767885)) (.fork (leaf 140204578660475) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4538779) (leaf 125909316690019)) (leaf 4309293)) (.fork (leaf 123710025212113) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 26)) (leaf 52822711)) (.fork (leaf 141304358985951) (leaf 4555265))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 12644987756547)) (leaf 4473301)) (.fork (leaf 4424129) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4292989)) (leaf 123709622509769)) (.fork (leaf 53823291506) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4440533) (leaf 54499815)) (leaf 55827081)) (.fork (leaf 4227373) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 141303956250849)) (leaf 53331750395977)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 55531042086981)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4538837) (leaf 53332287348821)) (leaf 52231030431771)) (.fork (leaf 1158785629363652716749034520660) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 35738356146207)) (leaf 35737953542169)) (.fork (leaf 990414902064898750246514917392) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4407775) (leaf 140203907735783)) (leaf 4522465)) (.fork (leaf 48934106505241) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 881482221023039860632889884708)) (leaf 4440531)) (.fork (leaf 70927023349823) (leaf 55777923))) (.fork (.fork (.fork (leaf 4588005) (leaf 4440501)) (leaf 53331750412365)) (.fork (leaf 655) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 14844950634499)) (leaf 629)) (.fork (leaf 136905775308983) (leaf 466194883345))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4309321)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 55974555)) (leaf 99509627953173)) (.fork (leaf 623) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4522395)) (leaf 4596271)) (.fork (leaf 18143888236565) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 55630449)) (leaf 45631544647683)) (.fork (leaf 53008689) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 122) (leaf 1158785629363652716749034913876)) (leaf 435857973953)) (.fork (leaf 52883652708) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 134702859460661)) (leaf 56171187)) (.fork (leaf 53795217) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4456857) (leaf 46173003905)) (leaf 4456945)) (.fork (leaf 58384761) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 822053844696854088489839919116)) (leaf 931005867666333555936184696888)) (.fork (leaf 53332555767837) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 53565813) (leaf 85218258296859)) (leaf 472369652513)) (.fork (leaf 434515632827) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 95118829920301)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 88521357598865) (leaf 657)) (leaf 4538755))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 62126769446957)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 139103322218709)) (leaf 87420906365063)) (.fork (leaf 106113677861009) (leaf 54729219))) (.fork (.fork (.fork (leaf 54352341) (leaf 58039191)) (leaf 40133315338247)) (.fork (leaf 140204713140347) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 441898509007)) (leaf 4587977)) (.fork (leaf 53330676293661) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 46734412161093)) (leaf 452368769771)) (.fork (leaf 1188499817268455153417153937504) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 66524279136309)) (leaf 46843117578)) (.fork (leaf 57105189) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 118207768879239)) (leaf 122606218076311)) (.fork (leaf 635) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4522393)) (leaf 141304358985975)) (.fork (.fork (leaf 123709085573265) (leaf 55089711)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 70927023808609)) (leaf 56892171)) (.fork (leaf 52212482138) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 443375084243)) (leaf 439079592649)) (.fork (leaf 4243795) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 29139004465157)) (leaf 4301323)) (.fork (leaf 85214231748619) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 990405230067978467210733617168)) (leaf 98416693764227)) (.fork (leaf 4489679) (leaf 53746059))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4505991)) (leaf 74225826193411)) (.fork (leaf 99517816021045) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4325753)) (leaf 67627683438675)) (.fork (leaf 53332690018391) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 4260113)) (leaf 1242968575382764907674482425974)) (.fork (leaf 792339658304644129070137081888) (leaf 13745036271621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440541)) (leaf 139100905971885)) (.fork (.fork (leaf 56548065) (leaf 138003542139035)) (leaf 55024167))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 2163392811492445440261135065858036871672676356)) (leaf 53942691)) (.fork (leaf 114908697059465) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 70926621089889)) (leaf 4407783)) (.fork (leaf 464852542219) (leaf 53401953))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 138005287166179)) (leaf 463241732871)) (.fork (leaf 593) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4506059)) (leaf 48934106603603)) (.fork (leaf 1010214688548219814063071363096) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4489723) (leaf 138005018534011)) (leaf 136901614280857)) (.fork (leaf 70927023611969) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 107212249784323)) (leaf 4358525)) (.fork (leaf 56187573) (leaf 57826173))) (.fork (.fork (.fork (leaf 4538769) (leaf 4571567)) (leaf 812149115899509319876720771140)) (.fork (leaf 123709622493385) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 135804653068487)) (leaf 827006209981051255601953816590)) (.fork (leaf 47834058006599) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4276597) (leaf 4571571)) (leaf 4456953)) (.fork (leaf 1228113899115946189564484649072) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 48932092846089)) (leaf 955748349207967563039883952259)) (.fork (leaf 50601672770) (leaf 54483429))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 137997098901595)) (leaf 4506085)) (.fork (leaf 473846227747) (leaf 1208304440340565946931072008296))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4358523)) (leaf 57088803)) (.fork (leaf 457201197817) (leaf 4473289))) (.fork (.fork (.fork (leaf 4407727) (leaf 62125695688749)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 42334217674757)) (leaf 461765157637)) (.fork (leaf 641) (leaf 437737251523))) (.fork (.fork (.fork (leaf 53017886822) (leaf 127005338427527)) (leaf 1183547452611514839356069757022)) (.fork (leaf 4424165) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 135805324288227)) (leaf 141304358772929)) (.fork (.fork (leaf 123709622493337) (leaf 53975463)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 673) (leaf 4555241)) (leaf 136905372803301)) (.fork (leaf 120406926319643) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 57072417)) (leaf 58006419)) (.fork (leaf 4530727) (leaf 4440517))) (.fork (.fork (.fork (leaf 476933612333) (leaf 66524279119897)) (leaf 4227357)) (.fork (leaf 4358501) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 762606125262424593148619816980)) (leaf 46732801122309)) (.fork (leaf 141304224751841) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4227393) (leaf 1247920940039705221737177874552)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 123705863954585)) (leaf 58384685)) (.fork (leaf 35737416622125) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4391269) (leaf 66528305913909)) (leaf 35737416605713)) (.fork (leaf 68727329169461) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 478275953455)) (leaf 457066963705)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4555257)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 649)) (leaf 990414901474535384244131266576)) (.fork (leaf 631) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 76424849481731)) (leaf 106114751766673)) (.fork (leaf 4276565) (leaf 133))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4374849)) (leaf 4407803)) (.fork (leaf 35738356211759) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 58384753)) (leaf 965653078595662189055595044870)) (.fork (leaf 4334095) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 88521357615247)) (leaf 34637770743823)) (.fork (leaf 56908557) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 121510330671253)) (leaf 141304224555201)) (.fork (leaf 127007083520135) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4424097) (leaf 1188490447982663666200514658400)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1025081454921766890906921844766)) (leaf 4407759)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4276581)) (leaf 172))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 4366867)) (leaf 4596271)) (.fork (leaf 4588027) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 45099130993)) (leaf 639)) (.fork (leaf 127008828317795) (leaf 4456863))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4506057)) (leaf 792339655980340863884071403552)) (.fork (leaf 1223161534459014884902752075886) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1109252612881106658073752371264)) (leaf 140204578857083)) (.fork (leaf 42686259806) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 51809779796) (leaf 452905706219)) (leaf 1143928535577245169356555534414)) (.fork (leaf 136901614297269) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 87421577420827)) (leaf 454248047345)) (.fork (leaf 1143928535577249675705230868558) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 57056031) (leaf 1129071441495734758279226654792)) (leaf 113811198828687)) (.fork (leaf 69826572574767) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 14 28 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 132506789388489)) (leaf 569)) (.fork (leaf 4571573) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 4407755)) (leaf 4325755)) (.fork (leaf 76425118900227) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127008828350631)) (leaf 120407194820635)) (.fork (leaf 53332689936415) (leaf 478410187567))) (.fork (.fork (.fork (leaf 58384741) (leaf 141304224768237)) (leaf 110510650499207)) (.fork (leaf 4538821) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4276489)) (leaf 57730333810761)) (.fork (leaf 1183538385630951721292142985310) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4366867)) (leaf 4260129)) (.fork (leaf 4497955) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 67627817787491)) (leaf 445254361817)) (.fork (leaf 132503030833297) (leaf 470624609051))) (.fork (.fork (.fork (leaf 140202833862871) (leaf 70926889590881)) (leaf 123705863905425)) (.fork (leaf 4571527) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 1158785629216065251710269030484)) (leaf 39033266823171)) (.fork (.fork (leaf 67626206978075) (leaf 4587999)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 16084304263614980227)) (leaf 70927023743073)) (.fork (leaf 4456905) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 52642485)) (leaf 1143928535060736335292688089166)) (.fork (leaf 575) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4555261)) (leaf 1267728283084220674327277207680)) (.fork (leaf 47830836371463) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 57809787)) (leaf 1015176725534081272640691126410)) (.fork (leaf 105014032031895) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 55040553)) (leaf 53332287332425)) (.fork (leaf 931005867408065628105368862776) (leaf 123709890896033)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 438945358537)) (leaf 4588001)) (.fork (leaf 66526426865689) (leaf 55990941))) (.fork (.fork (.fork (leaf 4292987) (leaf 4538845)) (leaf 1064700371882249584611865968782)) (.fork (leaf 437603017411) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1188499817268455151218130681952)) (leaf 54494462076)) (.fork (.fork (leaf 58384665) (leaf 140204577906811)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 455724622579) (leaf 457335431929)) (leaf 1109271653573455062324326301760)) (.fork (leaf 118208171548823) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 140204444672215)) (leaf 4530727)) (.fork (leaf 58384725) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571523) (leaf 4309347)) (leaf 72018749874179)) (.fork (leaf 871577492225609516479488393248) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1148880900271092483464258715728)) (leaf 134702322458677)) (.fork (leaf 1242966761957119472988094644342) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 435992208065) (leaf 35736342732825)) (leaf 846815668756404478836625424406)) (.fork (leaf 101716972740661) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4440571)) (leaf 122608365592731)) (.fork (leaf 4211071) (leaf 4424081))) (.fork (.fork (.fork (leaf 44964896879) (leaf 1105924)) (leaf 70927023808625)) (.fork (leaf 54532587) (leaf 68725987057749))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 67627683438643)) (leaf 96217938911367)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 56924943)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4506029) (leaf 53331750395921)) (leaf 653673446877058986333161201670)) (.fork (leaf 58384693) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 56154801)) (leaf 43432789811215)) (.fork (leaf 64328477483107) (leaf 4243789))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332555702301)) (leaf 125909315919971)) (.fork (leaf 138003407855771) (leaf 69825498701903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 466060649233)) (leaf 58384717)) (.fork (leaf 106115691372719) (leaf 4235779))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 125908377215173)) (leaf 671)) (.fork (leaf 70926621089897) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4211019)) (leaf 131407277777123)) (.fork (leaf 45636067449) (leaf 39192829977))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 99517815234611)) (leaf 56351433)) (.fork (leaf 51129237069845) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 85214097530899)) (leaf 57645927)) (.fork (leaf 453979579121) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 99509359386645)) (leaf 841863303177095435342177665044)) (.fork (leaf 4506031) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 66528037642341)) (leaf 136904835801289)) (.fork (leaf 14844279480323) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58384705)) (leaf 24740957888517)) (.fork (leaf 139105067245805) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 50064736314)) (leaf 66526426865737)) (.fork (leaf 70925010313297) (leaf 4588013))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1010224360840251973481320742936)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 141300197744801)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1178586625400023222798062420060)) (leaf 1188499817268446144018875940960)) (.fork (leaf 439213826761) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 55614063) (leaf 53332287348761)) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55466589)) (leaf 68726792233005)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 44535120011273)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 54139323) (leaf 461630923525)) (leaf 653)) (.fork (leaf 29138736029701) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4522495)) (leaf 4587989)) (.fork (leaf 140203907735727) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53762445)) (leaf 44535523156043)) (.fork (leaf 4506001) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 78624276406403)) (leaf 132505178546321)) (.fork (leaf 4210971) (leaf 681))) (.fork (.fork (.fork (leaf 54696447) (leaf 72018481422339)) (leaf 56138415)) (.fork (leaf 53332287348809) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4374835)) (leaf 4522491)) (.fork (leaf 68727060930605) (leaf 442032743119))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 1228113899115955198962762645616)) (leaf 4260225)) (.fork (leaf 1228113899115955198964373258352) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 15 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 48934106603545)) (leaf 645)) (.fork (leaf 1119166711812874212685653246020) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 139104664461493)) (leaf 1148876064014398190837610709072)) (.fork (leaf 437334549187) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1257824460501553204927940493436)) (leaf 4456961)) (.fork (leaf 95115071037453) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 54843921)) (leaf 4268551)) (.fork (leaf 4440461) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 841863304062557166928214507588)) (leaf 35736342749201)) (.fork (leaf 4391295) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 53332287234073)) (leaf 455590388467)) (.fork (leaf 4227429) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4555237)) (leaf 4358529)) (.fork (leaf 4473319) (leaf 4522489))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 123709085573321)) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 136904298930391)) (leaf 58186665)) (.fork (.fork (leaf 4489697) (leaf 4407779)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 140204578889967)) (leaf 131407143362735)) (.fork (leaf 70927023825015) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123710025179345)) (leaf 140202833862815)) (.fork (leaf 54909465) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 120406926254107)) (leaf 54680061)) (.fork (leaf 4432411) (leaf 53328528793617))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 55531042054213)) (leaf 70926889607285)) (.fork (leaf 113811198697607) (leaf 43085619283))) (.fork (.fork (.fork (leaf 55450203) (leaf 69825364418639)) (leaf 140204444672231)) (.fork (leaf 53959077) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 46574649350)) (leaf 436126442177)) (.fork (leaf 58022805) (leaf 4456897))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 132507057823917)) (leaf 4506063)) (.fork (leaf 4309265) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 101717107974297)) (leaf 4497955)) (.fork (leaf 1178595087991454503741959667804) (leaf 950815326183454877938036244544))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 56875785)) (leaf 4555235)) (.fork (leaf 4538777) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1084509830141125496230477217846)) (leaf 4407743)) (.fork (leaf 53330676293663) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 70927023824991)) (leaf 4391281)) (.fork (leaf 100615985488007) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 53332690001999)) (leaf 4260193)) (.fork (leaf 55528894341157) (leaf 4358465))) (.fork (.fork (.fork (leaf 56367819) (leaf 69823216607263)) (leaf 106113677910169)) (.fork (leaf 130) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 469148033815)) (leaf 62128917192777)) (.fork (leaf 99509359501333) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 106115288703129)) (leaf 68725718491165)) (.fork (leaf 35736342732817) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c6038b7116de2dac2c08437181e2efc4fa8bc316e22dbc134818b180a1aec1918bc708920bb41b5856108e60a1409c8c0c981f0b7c01b83b3050a0bb409c8ab117cb0ef45f281f2981b13a40f94c0791162dbc6034c0b84f21d7c5ac8b5d112130264458c0791fe07ca602cbbf13ea2b5c569826903161aec5e24c0397d629d45398a6d180629cc5368bfb0531300e4d48b190532183c36780c09803263c5ffc57913912ff647c83fc97f72fac1af80c10ec21b3c2bc860f13922c6c1208bf497f317142c08437156200dc1d9828505da04e45b684e903e52fde49a860105392fd64b28bf5145a28bc46f84c3010e11b25facbbd110e03dc3ce808711be28cc2614bd5977e27d4134818b0d762f2a5f9cbeb17e6144c0608bd514ce0a625eac6630a26263c2bc80c110862f525f9cbeb0a260304535829897e3198c5f5c1fd17df2054120896517da2fbc5178a3317d52fbe5f782bd0e62205419782411352021c57c84c297df03dc2368887177a28b446f8af315ea130c4d4862d065e1cc25f6ca31146a2fae4f38bbd11be2fa63ce888697cf0b7c1d9843697cb13a43d14bdf88622c745ef4be3917219e42918be1006e0a1409c858117b210dc1b583b308920bb45d2832297c3222c2e288ff0f462f5a5efca0b006217dc5eec60f14ce0a625edc3fd09852f660b884730c6a13a45ebc3bd16ce07ca5eac60f179a2c6c4e484c30482021a5e9c961179d2f463148bcf8e8a10525e6cbcd14ce0a625e6c60f16320a6453489a897972e745d08bc9884e2b3c3ab4bc795a22b545e2c42717361d5a5e1c983178324645dfc9f506952ef6355859897770d4429a4bb9906214d25dbc18f0a692ed648f8534976709b429a4bb1884614d25d7c5690a692eb61db8534975700ec29a4ba9937614d25d3c22b0a692e9629a895303792e8e29a82ad03792e8629a845b03792e7e29a887103792e7629a81c103792e6e29a838303792e6629a84350f0d2e5e29a80c30f0d2e5629a89930f0d2e4e29a86670f0d2e46384861a971f017c30d4b8d93be186a5c5c8bb0f0d2e260fa8786970f010c3c34b8593821e1a5c1c68d0f0d2e06192878696ff202c3c34b7d89ae1e1a5bdc9590f0d2de615a878696ef1e3c3c34b7581d61e1a5b9c6e50f0d2dc63c3886108b12dbe3c3829b08b12db63c3877b08b12dae3c389ad08b12da63c3868108b12d9e3c387fb08b12d9629a81d701c92d8e29a839701c92d8629a801901c92d7e29a8a1301c92d763c3878b06fd2d6e3c3846106fd2d663c380e906fd2d5e3c3887506fd2d564bc861a96a70bec30d4b518fca186a5a7c4ab0c352d36102861a96971bfc30d4b4987a2186a5a3c3b50c352d1630d803905512d0e30d89b905512d0630d831905512cfe30d880305512cf630d84cd05512cee30d815105512ce630d85a905512cde30d822905512cd630d871d05512cce27380e4966305bc0724b2f8b860392596c24701c92cae20280e4965302340724b2792d60392592c63301c92c8e22380e4964303944cf886c963f0394185886c963b039425d886c9637039446d886c963303942c8886c962f03943c8837e962b0394231837e96270394076837e9623039443c837e961f0dfc28880e4961b0dfc0cf80e496170dfc49680e496130dfc2fa80e4960f22141bf4b0583b20dfa581c01b06fd2c0650a837e95ff213c1bf4afd86fe234c0004afb86fe08340004af986fe0f540004af786fe016c0004af586fe1a8c0004af386fe0cec0004af1892206f2577c11f03792bb60f781bc95d726fc0de4ae98d1206f2573c31f03792b9603c81bc95c70ac40de4ae188be06f256fc1bd144e14d256ec1bd0dda14d256dc37903792b660de89490a692b5e0de82a10a692b560de84510a692b4e0de89b30a692b460de83150a692b3e0de87ff0a692b360de881708b12b2e0de84e308b12b260de816b08b12b1e0de88fb08b12b1620782a89587026c1544ac18c860aa255fc2cf05512af63d782a89577183422c4ab9852e116255bc45909821e1a55ac4590b2e1e1a559c21908b12ac622c82590f0d2abe0de813d10d92ab60de88cd10d92aae0de858510d92aa60de820710d92a9e50282a8954b05dc1544aa392060aa2550c5cb05512a7e4b982a8953b18f41544a9b85960aa254cc2a900ee186a54bc2a912aa186a54ac61f05512a4e15482af0c352a4615485390c352a3e15481c30c352a3615480070c352a2e15486eb0c352a2615480dd0c352a1e28e886c950b18144364a83888221b2540c3d710d929fe4ec886c94fb0cf44364a7b90da02640724a798c8221b253bc86d0f5a039253ac86d020e0392539c86d0a9a0392538c86d07460392537c86d004a0392536c86d13fa0392535c86d06aa0392534c86d106e0392533c86d0a120392532c86d097a0002531c86d028e0002530c86d11ba000252fc86d0b2a000252ec2a90652186a52dc1610551296647982a894af16dc1544a5584720aa2529c729055129461fb82a8949f0004040886c949b0004312886c9497000415b886c9493101c0004a4781220002522c96d0001290e31b800094831af40004a3f869a000251ec82d000128ee00088ab06fd28e6000856306fd28de000880106fd28d600088e506fd28ce00085a706fd28c600083eb06fd28be000807506fd28b6000894f06fd) (ReplayFast.packedGroup 6 0x345643b862314ce2c743078cc9090a2c8458f8d5f122a09040358bf5029e0d2468a844c9b23053c03589149b1f32c408c4d8d934227826c5ca171b130b0c6c3c1711a7f34fc1428bc3806e2f0c5ea82de9b0b30ec2cd4d8396422c7c3f5879b08d6315a6c0c307042135fe2eb812708fa35f6363875a9af710c41af82d91aaf355c2ee4d79803e01026bbc0b7107a225c3a189e113420dac36e844900820f742eb890f08fa056c6b5c6c71ad535d63638d7387ba35c62eb847c9adf348c3394d6d907a148c44b86790e860f744f085d7121e1fcc23e815b10ae1b1c0208d6b84e60f4c03d4d6984e601ea6b3c3b3178202ca6b2c9390fbd358e28d86a49ac326f45e886869abf2c74600887705b2188c27d837707ce35763be87fc9ab70dc46acc98f0a26121448a8d5780d621dc0a787930a5a11326aaca67163a183c43b8cc90f26121429689151aa711340a7806a9aa30e7c0b94d4f973e109c5f3c8b9177e2f9c2c04d019a0209826a6cbf104c227b42cf80db128e29b453380ef0f2623c42968ccd089a0c8c0a78b1d00d6183c48a84851991352e5b68ba517aa0c8c16f89a1006e148c2fe8d3d18112c5e58b8b5d16c62e5c0e24c6998d231b45a34d4981fe24fa6a3cbfd043d35164a38d438e92036c2cf89ec9a831e8c2914d3f827222e2697ca67163a183c69788769a5301f44ed8d290e4534f62c088b89a7334d42a188769a772adc5e185fd15621fcc49f8d3b0fe624fc0ed8ab7178617f455882491a7222e269dc8b903e634e45b3873901fe0ef269cc5810df62f843b385230da626842458323173e2e8c68e4d37997e11c269ac6131a6726bc11086b308322fc2698c9e711bd34be66484850e9227b42cf80db128e03bc39381f70ade16d4232879306ee14b43be844d0ffa053c1f3806b030617744c082d900621b3c218898f026215e45e688f917da26a44e4824119ee0aca696c15b00f6243c2158d2b912e20f2694c7c5060d349e67486de9a4b0f8c3c64d2386f62322690c4a70269347e5b781f29a3b109c3ab8ccb0bc9346e12b8d1990ee07343c988649a1f343c51688df08da2fcc242874913da167c06d894701de21da68bcadd07dd345637481cc9a27014c3e84d11954e30744cb820e9a1f2ef444380f717e612143a489ed0b3e036c4a380ef10ed343666e89a89a17263c28984851a131d2443b89ed01de167c4a380da9a0f2bcc2614d058af21d8414c4d0384c234064f6859f01b6251c67fc0ef10ed33f609b8b2299f70e240a688e097b732fc4808607139d2fb651b8bdb17d92f361af8693078e15e44c787610d9e2f3267acc9f169604dc67a4cf991822f3a67bcaf715f62fd267ac18110b533ce1cf841a99e324e41c44cef8a361502676caa50fa133ae1838ce98f8a07b2673c67306f6004a672c38f094e002a671c37b14312fee57e8afb135228dc5378bed09862fec1fe8bcd11f21b3c67086929803299c534860f13521b3c6004ce1931e15e266fcbeb0a2612140d84cdd939209025f8c1b1114606845f84cdb96d62dbc1de81f311fe03fa66cc42705da2efc66bc2df07653356665875699a70acc5f2cb6b16de2f92668c26905be0ecc21b85811171333e24585e5084d33360fb80b7107a225c3a189e11342148c2e28c0708e60dac22483dd0bae11f4363875b024e0aca665c9f50d752efe5df818a97832f040574cc990862fc25f5c0c117d52fbe4638bee998f1aac4894bcf84b62f3a662c0a712f9330e32782d699831edc2404cbf8216226a65ec55703cd32ee1d4802c9973280c3654cb786ba210265ac50f033532ce49585f0996309e43af4caf885e02fa656c9890cbd32ae17987d89953126c0964ca787860122652c9c50d21328e1958810994313740b14c9f91ea16e264ec23d0e55326e1fc808299330e4c00a4c9794221b5a64ac3651091324e49a860099230a1c3b64c8f887603325e9c51517a532360d18bd2991724bc5e94c898bf22f4a643c28117a532163b28bd299071aac2d84c818d5608ba63fc6ab07e131f65e984130c352d565aa8bd298f7154c5e94c7980522f4a63bc9ff17a531d61ad8bd298e720fc5e94c71832e2f4a637c2b917a52f465e9879517a131b65e9846717a131ae5e980f317a131a65e9887d17a1319e5e981d517a131965e9839117a1318e5e986d517a131865e9836317a1317e5e987510c353176355807e98b718845e94c598d56282262bc6ab09660dfa62ac6f717a1314e1e58bd098a3013c5e84c4f93962f42626c69517a1312e1988bd098932f4401782a8954f2a9c5e84c4797a21b341544c4593162f42621c7db17a1310624e8bd0987f230c5e84c3d8aea2f4261dc3c517a130e65e986d917a130de5e9836717a130d64258bd098672f4428c8bd298632f4449b8bd2985f2f443b78bd2985b2f4c21e8bd098572f4417f8bd298532f444eb8bd2984f2f4413f82a8984b2f443b182a898472f4414a8bd29843112c5e84c1f81aa2f4260ec9a317a1306e33d8bd098330c3c5e84c178fea2f4260ac65d0a1a153c3a18255112e056c41e88d1085601ea609c7d3056530460098bfd86f613c25e1cbc3177e27d401b856105be0bb4134818b0d762f1a5fdc35f15fa2bec57b8bfb0ec226a42bc8a3717da1a4c5fe84c2981b2fc45f585131086263c060857913922f32607c8b90cf2)) (q (ReplayFast.packedGroup 6 0x37446e188c1179e373c3cc876b0faa36d45618d390a46334c2b787271b9934be41e842a9a7329b43f18669036234e469783f5064636346bd4cd196e2301c66882ec9af707dc2da8d7b146235b42b783c10e4e30546854d6d85662bdc57e8cf71a1e26a412087271392011c2518c150ef1342e6858bef0ef134be58f8b211a5d370e69f8dd1184a28f451f855103c636a46e18a6d113219a44608bcf0f321f546e78db5132e1dac5618d6d1b02362c6c38d8911822f3c3cc87d5016e20f444b8dd1184a28f451f855103c636a46e18a6d113219a46e78db5196a265c54c8ac3158235e46b68d4f17c135e61918d77052611cc31a82130b8a0ef469e8b6918be1f4445c82ed169a160421b83b305be2efc2138c8b1af21b1c139807b1076365c6e383d3046237040ad4d978082007c22483dd0bae243c3da815b0462255c303806d00fa365c6894d8197b22f846bb8da10645365e6cb87229b8313cc3da4d799b163624149821302fe11f432585d704620f746e38d79089135b66b680b69b7f1d5c41587529ba3309451e8a3f0aa2078c6d48aa714823744657876b041e162c0a084b505c2108413587f7055616b454a8ac3156634a65638acb0005373e0f188991b9d37466e881f70b6a28c469482b315fa33dc4d481b1048227242bc8d5906e134a62b787271b9936de22483dc9b9b34041b84b17995a2c5a680cd0117e137466128a3d147e15440f18da91b862a9c53686691922323c05b883d112e1d0c4f08dd117ae16942658a9515322b044608bcf0f321f546888d3f15aa02dc41e88970e86278469d87d1169a2ac45ec836b1b9a368419189a1089236dc29186dd07ba08c402085d7121e181c38b847d02b61b1c139807b1a520ef43d184e903e622d43ac8d131ade01726e6c7d1169a02dc41e88970e8627843f9893f17c2148c42b8679134201041ee83230bae243c5b08b6508fa1ed40ad86c7046209cc303871700f60444694841b077a0c0c07f820111fe344c3ac81f29ba302dc41e88970e8627843f9893f184a28f451f855103c636a46e18a6d1ba22dac5b882ed1b9a2b0c45c83bd01fe1ce437d8995141a122c6df8d110b4a140c66885e5180e109c2918b9f1b8136fe6c38c25147a28fc2a881e31b52370c6e88dcd016e20f444b874313c22dac56183bd0c6a2b0454c8b5d16b62d645ab8a6d113219a46488c8f11822f3c3cc87d51b7e32d46c08c071a7a353c3e88323181e36dc4d083dd04621b7448786070082056c38b8d611b92121a6e2c37b0ce5368656a8b9f1746109c3ab8da111712f5e3f9893f15622f5c56a8dbb0a4626841918b9f1746109c3ab88b910561bec6e9c753132a22a44234bd783b61ce412480ff17ad36ee5e3848b0da610dc5588be117c7160445c4bc78a06107c2f2882b178d37064d083229b032d745ac8b57016e20f444b874313c21fcc29188570cf201041ee85d7121e11f43da815b0d8e08c46b0827303da01ec4cc89ef1b0137362a88899118237346da4dc3954e2b142ff8a95041e16b439a84b49ba336a455381e30aa228f46128dd11a22162c25a82e104d61fdc2d68a9515862aca6e8c2b31b5229b40f188990aa219a46488c8f1ba21f546da8a9915862b046df8cb51b8629b45cf8ba51a9e109c17688b9177e0b7c1d98dc1016e20f43da85d717c60f726e0c2311b8202dc41e88970e8627843f98be110ad37060208dc10ece06c437d87391116148c33c83dd0bae11f4363875b024e16d46aa83709b831f445a686070fa22e945b28b6316c202dc41e88970e2e044420d874b060626641dc82010022344c6e083dd0bae243c23e815b0d8e35841398b7700f61d645b94dc38646370c69e87d11b6e08c46dd80411ba6361c69f87d10e2e2d3405b883d112e1d0c4f089a10a46371c1de86350f460dac274844907ba243c0ad8dc5177e0b7c1d982ed16da07ca6e2c42718fa2f6c4808c8d1b89374e21b8581117137463cc88c1179d373e4608dbf1b9b2f3c3ea87989b97122c5e2c41f0bca20ac5e24dc999e60ee26e3c717169a2da417683b305be2efc2138c7d17b624046458dc5826a22bc14586549b8702dc41e88970e8627844d08be10a4537065368be29b7f2a9c5368a3f148228f4517820f0b1612d4170826b11ae014447e8dbd994e1c1a6ddcd891b0e02dc41e88970e8627844d0801f0dba112431a83dd077a175c487847d02b61b1c139807b00da34a64ab8d289b730dec4ba4c698e2e2d3463e8bdb120215f44cc83af0aca12344578c6918b32c2462c4db79b1636246c38293042602dc41e87b50bae0f74224836b003e18d40208db7077936d65538a41147a309454a8db511d2329c48d83cd0b8136de0bf80b7107a1ed432584f30d8e056c139807b12ae26c46944db5954e29b45208a3d184a28bc54a83ed11d20b8448d88d7079a1c1c2e04d9f99a20bb45ce88b90b02367c2134db38ece1f426d8c4f302b536be16c86ce9b5b056c03d84f304e611f43634d4f974a353c1764dab89e611f26d4c7c70f3223045e74d2998be2f4c41d8d289b4f1f143884da58d8e35a2681cd0317e1368e145899a9b43332c2c08d9f8bca10dc24586d29b3b1bec39c4d9b886e160267fccff128d366663e88ae9b2f1f142be4d039a060dc269ecbc30bfa34f26cac39f0599345668a83709b270b640a7806b0bb9) (ReplayFast.packedGroup 6 0x1f8c6478c9314ae2a9c5338a2d0e3626dc488811304620dc468088f11b0a381c3c988769bd7140c6f58bc50bca109c43b8df7195626c448887d113c62b044c2871f152a046c70f8d4d06e137de54e8c93154e0dc46fb8d4d0fa21e340c38835021a244471b83e29c77083c46a898513c613144608bcf0f322a74488811304620dc443b87931a9a36147034e39945e36f271bc3df1c6b1cd41884e2d8c0e038434c8d239a4621a2719caa10f1a23c46814e31821a20d46924e0797e227b42cf80db0a5a219422681cd029e01ac48a848517e63324236860f11be232c1a0841709b204bc703881b121a33b61cf833497c32ac45f04df78fd2299c48088770f2614b4226814f00d624542428bf3199211b430788df1196136427b8d471c0d2b964db84cb15c62b946fb8d249c5f36a45208a57183a2a9c4cb820f096a09ac0288e0d122e2a442014e279c42222c39c81b11c1602dc41e88970e8627843f98da90fc619a46478c9314ae30745538a6d06e2389c5af8b61173e36845eb8d551c3617146e8871b0b4a16d43ad8473041e377c363836b08fa034c109817f09e60b4c013892700f638bc02089310fd217fc3b5842702b62efc70a82df09e2352c21f821f13d632ac4d88ced1221389e1b881b11c1602dc41e88970e8627843f18669191e295c60e8aa714da299c51683231b16084c0bf82d3004e389c7188e271c1602dc41e88970e862784536832313420dc40d88da90fc6323c6498a57183a2a9c5338a2d1c6634f46f988770e3616941078cb50ed636dc4608bcf0f322a745a48d3b122212146558187122a1f440358ddb1c5a053a719ce271c1602dc41e88970e862784536832313420dc40d887e3191e299c51685c5199a11cc2da86dd00821fa469d8485122a01ac0a7844d0a5a1e4c43b4e3180f609cc49386c708fa175c27983dd0892303c1b58d89056611cc02081270b8a16d46f988770b4a1e4c107852d089a053c0358915090a34ec105876b02b538be52b8d109c5b01042268e290a5a16d43c94db791a21fa40ad8041121e36246db4e2b9172109c5df82df076638ac15981270eb61b1c23e85d707ba11246f6836b1b9a11ca715cb7117ca0bb2714cd890dba112468f8d7e9a772fcc664846d0c1e237c2bf8ddd09b20e244bb8939067d347e2398d131a3d37765a481811be930265b68c089bb724c464f8b5513aa376c6ee4d4b8ece0ecc6a582ed15aa34ea713cda91482295c60e8aa7132e083c25a826b00a2383448b8a910805389664f8b5509ea02541478527139e388e690800a97f31214664860e9b9f2ff450c4bd78a062f5c6e78acf1b6937ce5eb8df297b32ac45ec4dcd97f23732710c1b11c1602dc41e88970e86278453685230cf226841ee83230bae11f4363875b1c360dc270fc78d1542324c65589b112221f441ef883504d60c446924e1d821a34926d0c8b9174a16046d084369c3722f40af8b1f1aaa357c2da8241024e33dc1594bd795a22f5a6c8c44d1b220dc270cc39f017536865d18da09c2f102c3054e1598b623443244da19b422b3c568875705da332c6a7c3b304d20b7a6d0cda11a9d370e44588ff0e7207cc5b688b905da370c37d4dbb97c622e42c084371c260a9c6dd8bca9c2734a45148bc11c23313c0594e0f98a628a2706cc9314ae245c688891111aa16bc4f14e0b83622fec1b84e098916107c2f2882b1791336e45c8b7116de076c36984370b02336a703c8cb0fd225da702c79911822f3a66dccdb05da28340f989951c071bec1244e018e8604226c2cd850f1937fe5f085229bfb0b840048ada9bf7222c2914d85875636126fcc7d7039937de08d8a949beb2d5464f857f10b537ce5e584370b0222e26f8c6790892148c191888b1b9e1ce26f7ccaf070137b65588bd906d619e42248523064636845f04de9995e28a26f5c50317961fcc49f81db011e1d9c6f58b9f174a109c17688b90bca01542458de89bd70c8c4d085231ba3222c6e887389bd328340624de78a3607226f2c4db0f19378e32587b50d8e175c3ad83dd024e303c1594de1980e148a6efc5c508e61b7442b8679180e35fe6bf82b299a733043a74bd58bae1ed41184bc19782194c5ea8cd305d9366e6cd88b89bbb275449884f69bb733ec3054dd990ee1e4c2964dd78166109c5df865297c71b4c21b8be29bab01a41d889ea9b9f2e8c5d2875705da22e441586fb083e373a6e4c48b0eae20ac20f4bcb8a0609a416f86d30766122c176841f0bca20ac5e54dcd88e6361c2e283bd16d2373269fcd9f0b8a11cc1b586790892148c191888b1b6a1ce2694ccaf1a5134d62a18d349a6706dc6994d899b12007a5e1cbc30bf92fc61308bf097b334fc5ec4d8b9b160a4a6c3cd870c69344e69f84e89b8319cc1bd821e978b140c5e24dbf9b7e22a266dcab119b52f9669f8ab117c9371e4ca8a0d05d92fee0fb85b508ca0ddc3be87fd07ce13ec6808d5905b21c9c2bc856f056633dc66e8bfa9b2f0acc6bcc56f0e4d36065c98b970639342e1bd856c9ad31b1c2588d6895d732e43648aeb03c935b63c6819307c536c60bf82d3004e1d6c49386c700f611f41e98db09af7106c1cf83e49b9b0bb4669c8b90766366a69cccc50b0d36d65cf8ba5084e0bb445c85e50df6373e2458dc3941a26526bfc3dd1afd374637d88b89b5334fc44c85511b52))) (q (q (ReplayFast.packedGroup 6 0x2df441d8b731a3f2d5c5ac82109b7702dc41e88970e8627844d08e29008233342918d8b042632cc25883d31b7635de6bb8db11a3e049c1594e0d84e6249c363812708fa0acc2eb8c0f07b9344670283ff1a2216d43f181b11c1a38143998a6d0646382c3348e3300f609cc363847d0bae0f742248d890082362c10984f3036216d405b883d112e1d0c4f08a2d191e29043f18bcf10ee1e4c296844d029e01ac6f982a717c629fc60e8a671c260dc448a84851a7538363bc8bef1ab20dc2688c78d11e234041b84e1399660c041058e1302b538ce70283ff1c661f8c0d885b51a22381439985b51c1602dc41e88970e8627845368323145a323c52086690fc606c45e788770f2614b4226814f00d637cc1538a7f183a299c7068d3b090a24541b84d118ef2356c5f74e338f1a23c468083709c4f0c0c50f8b729c1b2f8c65988d10cde384c6db4bcf8b6a02dc41e88970e86278453683230e660ffc2e2847306d611241ee85d708fa1b1c139807b06e23404478878d14da0c8c4d085c508e61b745e780409c432d542058825035d385e5aa8d5917de1de453388770f2614b4226814f00d624542428bf3199211b430788df09b225dc48684f1060610fc2d58a191c2e2e9a5e7cd5917de1de43f48a671a76121448a806b029e1134296879310ed38167028a9d0f3223045e74e059c0a36a45208c9314ae30745538a6d145e17fc562820f0b16235425a82e1130a09ac46b89e300a2244439b81131b7938163f18e050ef22fbc4c781b114ce28c47108b1d163e368430789a910ee1714367847305b20dac069821302fe0b4c01385ed1c1a0dc26f1c8bd024e057c159862319ee0ddc120877d13921ff425183e717be38ee0c189809c1b1254407895b14460a7c3418715068a13ec4c083e717be1ff4251877d13920ddc120862319ee057c3e982b29c4336a40d887e31c0a1de45f78e0b016e20f444b874313c2324c52b8c1d154e29b47108df30e361694488820f1c1a38ec41e88970e86278453683231342148c7148de3008138ee2da8d5906e138366d48e0c9c4329b419187e31c0a1de45f781b1199a16d46ac83709c0b381470586691c4201ec13986c708fa175c1ee8e3b1b42303c1598a6d0646362c109817f05a6009c49381271c4e38ca702ce3b1c1619a4710807b04e61b1c23e85d707ba29b46d08323089221dc60782b31b16084c0bf82d3004e249c09385b50f2614b4226814f00d613cc60e8a57154e02dc41e88970e8627846f985a5041e32d46c489b709961c6c71381b11b521f8c6478c9314ce30945168e05122232ac688876b003a01040ad8a950416316c08d8d0311e234946628371122a12145f98cc908da183c46f88cb09b2094c6a384f69c77382c3348e2100f609cc363847d0bae0f740d88a6d0b8a11cc1b580d30892084c191817f05a6009c4938e1b06e13886710888b0e72382c05b883d112e1d0c4f08a57183a2a9c5368e3b17ae169410785ff1b52324c5368e0b016e20f444b874313c2388444587391c762f5c38d8a5711822f3c3cc8a9d122232ac43b8da1180e0acc2e2847306d6034c109817f05a6009c2f687d302be188c0d88a67163a183c6648485136e2f845d18b6116be2c8458f8e270fe6323c5538a2d1b6a3874665875706e2355470d89151abe16d426d875b00d609046ef878d1b0a1b1c0a78bf50082043468a864b089a1fa40898d250dd208c466281cd04be0484034868f07ca0e7c6c14e1d983a295c6d48a6d1c1602dc41e88970e862784710888b0e722f5c649871b122238146d08ba317c236d46658757180e0acc2e2847306d6034c109817f05a6009c2f687d3154e169410789b71c4e06c413b83711aaa136c70e878c9c77382c05b883d112e1d0c4f08a57183a2a9c5368e3b1be6169410785ff1c5e382c05b8e2714da0c8c71d8e2117c620f444b874313c237cc6d48c930e36295c4608bcf0f322a7448881b106e234046fc8cab11822f3c3cc8a9d183a295c55385a5041e26dc69e883d112e1d0c4f089a1184a362436e8e2908922f6447883dd0f1a2b942eb890f1782367c5f387b519961d5c718810d1ada1dac08987d11a4a02cc6db815b04622d3466283a5191238b26fcc0411956307455385a5041e32d44db848b10ee1f8c6478a2d1bc616d447887931bf1378e4608bcf0f322a7465a8a6d107a225c3a189e11be6132c69e83231b16084c0bf8c9314ae2a9c61288b91bc6160421b801d030e044c7158a950fa208c45c78a8918d135d61bd886898270c8c6c5821302fe0b4c01385ed117a304c3ad8c0f1ae937e65538d850f1a1fa45f889ed0b3e036c533852d10ca11340e6814f00d624542428bf3199211b430788df1196105c26c8341069225dc48684f1060610fc3cd83350176140410f846b103637e42b984f705d61f3424f8b99198233140c48d250496043468e4be797362e842138be705d938c6718878c9c7738bc70580b7107a225c3a189e114da0c8c4d08e27036236a43f18c8f1926295c60e8aa714ce28b42e28ccd08e616d41b586dd089201041ee85d70f6a38ec7108be11b86122c70580b714da0c8c2e2847306d611241ee85d7107a1ed444b8e2f0e8627844d086dd008233342da8e27036236a43f18c8f1926295c5538c25145a32d44608bcf0bfe1e6454e8deb153a16d471381b11b52) (ReplayFast.packedGroup 6 0x21b441c80e49bf30004492837e9c5f38bc6fc80010bd20dfa6fcc86d06b20392717c0e502f60dfa6c1ccc305492fb667b824115fa2bec34989c911f22fb44d44d1595ee36c45f984850361361662782c709f9357e64f860a9c3b1e7c48b802a9b6b2d6c5ac8ca90ab537366578b5d16ae04fc644880697b311cc5ec8dcd11712f865a98cbf1926181c05580531c5618425ebc62306ed367e56c8ad715a6367a6a3ccc50e7d2fae5f58298961b2c2c58685c69c672dac5b78e3307792f7664b82529993311c0868a9b043934f669e81b1090a33243078a670531337e0d88b1d090a337c6648bdc9a4b0f6c2384c0d9536311c41a83db0f42087471ace35080134ce0778d329c5735940e94dbb8e8231944bb4e0d957e1b0c45b85449a072abc5548ac10a521392709c9c90b7937ce1838df29a97261438f8a949ba3232c40684109aab1fcc4f04b7d8e86225a6b3cd6705d934ae05b87431a5538466548b5916b60b6a6e1ca6b1a02043c3a489ed0b3e036c4a380ef10ed301e2e2847306d6034c109817f05a6009c2f688bd0fa61d6c15986c7180e11f429185d70cf20f726d8c0f708da221c46f8a2d1779378e661881d091237c26dbcab11b3f367c5e5cbe719a92f1e5e38bca9a771cd41ef4d598ade08da70dc2d91aef14b46a9cd530bb937ce65289db160216326e9c4270eae20ac6e94d0186be1d8414c4d5b957e0e8407d4cd796aa327c42d4c0595b2301466b82ec979307dc2da4bff95ee343c0d84c0196aa327c09b8940979b2c8458f8b1d06be2f3460088f905322fb43b08bff13512efe5d18b9f04d22efc6658bc89a8b03bc6a24e299a6a21da5e7c4a7071d336e3a68d369a7b2fac2898485036137c622a8c671295385e64f8c47111231042cd4a45992e29141744da79b4e07b2688c79919f1381670280a314fe06c470580b7107a225c3a189e10fe624fc5208a5714da34445678ad11c2e2e8c6d087570b8a11cc1b58df108ae34f26f8cdf110560f7420f85d7091611f466d86c705661d6c0938bce9c2f344470280a314fe382c05b883d112e1d0c4f086691482295c53683231c2e38143998c8f148219a43f18e0b036232641ff8a7f014634447148041016e356c1b88a6d107a225c3a189e1145a295c6808df308ae34f270bc07b04e61b1c23e85d707ba11241b584730b8a37cc22b8d3c981323c43c64ccd84d2194a680cd01107a225c3a189e114da0c8c4d08523199a23c43c68b491a0229b41918ccd11e21e342da8c0915ba385a6adce050e66323c52086690fc6382c0d883ff14fe3444714804114da0c8c60e87e907a61de45f78d5b196602dc41e88970e8627846c58213199a37cc1538e0f1aed356e2da8d5a9c5302dc41e88970e8627845368323134230746c486dd1c52112423983dd0b8a175c6f9847d054e1b1c139807b1c3616d443b87930a5a11340a7806b14ce28b41b88d011ab224544788bef090a1e3469d87789c3716d470d8cb31b6e23447074e1b8ef22fbc6ac83709a7b2b142014ddf96aa182c0a4885a9a233814051873314fe0ffc64c81b11c1602dc3f186691482323c52b8c1d1a2236842e2847306d6034c109817f05a6009c6ef80411a7a36842e2847306d6034c109817f05a6009c43b8a31163e26a45338b1d0c1e30745368e1b196636842e2847306d6034c1098b9f084e2efc3f484b107a61de45f7898f0d9e0b642ee806b029e113429687930b6a378c3ad8db10d8e11f42eb83dd0cf237b469f85231b86140c32982a71c21386e03d89271c360dc269ecd3d1b421714239836b01a6084c0bf82d3004e17b45be83711aaa386c3ad86c708fa175c1ee86790a46301c15987d309b62d243c64b7d9b421714239836b01a6084c0bf82d3004e17b45cf8427177e0b7c43b8a67163a183c5b08b5f16422c7c41e88970e8627845368b7d08fa175c27983dd0b2619e46f68d3f0a46370c2818dd1180e194c22b82a71a960acc3e9815f0c460ddc3be87fd07ce384c4f583e5043e2384181843f12721fac278838918ae0dc46aa84fb09b60b643c686cf16aa182c34e898f01662fbc3bc8e1512ee056c4e18c4f09aa14145144b7d8d8e1d6c70d83709a7b01ec4938e1b06e1344670280a314fe382c05b883d112e1d0c4f08a4114ae29b41918d11199a34f46f9845716fa100c5608b4d0fa12df65368c131c0a0ffc5be878d09b606c43f18d031c1602dc41e88970e86278453683231342148c6888ccd10ee22e46098e0507fe2df43c684db0f2614b4226814f00d63074520866914fe1ccc6c5821302fe0b4c0138e0d00f636ec2c084371c562e746f984571c52010469e80a3193206c43f18c8f14ae299c516840315322b043e8890113620dc448a848517e63324606846d0c1e090446f8cf709b225dc48684f1060610fc50f88c9139e0ccc222883b16e5340e3bc8bef1ab20dc2709c9b10fa22f8e5608402979f16d46aa83709bbf368405b883d112e1d0c4f087f31bbe16d46aa83709c2338445144e3383e6344c3d14b7d983a29043348e0b1c0a29fc3998a6d064634446c5821302fe0b4c0138e0d00f636ec05b883d112e1d0c4f089a10a46333445c8581086e38ac6f984571c52010469e80a307fe32646478a57169213ac63e8b9d0c160db450c800b060610fc1458a1f0ce604d42018a9915821f444d889cf0666)) (q (ReplayFast.packedGroup 6 0x21327b7c0d7110230d254ac0d702aa2a5253cc0d7104229e267cc0d7060a33e27b6c0d713553dae06b821495b725ec4398ada9a2f25ec2698d169ed325ec2774f6792f609127b2c97b0cfd31be29e823b18dd2c8e29e852116453d8e29e83fb14713d8629e81a718ad3d7e29e89a49ebb14f43e14f5b8a7a06527acc53d12513d5e29e89d2978b0e7c0108bc49eab0e7c2d58ba69ea70e7c24981249ea30e7c19a8ea69e9f0e7c3ba8b229e9b0e7c3cd8a389e970e7c0ce4f49873e24ea7a3c39f097d390632b82e71c81390e32b83691c853d1632b824f14f13d0e32b80329e83195c46b4f3f8cae1e0279ec6570a913cee2d7838515b53ce62d7801718693cde2d785d114f13cd62d7822d1a2d3cce2d788d519f13cc62d787889e5f16bc1514f2d8b5e1a5a795c5af02893ca63bc827d05ed3c9e3bc843109453c963bc898f17dd341e4d4867d078e059a709c9a90cfa384c6834f238f8a239c5d34f218f8a00445b94f1f8f8a25746374f1d8f8a0a445914f1b8f8a19c462b4f198f8a204a78bc7c508b93c563e281a89e271f143454f1184de3902787c4251c813c364048d169e1723b468b4f0982b2345a783c7211a2d3c163788d169e07039c56d4f01838e2b6a77fc53b15b53bf618b8c349df7132c54a4ef9828233e277bc7ed19f13bd62c58cf89de7169467c4ef188f22f12777c88f17893bb60a98ba69dd70c6c5d34ee9899e2e9a773c0b502493b964568b469dc727447534ee1835a2c8a76fc93d16453b760428a389db7180c62b4ed9908e265276bc1db127d3b5641e80b69da710c40984bf193da2fc25dec4df177932be47c8bbd87fa2ef270eccb91c3935de6278d769b0b330c6c24d5b997e356a706ccbf1c19375665c8dd49c2b325c70a4e0f995e383a658ccb10acd3b4665780029d9f32fc4e74ecd997e1be2765ccbf0d313b2665f83ce9d8f33141044ec5997201a2761ccb906853b0665482da9d7f32a42434ebd99521ef275dccb305113ae664c86d09d6f324c2954eb599262512759cc930c213ac664988629d5f2a6446c4ead9976191a755ccab00dd3aa664c83c89937326c0954ea794f6206a752cc9900693a8e64d88be9d43326c0fc4e9f993615ca74eccc309f93a6e56381fe9d3332bc2684e9799861e0a74accaf100d3a4e65781569d2332bc18e4e8f99721aba746ccb9104d3a2e64b84109d13325c04f4e87997213da742ccb913d53a0e65881029d0332c40ef4e7f994a0f6273ecca513b539ee65282109cf3329402e4e77992e192273acca50b1928e651c846a9ce7330c4f84e71998a18fa737ccc5081939b666186169cd7330c0704e6999320d82733ccb91401399664b82e89cc732e40f24e619972155272fccb9074d397665781be9cb7330c1a34e5999861ad272bcca90865395665f80fa9ca732fc2a24e5199721b22727ccb900553936655852e9c9732942e94e49997e1e82723cab510b9391664989109c8729ec4284e4195be1f2a71fccab10cd38f662f807c9c6f32943814d4d997e014a70fcc8f0a2d37de64981b4978b2b7c4fc4d93988e364a676cb5f196a23da6eeca7b09b231dc20b81810afe377440d8ced06d9357e5aa8d5e9993327c6644c01969e300267ccaa7041d37d663b8df49a3f329468f4ddf993e377a6c0ccaf1b0135866578d609be3330c6f84cdb992e36ea62ecb1118b9345e6248d169c6732bc4378c330a6d33d65aa8cf4999731dc6ee4d3f9bda34fa717ce2f07c1300e6578aa9155a0dcc610853697f72d5463b8d5e97cb2f945fd8523180608c2668ccbf06652f9665f886b17362f946688ccb0eae38cc66d8ac10e9a0b041ed879919f1336e7198b9b17ca334466587570cea33e43cc8a9f1582336a70dc15b121e225a719c1231c652fee3828a9f0f7e21ac58e8b6f16d62b0469b81f302460ef4719852317f602dc41e88970e8627843f989a1127e0c8c07f8d9f11fd2fee0d88bfb06e1300e7148b1d181e0f742eb81b115ee04243da8743107a278405b89a103ee21dc19185b50f26386c6014e07894e177a6f5cc970c22004c1c7837b094e13c42ce8977165e209a6bbccaf128611dc5144d93993e019c12e859a979b32ec3d94dcd98b63732680cbed0af2340416c81b097bf326c3eb4d799936126267ecb531432182457e8afb16aa0ce467e8d5e9a8b3514393887703ee15bc2da8d7917be1e4c12081310a5a2f342268d930361338e671886897bf21dc5ef87931aee1eea68ec37b0eb9385e44e8a9b1c2d36c626a88970e161d0a698cc57073e1faa519cca90221341e31682bd08da341c5198a2f1a61341e6838db09c771df43fe83e71c7538c601382d3177f05fc5ecc2131b17362c069836b17b20b7c5df84731c62171269acd3510ed31a61b584489a8b21dc6a28cde9c5b1a9c6b6c0a11827153c714c50d0cba2fa65f483f51c51301e0af8bc19782301c6cf8c129c63367c1914bc19b42301a5f4c0470e4e0f045f44d0f9a1e1c9c2b78afd05652fce0d88af517e5343e0d88af51a1d2fa65ff82b2978f1b4c5e3848a9af333dc1594a3b947635e45f44a3b95f60aca66ec1b115e62fce6d8848517e52fa60d88af31a1d2ef65f48bbc9bdb2b4456c8dec9b872b946e1857895cb2b9466e8a3b145e37e2572ca371c5e26a26fcc9e717e938be7178df901ca241c1bf4df99bf2) (ReplayFast.packedGroup 6 0x41c466c90751ace2e3483950759bda2a6469a8c690b8a344c62a8d9b16da2f1c6b387cf1fc541ce3618bc296eb34d42e28d9b178e2a6465d8b75206631a2838cd350b8a366c5e38a9917222e3c6348bc31d5f048c8194eed96da344a5bcc8c91a6a17146cd8bc71bda2cf454c8c3917262eb45bc8eed1d5e31a40d98fe319761f3c76587a91acd41be5368a731b5e2faa836cc3718ee31cc8348c07153641ae1d58fd2a0d32f046ec5067963a3d52832c6611ea1418e68a8cdd17e63c6a830ce6b1a46334282fcfad1e4a259c5f5505d969a181c6a6505b998a41645e18b4d0c0e3b3a82cc83503c22f2a82bcd2f16fa19e46c683dd1a8a41566b88da49a5b36bc5f54dad9f5a2faa5eccbd9039e1b8c6d64be997d2003c2948d2c982b30545f450539f5e2fba828cdc71b3940966299024a09f386c697504d8c4e397a825cfaf1a09412676a800f1c35411e7d28d04a0873ebc821504597f23eb45338beaa0872fbc81d8f24a0833b4c5058fa514ce3ea281fca31146a40f64f38fbca077299c6d74e2d9aaa38b45be8ed51a8940e645b8fe2a06f26dc562866b09c23c146178fd6a06b17fc68b503398aa3f8a818c76b205f296c201502d87423c12704c5031c1140ae5588fa11a9140a66678ad519a9409e6898f9ea04b3b4470784531959408e67f8d42a0433b5480d4dbf936e140c7b68ccf199a008c6258f0ca01735f45f6900b141629b47d54ed99b3a40068008ad915ae2b4c76c8dc7173a2e846df501f95522aac73186f51cc140765368fad17d5406e0fb8d970b6a40666ab90049e432fb47905011a022336280bca6d17d6402c5398fa51a0a2fb46be8daf202b16d46ab50139aa635f4804500795ae2b4c709cccd1bae40465cd8cd4a01f402c53a8a7314da403c8088a7514da2c64101857f1c262f048038d04a0230a0c7d28d0515f1403e8058a7314da40348058a0b14ea29b458c81371f56384a57cce1315f219f4349816695f32bd457c8bf4a01b3e945f7500b97ae38ea804c5b51bb1401e6ab8fae952705b454988fca00b29b468050039f5e3412663ca7714ea38bc10d8cc6a0032b5c56985031b953ffe7ff8a7514e629b47d78daf16362c646fc8d051a193ffe5368bea9ffb34346fc4deb9972232c6f54bbd80ca130c46f89a90cfa09f43ee86f31779331e4f38065198d376e5a88cb91bb532be03284c311be26a41e38cae9ff7019426188df0cfa01345de4dd1992e31cc6e84ff9988e327c1d5859a9c4b32fc5a68e2497b72e3c5a68bda9c8f309c39a800d1c8d3fde61385a31436391a6cccadd029a261c6cc4ff59852035c467869e9fe7309c4bd838b1c8d3fc65cc853d126603227f7cc290cae015c34f4fed984e16bc3708e469fd72b743e2848d1b313fa65cc87c50ed203227f3cc270396391a7f2cc2706de391a7f1cc270376391a7f0cadd016236627efcadd0caa3662757c7f11d5d325633b8eae9b77080c64b872f09b236ea6c2cc451b09378e214881f1bc5340e3a68a591a05388664f87e11c412c4e5898c950cb53f765ca8cc10bc53f6e5ca8cc104cd334e5ca8cd29b7b2abc6de4fd9988e327c3874fd7988e327c0334fd5988e327c1f14fd3988e327c10e4fd1988e327c2cd4fcf993e2d542934fcd993e2d544a04fcb993a085a7e4cc9f16aa06ba7e3ccbd07353f1665b8b610be53f0e65b8b6104f53f066488b0b09f13efe65a8b5f047d31665af8cb50e59329e5ad8ca716ca0a32656ccad14ca26d252eca5d094e156462c4fbd80ca130c46f8693195d317661187c50e4a31727ddca5d11423162641cca116ae320a63fcca116ae31fa640cca116ae320271ccaaf1c713a6e61c85a302663a6a71ecab5029a23bc71e4fb9956a129c2d98e3c9f6f2ad41bd82351c793ed655a87c50e4638f27d9cab507e638f27d8cab502ba38f2603c877039a301c31186e89a6721dc69981cc97af21dc6038bd69abb0dc46ae83e709f52fc61b88bf101b6167a6d7c1b11b5e183a5fccbf9036138ee71d81b09f5f06c416c835e9f5b06c424285129f570a643bc85f709452fbe14c87790ec22fba7d4c2990bee04c26a7cd4f05d9361e1de80410f46215a634c3bd0646361c6344fa7877a01046c386dc9a8335041de4d499a920ef26b6c32309aa35b44d080609b130c8c0208d89089134d6191847318d136366c683229c5b38b418683229c53056c1188e29121e0422609cc1304aa056a6d5c15b17b236aa5dfcbbf0c9608c2700c2311c0238a2718c2b300f638c449381269ab30acc3c68d591a6935f61598d7d024d3e96018860e9b7f36fc2134ccd999a02ca6c5cd8b0b2613527d1c70b09a934be03d8d2f17d1380e45c8e0303e52f0e45c87d1178616026cecd9d11713e8647f81f29a27344c0f94f9f808211cc36e4de58082222c42b4bc197823792559c735134e2aca7cec73501e13e6e39a84009f331cd40284f978e6a277261ac5a3072a30d27cac5a304493e4e2d186149f23168c1384f8f8b4621ea5d3c14d100a2e9a5b9c14d0a7e2dca7c6c14d0cd93e2e0a68a2a9f1305344854f87829a17ba7c2c4a70cb204927c1c4a703a22dca5a3c4a7022e2d1a51cc4a712c628e262bc4a70ee2315a7c0c4a701f93dfe2538a249efb129c4294f7b894e00fa7bcc4a7066d3dde25387129eeb0dec17781249ee70dec1284f7186f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c5cf8b61218a2dc484490832056371c6598bed16ba2d5c57b90cd1a0a3e9454390c703ee3b545be8de10cf20f746b890171b1a2f5c71d8bed219a34147d289b716e240ac5d18b9f2032354c84490831b8e2b3c741828320d242cc85a8d10950f33546678a8717820a0c85e810113ee024c70d8fa31eb63332543cba3173e19ac5434e8396fa378433c83dd1ae2405c6c68bd71c762e7c5b08b712112420c8158dc719662fb45ae8b5715ee42f408089f70126386c7d18dd71eb7358424783b91eb636547418c0b05ba2c4a866d0c703ee3b545be8de10cf20f746b890171b1a2f5c71d90c516e24224841902b1b8e2fb485b8bc1050642f460b90b8a16f26dc5d18b9f216642da865cba3173e432685f8d4ea18f16d468a8dd91b2142fe85f8cd8a0332fb48618ce0a177080c6ec90a1217543168628b1d20323632862cbed19c237646a990c39b5e299c82550c19bae333485fcacf19a942f65058fab1e4e299c7d250bb97da3c9c6828c172173296c4cb8ef2a16f42dc7ea8fd9151e30b44cb8ef2a16f42cc4a689b714b6265c7798e4f186630b45788fd719aa2a448048ccea16b2a6c44e8fd4950f42cc4a689b71c9e189c5438cd51faa3f646678a91185e3c12859c54b06a642c666a8ccea15f2ffc80d8d4519662d745ab810113ee40846b690ad9ac2302c6ca83b8a1572dbc5b5909ca1532d645ab8e7f094239d2853cac10e0a34da675cceb1cf54296281854b06a6372a851cde116de2dac2a583531b6e344c6a04d2b9a5607da850cd531f5d290e5218caea13f2bf467b8af71ff7341c5188a35146e3fea84ecab12137344c6a0509996de409a84bcda3191e347a84acd9b178e1c6c8468d10a127354c848ced517923762810cc0f07ba2ffc6098e1b20423632847c6fd195d423654e908b82523912815d08916de2dac8154de5a1122dbc7d08de4a1132ffc6aa8e2d16fa4082843ca45210b031c10d50839dae2dbc7014e8396ba2d64741508196362c6478d507f96ce350283ecded17ce171283dcd9f0b8941e655190691b212fce4f380651c5e3d82817ca81205d4026335854b1e0941de736907719121b7c6d5900920c533766c88cdd17e63eb46fc8ce11a1941de7368c2b191230246d58d7c961b00142998de720c636448348c79185541d64f38bd720ea15f446490631aea37c43808dab1afa16d46ec8d90a0eb3b2c3bf8d5d20962b9481f8fbd0b062be27f8cb7913ce34d42e28d9b1dda37b48398c6915322f1c0d98e2718a23f8c3e78d671a9e2b3c66a812317861ea4689899d0abe32ec8388b3d181e32ac20e8ecb1b1215f446490631aea37c43808dab1afa16d46ec8d9096f334d42e2907318d22a646cd8bc7036637b47768e2718a23f8c22b8a5916f217fc7f84b799a6a17148398c691532366c5e381b31bda3bb47138c511fc6048c5e18d4f159e3354689899d0f9e359c2af8cbb20e22cf46078b790cd636241648a3117ae19a40638d5d20ea37c43778d211d961dfc8258af896f3296469a907318d206cc2e28d9b178e115c54c8eed1bda2de452c8d3520e631a40d985c51b362f1c22b8a9918a23f8c168840296f333645c784030e9a2f0a5bac8c91aea37c483ac3010e023c946d58fad201335f48048d909c4f366c5e3886b153233646db8b8f1a222f0c54f874d02463492525cd9719fd41c669a907318d217146cd8bc7054e115c54c8eed1bda250c8388cd90872314c8198a4b0872250c60f903108f6383a525cc6f1bda34d477685c51b36250c8388cd908722f1c1538a4b1c4e34d47768ded0b8a366c6a7894320e233645678cd5153210e45e38c531e0a41d48398d130abe31a48198123178626746628b7508ae2f5c659854708f637c46c484031aea29545bc877f1aba412c57c4a4b9c1e306c7138c671a6a3bb46f685c51b36353c4a1907119b22b3c66a8a9908722f1c6298f0520ea344c2af8cc516ea2cf45eb8a4b00161bbc6158df1161a2f042a58d8906022fbc6ae8fae961b37645f58d911f593fc6168840298df299452f8ed09497389c6338d351dda37b42e28d9b1a9e250c8388cd9159e335454c8439178e314c782907520e6344c2af8c692066048c5e1899d198a2dd422b8b45167a2f5c5e78d211d9635746558faf080629545f78beb20962be42d0877f1b12152c7d68d9120d213d41418c2b14320db46ba8f4b178a37c402c8c8f1f8619447584c2b89ea3f3a713cd351dda37b42e28d9b1a9e250c8388cd9159e335454c8439178e314c782907520e6344c2af8c692066048c5e1899d198a2dd41538bd7181e389c6598e0f1842307c60d89e7185631ec6ae8faf17dd30ae73686ef000a06e47bc8c2a9c4f34d47768ded0b8a366c6a7894320e233645678cd5153210e45e38c531e0a41d48398d130abe31a48198123178626746628b7508ae2cf45eb8e2718f235746f88faf0dde14cc7698d211d9632ac81884031496295452c89e720c63644834854b1b121dfc7fd8a3520962be2713cd350b8a2a646cd8bc7128641cc634903302462f0c6f68eed20e2336421c8c531e0a41d46628d4f159e33545ba82a708ae2cf46078e6b0dde00140dc8d211ef2389c4ce8ecb1956100c52c89e7185619147074c2b96862d0459e8c23185631bc58a8ff11a621aa435c8b0ca0e72d9c68950759bda34d477685c51b36) (ReplayFast.packedGroup 6 0x2d84762859d212e099482b50eb981e0f746b88cab19662bf457d87e11dbe425c1328da49b3f366c6cf8cab19662dc45ac8b5d16ae061c13289171786426486f9057212e22c43778d6118260b1c4178d671ada31e419c83a51cea37c47358307114e321479150e997da412c5eb8d5ca1cf20d40f090b0a1c32c9c5958ed51bc219e41ee8d7119562d645ad8b5704ca044c8708da4a1cb347c6d24adb964e2cac76a8d7119562d645ad8b5704ca044c6d290e197aa42be75e82631b8a323c73d4b13962642bc870900b17ae3b4c6ae8faea0172dc484490832016371c5f6909f1542294c521871b0e1a278c5e38a971eca366c6a98faf20322b6c79388cb1bca42947eb8c2d132e3cca56dcf6514da305c6208f331fae364c5718adaa1c7358465a8f5aa1c32f5c5f68d5d2095437e6cf8da11b1942564658fa514aa425286ccbd71c7542b62c18669043542be8578bd71ab9423e3f1908ea1bb181c75f502d8a0e0e844498e12a1771c1472a4a97a112420c5e390011b3637646f085b503ee3b545be8d8d173e2e8c70450af96e242248418b132016371c6598bff17da40147d7904b20323b4c58e8b29164a2cac84f8a53215e2c4c7d78ed3213e2fb4825871b14862a7468850af8a062f1c6cd8de11b1a2df476a81f7181215fc3f08f271bca305c4fb8093215e35b46668cb5181631e4799873d13c6379c5218a97154a3f3c19c8db2a01742245ff8bed16de2dac56c8ab1205642ac6898da11b3636345e38b7d0e363b540fb85b51bb2354c7d7904b20323b4c84f8a43154230242bf8f27182e1f8485c8d869487294c5358a6915fa2bdc7228da914852c4e8448b6f16d62c4c6cf8da11b362f1c8058ab12156344c6c68b7d1daa07dc2da8dd91aa6406425490bb1b0d402e5898d9b17ae38ec6d08c0f07ba35c45e3886b1b3e32cc5f68b7115fa2bec6a7900b17ce33548168d531bb216d40fb8ed516fa363486e8b131b3e36846cd8b712016353c5f38cd5205a354c6ec85b503ee3b545be8d8d17ae38ec5f690d7215a2c4c6cf8da11b362dc48058d4f17ce33548168d531bb216d40fb8ed516fa36345e389b72146436468850dda0d2433409b8283034a2f0c76f90bd2132368c4b78da52152344465d83db153e436e5608d36a1b32a6c0868fd4a1af366c5b88d4f17ce33545e389b71882364c54d8d10a05b366c5e389b717da412c80c90c7095204dc8168c411b262a6c688502d982e2ffc5e08c0903ee3b545be90c521724262805cb711626366c6a78bc71b42367c5678cd521aa402c5e38bed219a354c8259021218d402e5e1900b157e354c5ff8bed16de2dac8259019095204dc5e08c0903ee3b545be90c52132032c8168c512135402e5eb8e3b181e0f746598bed16e22bf457d8dd920d216d409b8283034a07dc77090bd1daa3e2c5be8d8d213204044fb80931c363e8c6b38c89114e31e431d8d82a19b2f5c71d8c0f07ba35c46598bed16e22bf457d8dd920d216d409b8283034a07dc76f90bd1daa368c5be8d8d213225bc0498da5219a359a86ad0d51536344286acd9b178e26dc86a8cb520163f5c6178ac51e0943566cd8bc7136e36846cf8bed21aa0dd486b8bd7178e26dc76a8b7d1b1a42642a58fd71882357486350d783ee16d46ec8d532096431c60b8c411fae2b8c52d8ef2a1ab2dc46cd8d4f159e33545eb8e3b178e26dc6d08c0f07ba32cc5f68afd16ba2bec5ab90d521ae2f5c5e389b70a963f5c6208d5d218d435e84c85fb095240647a790bd1aa60ee41f28c411bb235847eb85b5198a07dc7628ed503f62df470d882f1f4543566cd8bc7136e36846cf8bed1b1a2df476a81f70b6a37646a98faf209640641018f271882305c7eb8ae314b63bca810c5ff1eb5402e6cd8bd71c762f1c6d08d9f17da152c8058bd71c7626dc5f690211aa637642da81f71daa2df46c6909909523d6c6828fa51c2e3442810cbed2096305c52d8ef2a017431c6a98dd90b6a07dc76a8b7d1b1a42b684c8c6d8bf612a485e50c797da3ebc80c82031e4d2c4e659908921062fb45b88b5d16ae378481586791b8e0f746b88b131bc219e41ee8d71218e2d7c63690c7196a2d7c5928203165604dc8568de10cf20f746b88b712112420c8158dc719662ffc8628d8d0b6a2f045558c052036402c800896f13ee024c4a68da51f46401c7278c0b0f56025c8108db2a15b2df476a81f70b6a42b2636d017203236346a98b7d1daa07dc2da8dd8962737941ba85fb034a12a480b90191aa62c4c5eb90691c7642f46ec8c410b6a07dc76a8b7d1b1a2d845cf8ba31c1226dc8688cd5199e433c7eb8cc500463b14666859d0e22368c6748d611c361e9c82b90a9074a31b2869c43918a63c12868cc411b26433e54d8d1098db2dc4844908318da371a589c4a92032354c33c83dd1ae2405c5af8d8d16fa3b540fb85b51bb13d6e60b8a5b1de531b67eb8d9319aa353c66781e11b6531ae5628f04968f2d745ab800b0dbe2d1c6748c6b18da3a52543cc2d1de542b668a8dd91b2140866d190cd874a42a2863cde10cf20f746b88cb316ba2d5c86381f71daa2df48668b1d164a080c5958d8d201604044fb9021215a3e8a866d0c703ee3b545be8de10cf20f746b88b712112420c8158dc7202e36345cf8ba31c12431c0fb8ed516fa378433c83dd1ae2405c6c68bd71c76)) (q (ReplayFast.packedGroup 6 0x361c85c8c171d0615fc7948a43153a3442741cbc12142290c54e8d109b0f2c4c6f08d9b178e1c6c84c87e1178242845218a9d1a2134ae8728a671d4a37846cd8bc721b2282c84f8ed321423e945e087e10afe42647948c1721712c4e5338de11b362f1c38d90d91f4a3b4c5218a9d1a2143965f690e5209543d67228a4d211d43965eb8d5ca11f2bf457b908ea12b089c60d87e3148a086a734cbed0fc2412c8348d529d4b37846cd8bc71d4a42648518e69132e2a1c84f8ed321de3eba734cbed20962f5c6ae50ef97ae3572752cea5119643bc5f68e69209543be6f090ab21de3ebc5eb8d5c9cd32f5c6ae4ea5993e37846d08c0f07ba35c485590d917da338457e8afb1d4a29a45338a6b1f4a36bc76f8f4f1da643bc6a98da303d6402c84f8dd91cd232ac2da85d503ee42b46d28c8f1a3d3a9664f8de11b422bf457d8ea51e9e07ac7344ea5993e37846d08c0f07ba35c486c8a0b17da2bf457d904b1a0a3ea476f8f4f1aa6427c6d181eb1bb23a942da85d503ee42546558c8f141e439284acde121b24252867cc431b263f5c66a802317cd43a65ff90e914da433c87a8b131a5640646c390911aa5361e6c390f5219e42ba6c3cb712112420c6e390191aa62a5c6c38b1321ea433c8748a6d21b22fb476a8b7d218a363486f8bc116be37941418e83204242f26c3c1f70b6a3762695cb1d026e34aa589d0f5219e43a45368b131bc242ac6d08d9b215e42646c38d53219a17845e14d87962643a486790f51bc242bc84c80bd1b362f1c7ad90c6a15f069425490691aa6406287ad0cf21d229b48448bff16de2dac87a8ab1205642ac8488d131aa640648578a8d1b0d43d68748a6d162643d46098b251aa643ac6a98a6714d2436457e8cf71f4a3b4c6838d9f03ee16d46ec4b25982643d486790e914da2c4c6558cb317fe2fb47d790191da62c745928b2b1b1a2df476a81f7181215fc7938a531bca24244fb90571ada425c04b8c0aa1d72c74876cd8d1bb243c65be90f10b69367e76a8b7d21be245c6f24a53982e29a467b8afd1a0e294c6cd8bc71de632d46cf4c13a1ea2dc484490831b8e433c8748a6714d229b45898cab196643645ff8bed15fa2d745ab8cf7215e40647d28d531da62a5c6838a5318263b548768b7d17824312609c1f71a8a30246c68931217a305c7798cb50f62415c84b88b11ac21dac60950af963a1f84695cd8d1a563022878ced503ed43d686790e914d22c4c6558cb321b2282c5b88afd16ba2d5c67b8de11b42366c6078bc707ba35c487a8de11b42433c8748a67162643648788d531bb241a42da87e103ee3e9487590aea1e3433c8748a6917fe2bf467b8faf20323b4c3f08d07181243c40fb50f5a132242405e8a8d1aa6376483485b503ee3b546d28b7d21ea2c94595857f212e22c404b8c0b1f461b0448e89f71ace386c7948c891a0e3a545298c231de543d66d08cab15fa2bec84b8ede951b2c4c05e8d9b178e433c8748a6917da345457e8cf71f5e40647698d0714a63bcc60b8f270afe41a46c850af9da6427a867d0e9154e2c4c8448b6f16d6433c5638ab1159a40ac8488d131b36354c5e39019136e42bc86384a9182e31046c38efd03322a347eb50afa19e42446a98faf1da643a480c902b2156437c5348a6d16262bf467b8d070f62415c6558cb3215e044c70050cfa19e07dc2da90e914da43d46a28d8d1626434486a8de521e632ac2ae8e011b7237646a94db999662d645ad9019218e2c945958b2713ee3af46b682631b72302a867d0e914da43d458990d121aa37940cc8b712112420c6e38ed516fa36345cf8ba31c1226dc85c8c2d219e3f5a86ad0f521e6435486f90d716fa424c86350d1a1ea43cc5b890892106371c8748a6d095231b480c8d53152e37644db85b503ee3b545be8d8d173e2e8c8688cd52042333a87ad0f321d22c4c5b88de11b3643545e38d4f17ce435c4db8cd518da42640cc90b9185a33246884c6da1b231b45f650f3a1d229b48798b1321ea35146c681f70b6a428487b905714d233dc57e8d07195632cc0898e01215e40646ec8d52a15f2d645ad8b5716562c9c85750f78f622c4a850ced31bb2428287ac67907ba2dc45338a6914da32cc86c8afd19ee3b545be8d8d163a2d848658fa51da6341c3d890571daa32ac8449083030e044c6d98bd516b22d5c3038e1104c637146478e7aa1c72d645ab8c8f1cf543ce8748de11b362f1c58990f32132066405e8a87213e3b4c7d78bd71ab92a1e4db8aa114a62a1c7eb50f39bc243a48798de11b42303c1ee8d711b362f1c8748a67162632ac65990d914162d745ab8ed516fa438c6d08c0f07ba35c48748a6b14ce29a45898cab196643645ac8afd15f62d5c67b88cb1f4a3b7c7698da31a0e42b46d28c8f1cf5438e8778fa5164a2cac8718b2716562c9476a8b7d1bc2368460783dd162632ac65990d914162d645ad90f521d229ac53490aca1eb427c794839d1f46302c04b8e071d7a07a45ea50e39b4a425c458809718163e8c878909f1e5220bc8718e1aa1e707dc2da8dd91aa63ebc80c88cb21dd43c66f08da1181e0f745898cb315b543be6cd8bc7136e2dc46a78a6917da2bf467b8ed31e4e341c60b8c411542294c7798fd71b262b8c5e55091a05642ac86f8b7d212143b676a8b7d0cf20f746b88cab0fc20ec480b8d8d16be) (ReplayFast.packedGroup 6 0x3afa597cb27213237846cd8bc71b42380457e8afb18ee2fec6ed86df143232d478e8bfd1de62cbc6118e8a9d0735ec74650cd9bc2366c5e38b2721ea296c52e8d11213226dc6d08c0f07ba2dc48558d4f1c022a6c8668adb1d06433c5f38cd9213e359c66a8113030e32140868d9317863f546168b8f1de632d47f587110afa3a1c82d87011c5129765938cab219a37846cd8bc70e36344454690a117822d2470090d914ce3b4c7d281811f9a002c52e8c6d091e16d40fb8ed516aa2a9c84c8da1181e0f746b88b5d16ae2dac52d90f51c3632545938de11b362f1c38d8d1119562a3485085b503ee3b546d08c0f07ba43d470d8a5b219a2f045358a69213235c411390ab21b2282c5b88afd15ee26c48638da51fb632cc10587011e52359c60b8c45177932565e190e315822a7c6d283d31ac232d44418ef3192a30c45a38a891df52ef652280c717793f6e59390a10b6a07dc76a8de11b42303c1ee8d9b178e43d470d8b491c0243645338ed31f4a06047e68a1917fa31b4247909914162dc45ae8b571ac232d44418f5b1dd63ca463b8b2714b601c4263804b091e42646f08d9b178e42ac7008b6f17362f9c147849f0bfe3bc47478ef318b2308c6e68fdaa1eb296c87a4fdb9ba23a2c1938fda951b427c54e8a42a19b34445938de11b362f1c38d8a9b14863a0e7698faf17ae357256dca5b1a222a6c55389b70bfe2b147798c31185a3bec08d8fd09487290c84f4ea5920225c485f501fa03e19440c08ce51d69407e6f08da115fa2bec76f8ee1179e33c475a84751f9933966728fcca12b1dfc5a98c930ca237aa6dbcac11bc2366c5e3886b16de2dac54f8d131a8222dc6268fe31ca6392442a83db1e0a36da53bc74d20ad29d63618f04982b35d46c14bb7976e3a32871cde11786344454f8ac11b362f1c4358b6f16d61d3482b8d131a82048c0d98d251fc62b846db4d2b9a2237846d08c0f07ba35c46cd8bc710d62dbc5b58ed51b4a2f543828d131a563502874c7cf21352c9e5f6904b17ae3572878d0f11a9d31b66f08da115fa2bec6f38b23218b06047e64de58602359a695cabd024634da878c40b09d642fa857cbd71ab92a5e24f8e8ca0af37846cd8bc710d62dbc5b58e530246426a863ca9d19561c5c72287d517a92f2e28383a11795380670090c7182e415c5b89089210642446e38a97215e43c45eb8d2b14ce2fb467090b91bca12a46ae8daea0af364468a50c79c0242bc69590c71aa6415c8628b712112420c8488dc718da43c46f28b27152e26dc85c8c2d1fae2a6c6884b2794da37642da81f71daa2df46c68b9f164d42be7008de11b362f1c85790e9182e42e2874d0af1bc2366c5e3894d16e242ac6a78e011a5643a48638d5320ae41a485189971cbe3f664db90b9186630b47eb8fd915222bc4870d0091795415e86c8bed026e0a0c85e50af9bc2366c5e389b7044e2dc48558d4f1c0229ac5348d2b21d2426463690af182e31046888a451536086c6c98a5719aa3bcc2ff8be69c032fb48258bd71ab9402e28383a12161423e04a817506724302593cba3216539a60a58f650c9a399c72886270cd637f286ecb5916b602ac86e50e5953631047eb4d2b9a562fb48728a6d14d229ac7348b1d1b1a2df476a81f70b6a42846ec909f1aa63ebc593857f211e3c9a593ce6921ca29b46958b1d1b1a2df476a81f70b6a37646a98faf2142427c5938b2b14d629a45f68b5916b643148058cab122e044c1328e0120ae3af41318dc521c2296c4658de51b362f1c87190f5182943868478f26a1eb307c3b58ef29cd343945338bed19c236bc5eb8d5ca1bf04747c58e6aa1cb34ac874908921062fb45b890e5213e437c58e904b1aa642446e390f1152e25347348bed21be412c6a98b712112420c8488dc7152e34ac8788b1d21ca427c33c83dd1ae243a486c8a0b21ea245c1328de511963eac6208dd90b6a07dc76a8da521c22df41e98d8d1c3629d453b9094a1eb2fb48258d5316e2422484190911b8e2a5c4a682270e3643c458e8a5521ca43a486c8a0b21ea3eac4658de5203e36345be8ed503ee16d46ec4e699cd2379448b8d871b1a2df476a81f70b6a3762815c4ad1bd143d65508c4121ea298452f8e64a1bf34ac872909f21be09940898917195619e41ee8d7121b2282c5f68b5915fa2bec5ab902b21e2379468290171f4a415c5378a71191e423c7d585d51cf6110c3f78cf31d4a3b546a28b22a057354c6804ea58cf20f745ac8b5b16fa2f546c68b611d7a1ac476050dfa1be3b540fb85b51bb22fb46a9904aa1bf34ac872909f14aa4364844908317da2dc45be90df1d4a40ac6a98dc7152e1c6c6828fa5211a34426c3caab1552398a752d04b17d943165ff8bc1181207dc76a90c516f943c686f90f11bb1439686c8a0b1f5134ae6958cab21ca3a946f08da1181e0f746cd8bc7215643645f68b7115fa2bec6c3909f122e044c0c3909917862b6c3f0893107623b7c77090bd1a423d6c8108cb50ed633645ed8b8f1b3232347144adb9a563a948728d87213e245c84c82651bc2368460783dd1ae2366c5e38bff17da302483481f71aa63b546d28faf20322b6c46583d31e4e386c3b58f5a9b0f299c6f08d9b178e43645058ed321423e945e087e10afe42647948b13982e42e2695d0e51d4a34ac6f08d9b178e1c6c86c8a0b1626))) (q (q (ReplayFast.packedGroup 6 0x2f0c2278d2f1bc2366c5e3845721562dbc5b58be7158a40bc0d98d131a8142a675a8b451c492bb66b38b2f17ce336466a8b8f12462bac7278cb30c721e5c5768e73197642a46368be0a1532d4c22182f9215233446da8d2e94c3162473a4be19bc2368460783dd1ae22ffc5f68c0920d207dc6a98ed51b4a3ebc5ea844f1e4e0cb45f04db58b422f52526cb8f192332147f54b5b9a2a41a46c84a8d97ae2fb46ae904a9a4f2d4c63c8d5f0016381c86e4f939f2612e2794cc4d1fc534ae5758cd49c23381c708501f94ba2dc48558de11b36353c5e38a9b21462b6c80f810d185e33545f3866b18d534066f08a5d210e2f0c6d08c0f07ba366c5e38e0121b2282c68090b9132e43d46118c2d182e407c69590a11e5216d45e08c7703ee3b5470d8be516a2349a695ca5d1bc2366c5e3871b1a562a32680cde1215634046a98dd90b6a07dc76a8b7d14ba368460783dd1ae2366c5e3894d0c321c6c5b88d4f1c0243645058bed16b22d6c5a68d051f52427c52a8a9d122e39148468c91149a24843ea8fa517aa181c56d906918da06146da8ebf196e263417a806d19aa3e8c6d2834f215a399c5308a6515ce363a693cd271abd2f9652e8de11b42303c1ee8d711b362f1c4a68b712156353c5ae8b571b9a359c5978be719b233546468e9519662344575841d1b4934ae48b909ea03f29746f08d9b178e26dc54d90a31fad421e6f08d9b178e21ac5b890ab1a9e2dbc5b585e117962a7c5608e551ca60f6c6898cd51a822f9c55c866b1e0943363ea8e4495b729746f08d9b178e26dc8518fd4965f19ac56289fb165d2c9e5938d4e965f312c7824db7958217fc53acc4b14e9297684c8de116e242ac6cd8d4f1a2229746628ea5178636dc6b38b278592092c85f4ea59d4a353a52eca5d1696344459390991bc2366c5e38da1181e0f745b890ab1a9e380487a8b2f17862b6c866908718da407c6888a9f158237846cd8bc7164e43d484c8da1181e0f748558bed16e232ac11180df1a5607dc2da8dd91aa63ebc80c8be5153e2f1c4358e1b17aa1c04382901497cb34bc5f2905719b240843618de4a03f407c5a28deb1bc2366c8558b710e02369c6b38cd90d8636da6f5ce1b1daa07dc2da8dd91aa6406432881811f9a002c5e78c8f1d6543366f090ab1b362f1c5b88d4f164e2cbc5e18adb158243d452d8a5d1696324c68890991b42303c1ee8e0117da43346f090ab1b362f1c5b88d4f164e2cbc5e18adb1a222a7c5608a5d169642646d08e0117fe2fb4655822301be34ac0fb85b5181237646368d53091e012c2638faf203237ac54f8ac11bc2366c5e38b2721ea42644358da1181e0f748558bed16e22d745ab8e1b17aa35843828cb5110639547ad8cd90d8636647934deb9a5e2f9482b8cd91dd61b0c810849f1ace3c9c7478dcd18b143368668c6d091e012c2638e8d1d0e32d47ad8ef31866308c6f58cb51bc2366c5e390ab16e22d745ab88831d2a33646448f050d86359a6f5ce1b18b23b540fb85b51bb2354c7d790191e4e19440978c771bd62f941968d2e9bcb379479350159ace34dc1ab8e549b3337346b34adb9a222a7c4db8adb20b22f9c7ea810d19a92cbe6f08d9b178e2c9c87a8a5d1696344484c8e010efe2cbc6cc8de11b362f1c59390f51a2242644db8da1181e0f745b890ab1a9e2fb454d8adb219e2f9c6b38cd50e020c046c98e1b18823b5480a8f269b33421c636901f05f22d1476787a5058a3f340058bcf191e3aca597d09914ba1dfc6f08d9b178e2c9c87a8a5b169634446d08c0f07ba38045f68b71165e426452e877f164e296c6888de11b362f1c4db8b712156353c7008a9b15b6433c5f38cd91ace33545c78c851b2630b47798cb51b312cbe8668c6d203e131c17c8b451d1a3a1c7678b2f196a0a3c7ad8eeb1e4e220c5e44da7807a32347f0508799662c9c5358a69213237846d08c0f07ba35c46cd8bc7044e42ac5ff8bed16e241a46048d5303ee3ebc76a8e1b0e02082c1e98d671e4e36946228c17210d40560fb90151f5d2f267d78e1b1aa63b545e48dd8a19b37846cd8bc7164e43d452e8b4b2132368460783dd1c022ffc5f68b5d16ae41a46048d5303ee3ebc80c8ed50ca2386c8668f271eb632d47438da71ac143366f08da116e22d745ab8c5b219a123c2638e951d1a323424f8eeaa19b33bc6478eb29b333a1c6cc88e094bb29746888b2714ce42646f08da1181e0f746b88d9b178e1c6c70090d921ea433464a90cd14ba344459390991bc238045a68e8314863b4c8578fae9487427c54e8a4320b631b47ed4a439b362f1c87a8da1181e0f746b8871b17fe2f0460490a103ee427c5218ed504ca35ac70d4c959786325476990a11f4a16d45e0818103ee2d247e68ed521c6002c70d8da507a6425a64ad09f030e2a3282dcd9b178e43d438d8da1181e0f7484f8a43022609945ea8e2907a634ba7edc2f9030a37846d08b710c0e2f6c70888c51dd53a0e8668d111d062a7484f90a11fb62f02741cb4d219a37846cd8bc7164e43d452d8a5d21321c6c6d08c0f07ba380486c8bed16e23a0c6368fdb098e427c5218e8d02262cbc7438cb51eb642f424f812f1dd6220c7144e83964e42646f08d9b178e1c6c6d08c0f07ba38045ff8b5916b641a45e08c091aa642840fb9019213e290c76a811317aa181c09785db1d06) (ReplayFast.packedGroup 6 0x4142809ca6b2026400a888ccff1afa3022887cfa71f3e44365b38d1296b733bc5ad50d3958a434a885cac515c23fb2741c5031fb633345cd8e82a2133f3c3d28eca95df15744a68cc5211e2cbc7338aef199d441e62089b71536385c7d28d0512ce40846c990b0a0d730ec8354bb38f5238227fccc3b1ff1377e5a48dde9e43018c5a584831742113c1478eb30dce28840e98d991ea235947908bb3171a20ec7664fd197fa3b8a614ccff17e134266848f249b1b10e48124e0b82ea36ca87cd0f90cf20f746b88d7d0b6a382c76a8b7d163a36346ec8d91203937d60c08df518ee30a25f2cbe51fa1304606f8a5318224342882c089132e3be2684cd091f59326e5ca8b991935440e5628ae30805395e1198e56a02f2a6c64a4c13a182310c7eb8d93182543e687c867907ba35c46be85b5202e363466f8dd91b2144066b1873ca1ff42347228daf1b522faa85dcac1153e42ea87ec3e91d7943ee2c48c891d2143e65be8ed51b2e42bc81150f79e6e15ea866ca9d02264332849d03f1bf1380e5b28b611c05435e6418fb49b7340fc5fa50f38cd6302a86acac10bc23952721c0b90576390a868c7b91d6535b60908ebc94a705943f48cda9dbb31cc76e4d9f88d224747314cf79b2e416a875cac51df52c9624b8e44951331cc5444ddf98ee377a814cad12051304e01190b095131a3c5ee4b4788de4232618cc5b19123a4a611cad715a6308a80ac243057e34b26cac46f07fe34b26a4c79f0e663cda701c60714653b5e2228d4c9ba72b4456a8dd31dae2ac47018d9d1a91411e07c8089208d346e5a48c771a32346c6ca8a1917fa34747458c6117bd3fe61d590151ff12ef66308e88a18f2c5c7484fa399662df41ee834f0a8e3e8c70d89c318b63a226e7c4d91996373c66d503fa07e28dc6864af79ffe354c6ec8d7d0b69425e6ab904a9a932d9c6a44d9993e63662871cbc71b3535ae1418eb1179e31dc0058cd69fb7333c0118ccc9dbb1a3c1a48bdf1f0e3b72857ca671b2e42ba5efc68f17bd30a66e78bdc9fd330a47f45023a046415a82dcce120463eb2857cd0917f132be4f38cae9487316c1058e769d07064c6e44c9598763fe25efc34917bd2f265e382a70da634a46f48e0f189e375c5ce8d669b330bac7a64deb958e2b3477e4de58326335282bcfad17d5405637a8fd2a07f40fc6864dc39b2e370c57c8ce119fe350c7d64af9a07e2be25f0cd09203934ae0258bd118b633b47f04e998c5e427a86ecbd71aba4062636c9b11b4929265248e4a96bb1f3c530cac31fc538a656284390805349e17e8ef296b7131c76150a986e637ba576ccb51fd530ce5619032951b0cb43f48d1f088633bc0558eb29a0319ac62589fb1e69438670d8ed49b2b31c46ca50858276421256dcb511abe377c0ba8e08a06f141c1ed8e54a19f18e44918e669fb3102c2758e08a147342c6e650ef94b62a6c7eb8fd5185e30b40868cf91dea37f4605cac51e1938ae7158cd097cb3d9477b50358bfe296c6178c2d206a3bda7adcc411fa1401658e90049c031dac60f8f32a1db25c44808e08a00b40148764bff97fe2c747008f5b17ca2fb48258bd71ab92f9653690ec984725c448090b09cf72d645ab8e7a9eb7364468a501f9cee358c2474bffa0322f5c6ae4dcb8a06078441a8dca9cf71fa473d5089958a36fa808cd4f06a6152c8084a5d9a9e05d404a90be9b2b095c66b4e019bc2366c5b890ab1c02365452e90892106371c5ff8bc702ea407c8474bff9786421c68850d99a9e18ec2e490bea03f2cbc66c4d959b2a407c6884d9594ba365420e8819195643646f08da1181e0f746b88d9b178e2ffc5f68c0920d207dc6a98ed51b4a3ebc82590b921ea3d6c6118e1b1e4e23445f2832d1162368c68f4d959b2a407c6884d959c02331452e8de11b362f1c4a68da1181e0f745ff8bed181241a40fb8d531daa3ebc825901916fa42e44cb90f51846305c7288e4f1c363c9c6598cb705c62f947d183b9064e365460550d994ba436448b909f21de3b4a86cce01198a29746f08d9b178e26dc5b890ab1a9e436450590a31aa641a47ec8fa9213e2a8486790371ace336439d8adaa14734547d790a320d2364256dcadb178538067008d10a1df43bc7d74aef8f2e335256dcac11bc242ac52e8b711b36353c5e58bc710d626dc5518adb1fae39546178aef21c12a1e7f08c8d1c353f664a689971fb2393a851ca5d214637846cd8bc717da3b4c682909f132e2a1a767cfcd0f4a3b3a700ca5d1bc2366c5e38b712156353c70090871786340480f8a8d217243d46198c23185a2bb4655841d0aba42a46f08da1181e0f745ac8b5716b6349c63c8bd51c5233f46978dc5074a2982854cd67165e2f9c66c8cd5124642a45c78b531bc2366c5e3837d1b42303c1ee8b5d16ae31b40c2848f05f243746688e291976323474e8cb31d2942a668a90691b212bb65468a5d1bc2366c5e390b9182e30b46198997203e421c5e18d0116a60df44a68da1181e0f745b890ab1a9e38045768a8d14ba37846cd8bc72172308c87a8997203e421c5e18d0116a632e46d08e0116e22bf457d8b5b18f2357c67e800b0dbe0db46858bcf1e323c7432890a914ba32e46f08d9b178e25345b890ab1a9e2d745ab8c891d323a547df8cb3173634aa854cced149a3d548548de11b42303c1ee8e1b210e)) (q (ReplayFast.packedGroup 6 0x2d4c5d18b1d1a9a0be47ab8cef1ebe1ee44f98ceb0e5e40346fb8f63166a1a3c7e585c6a23f2c8458f8bf5207e447c6e950fb989a3f8c76b8a1d21f535863dc8cef1bee1cbc6754bbd977a3a8a673c5bb0f7239e46738df69a732c8458f8d38992b420c6328b53192a35840d28c991b4243e46fd8fa1174a44846e3911d19be344460990691b2134e617c88c91ec2371469c4c959b4243e46ff8c6516a637ec7d08a37192a420c5618ba51b4243e48908dc71aaa2e8c5cf8b6116be35f47188dab128640cc65d87cf1d22430264ac5b51bb2325288ecb6116be10a4748c81d1d8a167410f8d211aea3b2c5c28df0a1f736ac6d250e59842003c87250df9aaa2e8c5cf8923165e42c27aec0c71b494396627888d20553abe5eb8cdf163a36446ae8dd9208616d40638e309a7316ec5b1c2eb1cf131966d090f90b8a2d2c6328f9f16c638ec87c8da10b8a31947cf8b4b1a2228dc6aa89b7163a34e46b08c99034a17ec7578dd920d216d487290b51afa3e946d590f517dd3abe6c88cde9a73420c6d090f91a722e9489090cb1b6628dc75785b51bb2364466f4eaf957a35546be8e311b56250c7574c65a106368487c8d39174a44848658db3157a28dc66f8eb90b6a37646c84eb9a1062e7c5d18ba51b4243e48908dc72016344454f8d5510d635f46d585e121a640dc8584d399b4237fc87c4d6181be2d845af8b21163e3a142ce8bcf18ae16ec8684b63a1062d8c5d28da121f244848658db31b8e337c6628d6121ce41a46c850e797462e7c8734d6196c22d7c0d28cfb9f7a33ec7474b63a1062e946d090f92242371c5d18b9f218237fc706d083174a368487c9121219636cc6888a9f1b8e35544358ba3173e2af4626911b116e38345b18d550d8621547824b63999e3354891c5e715ff0f6c7244e0d916e2af454f8d5510d62e8c5cf8d251c1a42c25fbceb515fe2fda5bfcd8316fe39aa51bca37156a448c5b18b5f16422c7c6b090f91b42171469c912319be3ae48418b1f1b422c8463288b118ae3d748918a37156a437c0be8ba521f244846e38ba3173e43ec8608c791d2233aa75cce310b6a37646c84d399f3e448c51b8ab521be12bc388817d14422d2c69c8ceb0bf631ec3978a429a7333ac5d18b9f16c22d7c2fd91170e5e3a3c521877f18ee34e26b0cc571a6222c41908d609d230a0c62d872f1ced31968419123146e2e946d090f92242371c5d18b9f16c62d7c63290fb218232247488c5b19d531968918cdf1c6216d46ec8d90992b364466f50df96c62d7c7898ce91ac332046b050fb989a35543e78ed7836629827aed083146e448c5d28da121f244846e38d5517462e7c7ae8e3103663b5c8418da1174a43e48908dc71eba448c7188dfb1f42432c5d18b9f16c62d7c5908b1f163a322487d8cc52166402c8348db31aa610a46e98a351a1a37e4063904318b631ec86f8e90a1f7420c6448da122462e9487c91211b8e3d74718841d1a2235544db8b6316be2c8458f90fb20d22a6c87e8dd518b641b474888b1091e315c6b1872f1cee3a2464c868f192a301a87dcd9119bd3b5e8608c4d16b93d7666f85b51bb2364251bcda11bfe43e281cd083174a368487c91211b8e423c6aa8ba3173e38c431c8aee99d72f5c58e8d5d19d6410a82ed05d015608046798e02a01b2d3c141872f1d6533ae5eb8cdf16422c7c6ae8d911ba6376451a8d0d0b6a33ac6fc50b78a1631ec7354dd59c7635544db8b1d2086354c8348dd5216e42d48064dd59c762c741218dd499d7031c71850fd82d243926eac2bf2019304e6aa89b717462e7c60951178e5e17ec8684c139536304a891d123222e368487c8dfb1f42420c06f8da11afa43e46fd85c5174a2e8c5cf8b6516c22d7c5b38d41156241448658e09136e21ac6ea85bb05d643f48418da121f237ec7d08ab1174a432c62685bb19d632845a587b91586298481c8cbb1b6639e42228443019e33bc6b28a36a1fb430468885eb0f7239e43f78da319e6167487e8ec5177e331440e90bb1b65445e2da8dd91b22337a891d083174a368487c91211b8e432c6aa886b0b8a2e8c5cf8f9f224632ac2278d111b66402c54f9117157a394c81b8ab919aa333c3358f04a22f36846ff51239aaa2c8458f9123210616ec87c8da10b8a37ec5d28ba3173e445c65089571a822d2c3dc8ab120a23e8486582eb13e6446473c8443060e033c7ab8cef1eba33a46b28f8b21a237dc59a8b451dae2d8c5af8b1d191243ec6328c5b1cd63a5c75c877722393b5e860911b1dae36ca891cbf5207e447c6e95121956237fa88fcbd71ab9374e6708b1d218535566aa9083174a2e8c5cf8e091ba6371a88ecb850b8d446e55e8c4d207144668418ba51562432c5d18b9f197617ac3ac90c11b66313455e8fe2a22f43e46fd8da119d60bac7d050bb914a42ea6eace3b01be2d845af8b21163e2c7478d8bf50e2240fc7428dd51d8a338464c85fb198a42f468890e5178241a484b8d53207528de6fb8b451a9933ae5b18b5f19d635827decc790d3a357a615cb4918552be65728af897c333848888d431f594286850909ea03734d46cd85c49c5b3e7c5b68d129b3b42bc6cb9022a107355484190f91b3a37ea5beca0b1c772f5c71d4d559aaa2df476a8e2d20362f8251aca351462279c51b8fbca22b28ec6879092a2273ed429950519562) (ReplayFast.packedGroup 6 0x2e7c6ec85b516b636cc5608f1b1cae38c470190c10962162475c4f1ba1062e946d090f92242432c5ad8db31bb216d45608d11153e35f46328dc71aaa21ac2e28ba3173e2d945b08b5f1e36331480590e71f3e41a40d28d7b210643e46d085c5174a44848658b5b1b662e7c5d18dc720163e7c8739069034a33145a58dd90b6a35f45b08b5f16422c7c655874d114a3b0c7188bbf0b3a02ac5e78c570b763aca6bdcd37197a1c145df822301563b0c6bd8a329d733ae47cf4e039b4243e47068dfe9caf048c6ff4f1ba1062e946d090f92242432c6d98ac11a222a7c6e38d5510d617145d18b9f1ca61d342f08dff1c623e7c70684b121812d6e8418e3b163e2c845ad8bf5207e368478d874b1bb216d46be8d7118ca32cc5d290f92242371c6aa894d0b8a2e8c5cf8b1d1cae380c5df8c6f210638ec72b8da11bb216d46888b1f16422d6c5fa903f1e3615f43888edb16a635f46328ba521f244846e38d55136e2e8c5cf8b6116be2c7460990f91bf62e9440e8bf719a23b2c5c6844516e5304e8608c131d8633144ea90691886441c66490bd19aa082c66790d31b5531be7cf8c6f0aba3ca486085890cde1a846d590bd1b1612b4823887f1cc531be8418e3b1b4237642da8e311afa2c8458f8b5b1e361d2c72b8e03177e34445fa903f0afa1b7c6988b5318ca2e9487c91211b8e37ec6aa8ba3173e2c7420e8c6f083a35c46598d55129a2e8c5cf90df165e333c66a87971f662df471d841d196635544a68785163a050c3cb8e61219e265c8238faa9f673ecc7304c6fa1822fdc637813f217a411c8839069207231e48844f299c7615746598d55129a2e8c5cf8b1d21be2cbc6678cd50f2e399c7309047095a42f44688daa9f6712b46d54e038156380a72bd08316fa38ec6d08dd90b6a344458f8b2116b62fd481f8d7d1ae231946598ba521f244846e38d55129a1e142e28ba3173e2c74655877f089e16847cf8e31177e395c8418e3b1b4237642da8d7d0b422efc2278e3121f217143bf8f9f1956344458f8b2116b62fd481f8f1b0a6634c46b88c6519662e948908dc71bf635544a6861917462e7c58e8bf718de04fc4828c89217a362c823910710fe08cc73390691cc6331463c89971cda34146608fa510b232c272bd0c121be2cbc6678cd502861e5c73090cf095a265c8238dab1f5734147d58fa502f202e472b8d8a98df43e46fd8bf7064236842e28dab190631bc6a08b8d190e3eca5add0831b4237642da8d7d18ca2e9487c91211b8e17144f38b5b19561dfc22785a11f3e38c45df8f291bfd2d6e5ad8d109e5329646aa80c70a5234446b88cb3054e115c5d18b9f15863abc2018dab132e19ac6678cd502861e5c7948e3b1aaa1e1458e813f120a2fbc6c58fa50172395a794d0c10f9e3ca25add08317ae279c87c8da10b8a2d6c7cf8dd90b6a35f46b88c6519662e948908dc71aaa0df41538ba3173e2c74767908313ce296487c8da10b8a2d6c7cf8c251bb216d46be8c6519662e948908dc71bf6355415389b719862fdc6758cc5211e41a487e90eb185e30b482e8bd71536311c52c8c251aaa26dc58e8ac31df6046c7ea8d5d202941766a08b8d20ba2efc2ae8dd5027e36ac007902a99d743e46fd8da117ee1ee45a98ceb168a3e842228ecb05f233bc6b085bb1bed33ae87c8dfb1b4235f45fb89e718ca41745df855d19d637fa767d0c121ca437c5978dab199e33547678da121f237ec5b38fa09d9f3504626838d14c21f3c71888d10b9a362c6ae86652086311472c4eaf871a30842568c551bd133ae52c8d5508ae2b0c1c68403095a36ac2c4813f19d52fde6d08bf696b7420c4f38da118ca2e9487c91211b8e34445ad84b106023aba5adc9e714b230945a98b6116be304c51b906913aa2d6c7618b450b3a131c6908de71d9d28de5d18b9f2182310c875819319aa3f6a875ca9b188e35544db8ba3173e33247e98cd5023643ac6674bf788523e825adcb6116be2d6c5fb4c1399320694609906898cb319451b8da121f2171466f8c9519561dfc2278f9f212e2d9c6a08d4518de36ac6be85b51bb2364284bd0f91b423e846fd4c6f97ae06cc5618d5508ae2c8458f84ad080629646fc903f1aba374a6a2cac31aaa0a9c22b8d4516422c7c6d28e311b5616d462a84ad143a31bc201903114b2425c7fe50d79e26435a64ad08318ca28dc5d28da121f244846e38dfb1aaa35145d18b9f1bfe3e845618c9519761d6421490fb2181325687c8da11bf63e846328445192a368487c8dfb1f4231945a9911f210638ec87c8da10b8a32547cf8dff156a37ec7d08c6516a628dc5d291211b8e35544db8ba3173e2c8458f8b1d1a723b2c6a68cc5168a344473a82eb116a3c6c5fa8d31060e40fc1908dd318fe354c73e8dd9065a16d485e8d7d208e43f46d58bbf20d204045774e7598ca2d4c51b8b21163e339c78d8d31060e0c8463f8e74a23f447c7b18c6516a62e8c58e8b8917162c1c5828b011eae31945a98ba3173e2c7459b8b451bee1b9c00981d31c3235447a38bfd1aca3e342e38ecb19d6336c1418ec71f9631ec5de4f579a9a0be47ac8d631eae33bc7af8df71d6633ac59a82830b8e3f2c6398bbc9ec73d8c59b8b4513e6358417c80711dce3b2c67587b916a62e8c58e872f1bee1b9c6a88f471e9a171c34789c31f960ce47ee4f6398ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ab66788c7719ea406280dcbff1932406c7594f73991e2d6457e8b6f15f62d5c5b586e70026074c7a78dc51ee633c40c08e371a3e30043428eaca037194480c4d3597460f746b88d151a6a2dbc5b581232136401269acda503ee16d46ec8d90a05334546c88bd720d22ffc8148beca1d32dbc5b590e8976f23246908d750b3a2edc6f85061990a2e3c8304d559aaa2ac469a8eed2192406a71dcd552035410671d90409bdb355469a8ded0b8a3bb46078a99167a366c5e38d4f08ae41cc6348d1320e206cc7138acf18a233547f18cbb0f9e048c6b38bc30abe26743d48b7913ce3fc46ae8a5f205e41d46c4900920ee31e48348cdca0ef2fc467f8b0d20ed35765bc8d350b8a366c7768ded20e631a454c8bc70366389c6288fe30f9e359c6a78acf19aa048c5e187a91a2626742af8cbb189241c46138b3d181e357469a85c51b363bb46f6907318d22a645e381b31c4e31447f187cf1ace353c5678cd502462f0c3d48d13133a157c65d907108ae2cf46078a6b14b617fc7798f050e6e100c2c78cab083a36f47658d8906122dd47b489671ce1357683a8d890cd63c142a589e717e233fc5869077186e31e477e906914c6337283dcd550cf2362483d8f9ea10735546344db39b66420a800d001210533f66aa8cfc964735545914edf9aaa3b7a7a7cd551e9d3e9671d8fa497af2f5c6ae4ba79aaa2e9a774cd551dd13bae6aa8eea9eab35547aa4f239aaa3c8a770cd551dc12df65be8fa89e3b355478e4b9f9aaa34d26e3cdc721052e8e6aa8c0ea1bf2fb45349002a1972fb45359002a2432f5c5f68bff1a2a2dc46c88d5d200a42448348ea5213240a6121900294ef2b0453b4e0ba1062f1c7058e08a11f420c6e3908f1b6643646b34a5d94ba05d404a9028a10f421c6884e1395a22b547094da197fe2fb40449002963b2ffc5f68967200540165eb8d151b22357480290189aab2f5c6aa8b1d1aba4062619ca1d18652e964988fbc9aab2f5c8418d5519562e946d090f92242432c86f8db317462e7c6e38d7b21822c846ae8dd3146a2c7c6868df918ca2be466f8d91207e17145b08b5f163a344487f8ac116b632646ca8f9f20d21a745a48cfa9aab2f5c5908d5d1ba628d458f8d0d1bf2319457c8cdf1b2237642da8d550cd238c26aacbd721062e946d090f92242432c86f8db317462e7c6e38d7b21822c846ae8dd3146a2c7c6868df919be36446ec85b51afa319457c903f1bf635545208dff1f4244648418e852106368458e8b211ba628d458f8d0d1bf21f8c8218c7b1c0a2fac6d78a41191e2a945288bf5174a44846e38dfb1aaa1c6c2e28b6516c22f446438d411f420bac5b184430fde358c6798e771d1232645818ebd177e02b45924e859b422c745908dd3146a2c7c6868df90fc6410c63d8e0517d636bc5208aa514a22fd45d291211b8e37ec6aa871b0b8a2d945b08b5f1bfe3e841758b63019e1fbc6d18f8b19e6167474b8b851d822efc05684971c8a32643cf8e851f3d437e5eb8b211aba374c51a8b1f1a1a37e466f8d911bb216d46328af921be2f5c8418e0d17462e7c5d28da121f244846e38d7b2182337c6c88b211aba374c51a8b1f1a1a37e46328af9207e171458e87e3208631ec7028beb1b5e31bc6d085c516be2c746ca879f20d2376c7cf4c6f98de28dc5fb4c6f97ae2c846ae8dd3146a2c7c6868df914a2355438d908d1a21437e3348e30946f245c40e8f9e9c1b2f5c8418ba3173e2e946d090f92242371c6bd90c1164235746e98a35163e34346fc8cdf1b2237642da8c6515f2171458e8cab0cd21f8c7189043136231ec6888f9f1c0a38326bdcda121f235ec6ff4a75957e29d2706cbeb21fe1e7c6d74d7b97ae2c846ae8dd3146a2c7c6868df918ca2be466f8d911bb216d46bd908317ae368487c8dfb1f42330c5908d5d1ba628d458f8d0d1bf230946328af914a22fd466f8d911bb216d46be903f174a44846e38d55054e17145af8b1d1a22383451b8ac3071a41a43f1904302ca31dc86f8d111642374c51a8b1f1a1a37e45288d5508ae36842e28b1d195626c420190ff1f3e265c3cf8d2ca1bf2d8c6ed84431f3e358c87289171b56439c87f4d7b8cd238c2873cc991c292d8e5908dd3146a2c7c6868bf505d637e46aa8b1d22321f8c73c81652085444e8898e6a97ef2d3487c8dfb17ee36847d08b63088a3b2a5b1cb21163e0be44648f611b8a05945b14eb98f8217ac6f8503fa1062f5c5d18b9f174a368487c91211b8e40fc8608c6519be2c8458f8b1d1b2235746ec8dd30b6a28d46868af91bf219a4718866f1d71380e7fd8df8a07f2f5c5908b1f207e2f5c63290f91aaa0a9c6d085c5163a380c6ec85b51afa439c6228d5d2086374c57c8d7b1f3e43946d588d10cd238c2873cbd71b42380c6ec85b521f235748738c4d1bfd439e8418c651ba62be46d08d7d1ae232cc5d290f92242371c6aa837d054e17145d18b9f163a439c7cf90e5165e437c6d58ccf1cb2335433287e31b1605e4821503f9bf240fc6ae8dd29af71fa43348e30a1ff2a745288d550e362c7487f50e798ca374c57c8b1d0cd238c43f48eb98fc6410a701cd9119bd319666f8c651b213c6e0d28d5e96b72e7c5d1900b1a222a7c6128d5510d629642f090d5206e0b9466a8efb1892333a632d08318ca2e946d090f92242371c86585c51746) (ReplayFast.packedGroup 6 0x42746a78cd5178e21ac5608cbb163a1b142f58d9b096e32ec5ce8cab030e17846e68add17362f1c4358c0519762e7c69f8cd51a2644343ac85eb158636845b785e71a222a7c57f4dcd87ba373258ecd251a21420e6028cfd2105427684e90f89b9b35c482c85b51b362f1c68990f91d5a37646a98af91a823e7c619905b1b2e3b5470d88831b9a1f8486150599d5a35f2851d0c315f137366428e87098e1c446f38feb167a3ef2685cead22222fc2602c6d315a62b5c6028b9d174242c267ec6d31a262e7c6028b9d17422c526d0cdb31bfe30145cf4d579632355c86151159d5a365c82d911495bf2b5456f9029978e382485050e99b2234547d68b1b163233846dc5121a0062fac6d78be796362c646dc4d2da006424c6964d35932e3bda5e5cf251b223eb25b5cfad210f338457c4d1f971a347a856cbc70852366a74cc2c90abe26747e488c91aea37c41808f251b223eb2825cce11b223eb27e4cb4d1d912cb66178ae11fa5384684990449a3f142c85b8d231d912ffe63d8e219e4a36447d6509f8496321463d830116fd2fb65e38b671b35437e7568bc7200238ec1ee8d7120262b92849cb1b1632424a5d1d0031469437687c8ab120ff395c83f8d9aa14342846e3509197362e746e48dc6a1432db46cd4fa1811242e2656cad3165e2f1c71d4b0f95522abc2724b159aaa298e5698ad721613dd622289f31ee941465c7817516a23342717caab155239825b7cb6f16da38bc8288ab11ace401c71d4acd8ed6307c6f44e2fa1f22db45b38d412106301472b4fa594da29cc7d2502593e60bac7c24f218b763c82734ca731cd1303664f8cbf181936365688ad31b1930462fd872f182137d65a4857f1be934a66948ad32049349654f8cbf1a492d7662681b316b93fe654d8ff8a20b296c60b9104995f38bc6574ff5959a3fd27f7ca631fdd3fa658a8fe8994f2c3c6534aad955a2b2c6564bc396de2f0c7d04d9b96de366c7d04dff9786171272bcd9b0b89438e560874d1286100c4e690f908ae438c72b8dff18aa3fda5abcdd91b21339e5a58ce69b4f131c6d34bb785922eda830c73b20c142de64390b69b9f15fc6e74bdf98e62f7a6b5cb4f1ad540de54f90369e372d3c78d4d27983e349a866ca55219940d6562903497b71c5c5ed506b953641aa52eca5d0da5380652d8e00949b1cec526500f993e403a81ecae52079432e3998ef2a187430c670510d973e4434841509ba1f22da45b6909a9ddb2e7c2e28eed19b2366a5b8cd1520ae37646c84d1594ce37646c88bf896df37ec87ccead21f1426650c8d751cd542ae621819319913bc645386611de1369e4418da71d0d378616a8e60a00b310c7e94ead9d5a37848024eada00a3ab4855909917ae2dba5acc4ad1cc142ae8558b5921c621ac6cd8ead1a2a2dc48658cc521e23a945ab8bc321422b0483c9090a197432c5b88d9b2156353c5ac90e310d63ab486e8ba307ba34546c88bd71bb23ebc86f8bed0b6a3b4c83481f7213e31dc6888ed5153a38843f48bff193226c45a88bfb0016368c6478d1e9c432f0c56081871a4a34dc66a8cbd0e0a127c7108bd5001627bc7085091830e394a865d0cb17460f746b88d151b4a07dc2da8dd91b212d5e8558d9b1d5a2dc48788bc117ae437a5acccbb1b36432c75690dd17460f746b88bff193234545b88b5916ae36445eb9005212237645b790df17da42642da8bc103ee31dc8788da50fd2323c73f84431ac6379c66d8b2d1f912fb65ff8bed1f5e412c7698e991e4d432e7568bd72195437e5ff8bed1f5e412c76983ff213d432e7d790cb21be3b4c856909e96df2ffc5f68faf20963b4c399909e9d5b3ab48028de116de037c2279099210e2f0a5b7cb6f16d640145e58ac31a2635025e5d00516de2dac5e590051bc234d45e18ba307ba35c468a8be7200a3ab43bf90991bc2438c22b8d9b16e242ac6558ba307ba34545f681b3224243a46c88bd72052359c6ec8faf1b4231e467e85b51e4e342c0fb8dcd1daa386c818904aa24306cc8028de121c6366c8558d1516e230cc5308c4d1ace44848028ead0efe42645d183dd17da386c5eb90291f5e368463c8cfd21463c9a890ced503ee16d46ec8d9097cf36940fb85b51bb236425e5cd131a8134d66888b71200a42ac6f08d9b1a9e438c4358ead19562e8c1ee8b6f16d632fc54f8d35179640145b78b6b157a344c6a04bcb9a6e394c692870517963354689909917ce35041118ae117aa3b5c6974ead9d5a40127d2cfa51a093ab67568c9f17460f746b88bff193234545f68b71215637848718d9b10d6353c8908bc3154641646c88bd7205237647d78b1d213216d479381f71daa34445a590bb14ee2f545468da4a2432d4c6f08d9b1d5a327c6478bed16e22dbc5b58bd7224240a47d78b1d21323c9c84a8afd20363e246b286e70026371473d8bcd19a23b2c5c7828f1ea9425663d8301212a4062756cc8f1a2a3ab46c8906720d142fe6a787a90e7642fa833cb5315fa33c45a98bff19322dc48338eb31a2211d47a78fcc95fb2ffc64c8afd15f6074c75986511dc13d3e0ba8095174d419e5a98bff19322bf457d86e7179e419c7e681811dbd419e5b88afd15f605d404a90671e9d3ab66478ba307ba35c468a8bed1b222f5c7d790cb21be376483485b5169e07dc80d81d31d5a3dcc79390851b49)) (q (ReplayFast.packedGroup 6 0x2f4462d90d11fd61dfc6764e2799862f1c86e90a121563a0c7134be1a0360f746b8911117c240ba74ece9d15ce396a7d4cbc7181a36cc5cd90dd20360f746b88d7d0b6a376485090951b222fc47d68cff2222365c7058ed516a233842948a31171e406c1ee8c8f1ff6031c57c8f251c720a0c5fd800b1432379c5e78bfd21a232ac3bf85a11a56392c5ea8bdd0466270c6d84e718e323d9c5f64d77984235da5bacbc721ba42445ba901b07ba35c473890ab098a3d9c5f64e71a2222fc26e8c3dd1c362c3462d817d1ba241125bacbc721ba42846068db31cae18e47cf90ed08ee10245c78b511c7234d480d83dd1abe1b7c5868e1b1daa365c6144b0d991a220c7f54d35a0360f746b88d7d0b6a37646a98d349c73406c1ee8d711afa16d46ec8c771e4a36447d64c0d978e43748488503214230346668ac107b6179c724896920360f746b88d7d0b6a376484a89e71a822fb269ac9310fc2410a7b3cc4d15f706cc7f64d41989a0e347f6507595822f1c86e909107b6140c8508c0d199a179c724896920360f746b88d7d0b6a37645f68c4d1fda0e344f39094981b2f1c86e9091158230341ed901b07ba35c46be8e5720ea35046628afb049639248888c0917c23e7c3188f671a86342451a8e11183229647a28d3520ad350683a8b59178e43748488ac1181a41d46428bc721ba424480d83dd1ae235f42da8dd91b222fc47d68cff22223c946cb8ed51bc235027a2d0df200203e47a24b59a0360f746b88d7d0b6a376484a8d9117e2279c7d68cff1e4a365c0638da4a1f3406c1ee8d7118f244445f84f4581123d126f0cac120360f745e38e57196612c42c486a11f3e386c6d885070bc240dc25680f51f3637826a0cc791fe239ac0028de720360f746b88d7d0b6a37646c88fad19c242544f387e315f233d45b84ff1978e3fc283acbc721ba42445608c0d20360f746b890751a822fc48888ff11495350683a8bc721ba42445608c0d1a822f1c86e90911582303480d83dd1ae235f42da8dd90cde42546c88bf102ca43e48884d4197e22b045e390dd2122406c1ee8d711cae33fc8888d971daa36943a68d251f360b546a08cb30602016409f8f9f1b62386c28380f516b1292e80d83dd1ae235f42da8dd91b2236245f88cff1b2e3eb4670909513ce28c45608da50e9a3494318896901163e6c7a08f2d1f1e3fec16a8af9169e2fec50c8bfd1496406c1ee8d711b4a1d3464b8ac1178e395c71c4a4b9b762dc271cc301027e3e7c2838e389b1315fc69e4e399f5a3384708901b07ba3b5471c8e1a9a8331ec6428e6b000a379c80d83dd1ae235f42da8ccb16e130360868c0ca1f3373c69e4cdda0360f746b88d7d0b6a376466e90f91d5a328463d8c8520360f746b88bc71cae0e342948d411722362488986c517e236945254cdd93ce4252716ce2d21f1404e75690129b3b3ab46ce510fa21e43e25f0cead17c14446756911099ef3ab467b4af79d5a2bda857cead215d370e7568dc2a1033ab48404bf39d5a2fca7d3cfa721f13e7e7cf90f89afb3ab46be50779a8243e262bcead18ad38c67568e30a0132abc5548a929b2f3ab46cb4d599d5a35626c4d01b07ba19bc09f8be8a0eb3ab45e390dd21220f6c560901b07ba35c46628afb1c9216fc7b68cc922222fc271cca4114b228b425684e51c721e5c7278e611f12151c70f502f9a862f9c8224a5f83021f847e64d5d9bba227c6e74fd9978e43747ec90a09fd33fa478f4ff18bd6366a5bccbc70eb2366a71acbc721ba42846e58c4320ce3f4c71a8e489c4f1fe47ca8c431d3a31345f64ebb9d5a406c1ee8d711afa16d46ec8d909657255c7da4e739e7239cc4c88fee9de33bc46f88bc51cda2cac24f8bd119122f7475d4bb3978e43745d990a0a0e31f3c5f64c698efe12a48684be5a1f2406c1ee8bc71cae0c0409f8f9f1c36090c17e8be4a0e70d045448c6117bd303e1258c9094a7136452950c9a1f20ffc121905f15f23e7c26c8b4b182142168308e089ee72f9c8224ee18126248c6268e9c95f72f1c86e90a10c7617247044e2396920a3c6158e231d913d3e75690810dbe332a833c8b717d93f9e54a8fe69b73157c7044ffb9d5a406c1ee8d711afa16d46ec8d531f5e3b4c86f85830cd232ba6abcead20360f746b88d7d0b6a37646a98faf1da62be48518d5716363fec5fa4d0f857e42d251dcead1476343c67b8db8a033394c55e8bec979b048c5f64f619d5a2c6c58c8f6097671cec5d94e7b997e2f1c86e90a1012a382a7c4c7331b593a8626c8df49a633ab458d8b191a6238645cc8b9506820d241df8ea0a173307412190b89aff2db45e1510d9afe443283fd07f21f135fe87c8c0520fd2fb687c8bc717da395c6a04ad99d5a2b645588dd9221a35fa80dcbc7200238ea57ecfad19c23c943f18af8a12b36448749056951b04bc746503b9f5e3c9c7928bef212640ea53bca6914de448257fcead17ae33968378b711c7635fe6bf85b496672d3c7c18e8d16622ccc6728eb29f0716743888dcd979e409a6e3c6d321ba371a813cead210216ec2418eb716764342685cead198a2e745cd85eb0d8a366c84e8d4f19aa141c41a8d0b204e373463c8f1b1f06002a6e6cead1b36420c1ee8d7122222fc258ec4a92089409e81390f89a1717ac3628d9b21060f746b88d0b0bd61b146cd8b9b173a) (ReplayFast.packedGroup 6 0x2c342be8b4d19a13bd62818bc721ba42846668c4315122a6c86f90011dea42ac7eb889d1e763cdc5628c4b14fe3cd25f2ca8915362f1c86e901b07ba35c46be85b51bb2354c85090df2002140c5608be50b7e3e6c7b6903520360f746b88d7d0b6a376480c901b07ba35c46be85b51bb2364485a8fad14ce2faa85acbe50b7e3db451890b521be2a248008f37183a30946238d4b0c622f1c86e906b1fde022c7c78f3921be28c48008f3714fe259c52c8a2d14fa2b047968bc721ba406c1ee8d711afa16d46ec90a10a0630bc79a8d91199e417c66e8e1f0e9a100a79cccc91e723cec6288beca033279c84a5035999a3bd4855889d1e76312c78485ff17463cda85aca8921be400485a90351e6d352e54d8a89184a2b046238a591a9628c486f9001030e40641ff846f1e6d40667b68f6b153639142b58fd497cb406c1ee8d711afa16d46ec8be5203242ec5608a9b178e437480d83dd1ae235f42da8dd92142140c777810d07b638d472a8ccd1956061c53e8d9117e23eb467f8ce11b2e2be476a8da5163a2f542589045151a3ab45eb8f8319c93bbe5208a8920022f1c86e8f3b1dde2f1c86e90011e7628c486f8ac120360f746b88d7d0b6a2fb455c8f350bfe3cdc53d8b7097cb279c84a4bcba0360f745e390dd2142140c61c8c89190a386c66784391e69370653e901b07ba35c46be85b51bb236445f890951f5a33fc6708d9715f23b546d285bb163a2f542588121118a39e46e08e8c9ddf2b045448bed18a23fb2544d01b07ba35c45448dad1afa16d46ec8d9094fb2f1c86e90a10592092c7044db9978e36e46cd50858bf6428a64ec301178e43748508b530efe32748424ef5978e43748508503199a3a0c8024a89898a2f1c5448ef5202e366c53e83ff12ce326461d83ab178e43748508e831b9636cc72b90a51f3e331454d8eee9deb2f1c86e90a115123a0c6e58db3215a395c8528f9f198a2a6c80d83dd1ae235f42da8dd91dea32644b383ff0d5a29f44f48bff179638245f2849f1b363a644ce855f20953bd65e390dd21423a0c6e58db31cae42947cf8cc51dea366c8568c41186e406c1ee8d711afa16d46ec8eb520360f746b88d7d0b6a37641808db9000a3d646b18d1521d22fc446584d91a323a2c3e0807318c23a8a75acf251b223eb277acbc721ba42847418dcb214a330c52d85cf098a311c80d83dd1ae235f42da8dd91b26351c2ff8ae11dea279c84a4eefa15a2f1c86e901b07ba35c46be85b51bb242845ff8bcb1c122f9474c899d0abe127c825cb3d168a412c0318be715f23bbc20b877f179e3ad26dcc301178e4374850909f1b7237c277cd01b07ba35c46be85b51bb2279c84a4ef5984a307477a8ef91fde30d264ec301215a2f1c5a9877f19392f968568a5b178e406c1ee8d711afa16d46ec8d53214642bc8218b530efe3b545f28c9d976e3b2c4ce8d9a951325a42628a9b178e437480d83dd1ae235f42da8e572142140c8358dd11f3e40d45448fd3199232748488dc9199e34545448a7d14fe29a46238bc721ba42842818de1199a312c6058ff51ede309c5f64e3998163fd47b74de1893e0ffc80d83dd1ae235f42da8de11a8638e468c4de199323eb482f8ce106022be45f38fd189b23f4271cc49f07fe406c1ee8d711afa16d46ec8d9119323eb482f8ce10602203457c8fd117cd3a9e7e88f612102131c0be8ea71d1a0c4c66d4ea78d363a9a7e8c4831fa236ea544c3ff1932299c80d83dd1ae235f42da8bc721ba42842818c43199a2a242818bc721ba42846218ccd186e0ffc4b38c991536406c1ee8d711afa16d48488c8504962f2c6d98ac1217640641ed8e491caa32ec6558d151c72350c67f8d971daa36945ea8de1025e39ac6d38e8c951338245448fad17f2417c670849f06022be45f384831b7613644868bf11ea2279468c4a89a0360f746b88d7d0b6a37646c84da79f16238271cc503178e43748508c43199a30dc7d6905f19c20c0457c8be71cd636ec6b180049797092c642901b07ba35c46be85b51bb242b468a8b1b16322f2c1808e6b0dde001462b8d631b762dd66c88b6aa06b2a6c5e390dd2142140c7eb8fd5206a04348488cce9ba32f1c86e9001132e43be12190ee9c331b9c0098e1917fa41ca80cca9b178e4374850874d179a372c80c507198f230aa863cf1719d2431a7b3cbc70a52140c86e90a11ece42446678c4b158a41c47238bec9c4f279c84a4f679a22382e8388bc71c1636cc560912312d23d9c5f64e0b95be2e3c5f68adf20e22f1c86e901b07ba35c46be85b51bb2395c8508ac3189a06cc7f684c52156382c7138cb30c72102423b8f9f21da37446c88bf116ea3eb467f9111153a33846cb8d351c722be476a8adb0efe369c70d4e0ba0360f746b88d7d0b6a376484a4da79bce369a891ca9f2245374680d83dd1ae235f42da8dd9187e36445f88fad19fe34647928d971ba23b527b3cac31ecd389e5e390dd212241c44f38e2720360f746b88d7d0b6a37646c88bf12222382c54488e31ce23e5c5488fa895132f1c86e901b07ba35c46be85b51bb242448388d9117e2389c8888e0b178e437484890711d3a31345f64e0b978e43745a88b9b197e42847058fad19c2406c1ee8d711afa16d46228c3f1e4a34646c48bfb00161b7c50c8bcf17fa3c644f38a31171e323c7fd8a8915f2))) (q (q (ReplayFast.packedGroup 6 0x2f346068c2f15f62fb279eca9f0bc2393c8008bc721ba19ac79d90df1746265c79b83db158240dc3188f3d0c4e3e6c4bf8f0f05aa3d0c28190a1199e3cb47958f6b01f2399c04989f7116641d45f68cc1157614947218dbd0b8133065648cc110893dae54f85e121be2e8c8008e4f132e3cdc5608bc721ba19ac79d90370b7e3dac1ed86311e7a36745d190df200235248454d9d94f612b4544901b07ba35c46ce8ed51b4a386c811901b07ba35c46be85b51bb242526ced00121be2e8c4cb8f3714f63672811d01b07ba35c46be85b51bb2354c851901b07ba35c46be90230b762bd4579901b07ba35c46be85b51bb2354c7d78bef1e3a31dc141817d1c29408e60490229e7b3cf44bf8ba320360f746b88d7d0b6a37646a98faf1da6437c5458a59195e0bc452381dc9c9f406c1ee8d711afa16d46ec8e4f14b2279c84a4e4f9746400486f8e4f1a9217845608bc721ba374479d90370c623d1464c8bed0a0642846678a9f1512406c1ee8d711afa16d46ec8d531eda30346178c371fda32840d9838d143a279c88a903b17c23b546d28e1b191a234462d8d57169e0cb473b817d067e33a46788e9317562fea7b6c5e115822fb47968abb0805393e5f685e1158240045e390dd1ba23cec81b8f9b05aa16fc28190a1199e3cb47958a9f1746437c72786270f2e3cdc6de8a5b09ca33e455d8c2d181937465608f3518a22fb2852cff11b4a2fc46cb8cfe950739445418e609b7f2d3c6af4bb19cd62ec474b4a89978e4374850900115362a246df90a51ba20c447b690f31dea36fc5448ba321be40047998f6d1dea2f1c86e90a11b7e429454490011cd236fc15f80a51dea2f1c86e90a1214a189c72790df15123cac6df855d1b7a3bd47968bed158642bc52c838d0e6d39a679d8c0b18a22fb2799cf3714b6090c7998c1d215d43ce7cd8db31582178481b8e531e762fb455c90f29ba32f1c86e90a11b7e42945448ba321be40046878dd11e6d3bd677a8bb3215a2f1c86e90a11b7e42945448ba320360f746b88d7d0b6a37646a990df2002140c65a866b1032265c6678f3b1e6e2e3c526810d0c4e29ec68782bf1cd215f4299814b062232cc6f88d3b215e330452c8e41168e32f47648b5321453bd65e390dd214236fc8528a891746437c8008503199a3bd462183111a763e746e58f37057e2a145168a591f22422440c8f67168e387a844cdbf178e437485090a50a0633345d18ef518860afc7c88a2d1eda02941888f9d1512422470586271c3a387a542d01b07ba35c46be85b51bb2279c84a5089978e4374850900121113e467b680a50ff23e445e390dd1832024c7328e69150a206472f5089a122422479d4dcb9b7e2a2480d83dd1ae235f42da8dd914b6265c1218f33183a279c84a4dbf97462f1c72b90dd21423e7c6df8bc721ba42846e58be49b7f36cc6df8bc71cae3e7c53e8b5714b62a2480d83dd1ae235f42da90dd2142140c8568f651df2307467b89671e6632d42ff8e01199e1c442be88290a662e6c5c78c851be239ac7e48b8518ea031c6698d1517e215dc67f8ec518da365a67bcb571df230748568bc71cae3e7c53e8a5b151233dc77c8a89178e395c7cf8b571eca406c1ee8d711afa16d46ec8bff1daa28ec60e90ad14fa296c80d83dd1ae235f42da8dd91aa63ebc73580050a6638047998c9907fe41848518af91d763c9a67bcd9719ee367468488cb18f636e464e853315f238041ff8f329b7f3a0c6df4e01978e43748508503196a17fc5268cce9d77358c7b088cb09b2323c66d4f65a0360f746b88d7d0b6a37646a983010e023d9438084b11d76406c1ee8967018e38048274ebb86023c9475d8fac9ecb445481d8ed512ce380470d4a3b9e5e3cc480d83dd178e437485085031912321470d8ccf176f003c6108d8ca0c342b45d98bc721ba42845a9877f20c2366c704899d176e3b2a739d01b07ba35c46be85b51bb242525abd0df17462a248008f3714f6411480d83dd1ae235f42da8b56a15f406c1ee8d711afa16d46ec89e721292e8e80d83dd1ae235f42da8dd91aa629a45d14dbf9b7e2b0c5f64dbf9b7e29ec80d83dd1ae235f42da8b709b7f3bd42818bc721ba42846668e571f3e2f946d98a891e5e3cc486f90011e6e36fc56f8e0b215e39cc61c8c8b20ee28ec52d83111f3a3d945168c1d1dee259c1ff8e1e9477279c51d8a1d159a307c7884e73a15e2f1c5f28db315be2e3c7058a5b1eca437485090ed15123cb480d83dd1ae239cc4418b4d1fde2a045f8882319fe34846cb8cd116f236926dfcbc721ba428480090911e7617fc6df4df39f6a37ca765cecb167a3b32788c505155a3b427f7d01b07ba35c465589b1080636945f491149ce72e3c5e390dd214243b47f08d631503296c80d83dd1ae235f42da8dd9212a34546c88bf113ce33fc60e8d971dee369464c8a5320bd42be8578c4d17d942be5e390dd21422f946d990ed15be2e3c65a876b1c1628ec5798af5215e279c6128a8114fe04343fc8f95062234ec7b6814b18862a24623901b07ba35c461a8e731fde32ec4c88e5919663c4480d83dd191a386c76a8d9718513c467f587110afa3f2465e8f11196e3a3c76284a913621c5c6d28d2f17aa43346e150afa0360f748578b23150e3b5251dcb8f178e437485090ed20360f746b88a3b1daa369470d8b791362) (ReplayFast.packedGroup 6 0x2b7a7dac1a521a1435686a8ac317d935063bf9116a1ab43544f3901b07ba35c46be85b51bb2425286ad0d51a822fb263ecd211fbd317e6458c5f178e393c6d98e7b16a22e3c63e8b7912ae3ed47db8e3d0afa3344764844f0d7e3eec77250d5978e43748488a8920360f746b88e570e3243547cf8ee11f1238848888bf09f132f1c86e90910e32395c86a8f9f1dc2278c7058f889c43406c1ee8d711afa16d46ec8c771c41339e1758ce69f13406c1ee8d711d3a369480d83dd1ae235f42da8dd91f1233846c88fac9f13419c80d83dd1ae235f42da8dd91b723c946c88fac97c32a245f089e714b2406c1ee8d712222350c54e89171f1239146d48dac9b732f1c7278db316f23a7476a90dd20360f746b88d7d0b6a37648508d911b122b6c0058d2120a2113c0368af917aa3e248664ee1988a3b845f64e9d9b2e30a286ad0d51b2e30a286ac719178e43748488e0b20360f746b88ed51b4a43545e38e4f1b6643748488e0b20360f746b88da513622de4833905105f2379c56f50d5978e393c6d989b116f22a2480d83dd1ae2435461b8bc721ba42848768b8f2122406c1ee8d711afa16d46ec905118ee15f46c88b0d1f5a386c79282c7189e3a7286ad11117e12b7e5e390dd21422b6c3f08afea0cf2a2480d83dd1ae244445f8510b978e43748508d3515b52e1e4d88d211b463f245c38e789c9f2f1c86e90a10a062b047278969221642448338bc721ba442c84883db1c9e25a454f8ac120360f746b88e57190a2b7c86a8d251c9217843a68cc51f3e36e46d28d0b096239ac5448f3d1f3536e65e38e5721ba442c8488ac11c9e25a486a8d250bc23e7c1ed8a9f1c9233143a68a891b723562833cccd20ce448a86ad10b15be32145e390dd2122395c86a85071f3e314c6b48d97185143568858adf190a2f1c86e909107b6393c4b48a9f1cae43547cf8c531ad2365c6144c5395123cf47cd510b9c9e25a454f8ac1178e437472b90a121be140c667910b0872314c6ad86c320ce3c326adcccd1ab6372480d83dd1ae22f346d28ff1096229f45e390dd214238245448a95000a3e6c6f390709ab73e7c2f08d5b07421c147868f071a2e2fb47a083cd157636f45494a9594fa2f1c54a8df0979b140c5e390dd2142333c8858c5308722b045e6894317da3f947238f3f0c3a34a461089e71ce5442e2818bc721ba42846678e091c9e25a454f8ac11cae437c8858cc507422b8457186c31f3e333465e8cc520360f745e38cbb179a413c7f38a8921f200147cd8de7185532f665e874d1a6e1c145f681b31fee273425c8dbd152532f67278969153e2b0465e8d371956061c45290a51b81442e2818bc721ba42846678f0d1c9e25a485d8503178e43748508ccf1c122b045448e5721be442c2818bc721ba42848338ccd21f23e6c2818bc721ba42848338ccd14fa406c1ee8dc91daa386c6448d69000a379c615510b9f3e17843358bed18a22aec7838d171e820f346de8a92997b406c1ee904f178e32f43828d9b0abe442c3778f7d1c0e37246b88ed51b4a2f5446289ef116a329c760510ba14a37c27f3cdf1152b157c6cd4f0d9892393c4b48a9f1582394c7248bed184e314457d8f0d1e163fdc36d82e515292bee6138ac1153e394c57d839910aa3f9a6e4cd971851393e5e390dd1cae42842818e4f1f3e37248858a4b19762f348338ccd1e6a3f645ac4f359c123cd42818bc721ba42848338ccd18f23f645608ed5179635a40028de718553cd66cb8c289497292c2818bc721ba428479a90011e7630346668e571c9e3e7c8858fd91b733cf46dc4a4ba0022f1c86e8f351e76140c8508c0d199a395c7278f9f22163f646528a4a9e6b3cd46288bec9e6b2f1c86e90a115ba38242818c0d199a395c7278f9f22163f646e48ac120360f7479a843917da3fb41c681b3222a413c76a9071179631e47ec8a191aea42947354c0d978e395c7278f9f22162a7c86e901b07ba35c46be85b51bb242848008503181a312c560901b07ba35c46be85b51bb22fb47f6838d13ce4252606cccf1e7630347058c45187e34d484a8d9117e23eb467f8d191e4a365c3478da50fd2346a885ca8920360f746b8911117e12bee54f8ac105ca39226b4ca7d20360f746b88cbb179a35a47354adf951243e26e4cbc71cae393c7cf8a8920360f746b890dd2142140c6628dc915be179c6668afb19762f345ac911117e12bee2818bc721ba42846e485e7199a331457d8ca51496442a57dcdc90a062f1c86e90a10bce33346628e571c9e3e7c5448db91e7a3e6a5acca8921f2321480d83dd1ae23cf473584b11b4a365c6144a4b94962d62885ca8920360f746b8911117e136e68528adf153e303461b8c851b7239ac2588b589e7b2f1c0028de716923ef43f08afe9b9333145e38e571c9e3e7c544901b07ba35c486e90a12002140c6e48f3b0d86333479e8bed22162f1c6cd855f20360f746b88cbb15f636942588f0f1be12bee6cb8c28a217442c1c68a1d13ce44545f08ed51b4a31e470d8ff119122bea787c0051f36379c8384f9ba0360f746b8911117e12bee80d83dd1ae2279c88a8be11b4a41c42589098a14b406c1ee8d712149413e2588701209d3cf65e390dd20023cec5e68bed0366442a727cbc721ba4004727850707423cea727ca9f15822f1c86e90a10a06393c3358ccf1e7a)) (q (ReplayFast.packedGroup 6 0x28645fe8adb991e336a86fcab1221a0f746b88d7d0b6a2dc26dfc2831b7d3f3e55b8e6b1be2321408a8eeaa15b2ac45f682a715962b1c007876b1da143762af82c91be12ece6cb8c28a1632adc6e38ad515a218ec2e490b09c2f35bc4db8e169c9f15fc6658a191a3a2ff46479072978f35bc4db8a9b1882259c7798ae31fad3dd663a81151cd942de85b866f027e320a704cb1b1632315a7e6c4f516923f3276fcaf315ea3b7a87ccb6d221a420e67e8d9aa037406c8868ab116ba2dbc8418d132142401c5cf4a2d945a3eb46708e109c07279c58d8b191c05421e7d68b1d210d2a262f586c52106366a5c2cdd91b21334e5c28cd2a02f35bc4db90169adf35bc54490f91c123dd45e38e4f1b6635bc5d990dd21422d44856800b1f9d38265e390dd2142382486f8f749f9f3f3c5948adaa15b2f1c7278db316a235bc5c78bb3215a348476484451b353dd6544901b07ba35c48888bf0a1bf2f1c7278db316a235bc54490f9176642b480d83dd1ae235f42da8dd9051e41c471184f50016286459b8f791b36437c84a8f7513e62c142e34b299652406c1ee8d711afa16d45b850df978e35bc2af8d9a9adf35bc86f87550e32382c4f38c250a062f1c86e90a1199a42446678c4b158a31245d18f09188a3064728866b13f6024c7858f071cb238e461a8f450c563992728ce0b13ce3c2406390df178e393c6d98e0b0a0643748508ccd2122333c4f3847f1e12394472b8f9f16f230646f987e317a6132452c8c4b158a382480d83dd1ae23694755858f16ea43b421c8de90c3a3e6439b4d6f9b2e30a25bad01b07ba35c46be85b51bb216ec5ba4df3978e393c6d98e0b0a0643748508ccd2122333c4f390df08fe3c247288e09058e102464790ec97a72f1c7278db31c16140c86e90a1199a424466789e721be11fc7848e5116f238245e982c70812323c8764bd3978e43748508e4f1b66140c6669091199e382c4f390df08fe3c247288e09018e323c87684390a062f1c86e90a1199a382c4f38f09183242446678a5918962b146f4861d1f32100a5bcced513ce406c1ee8d71178e395c6508529001e0e346d28e1b20ee2de41e98b8d17a637ca876d01b07ba35c46d28b79178e437485090ed1daa386c1e98d9b133a0bac7658d6f1cf1394680d83dd1ae22f1c72b8cab1ca23e7c4d880c71b4939466258ac5174619ac4fd80931e0e3d147284f099c16279c52c8503178e43748508ccd2122333c6258ac51cae3c2476a8bc721ba42842818ccd212238247278db31512406c1ee8d711afa16d46ec90ed1b222fc454b8e0b13ce003c2818bc721ba42846669091199e10e47278db321da312c5628e091512406c1ee8d711afa16d46ec8e571b222fc47d6911119c23c945a88d3517f6002c6908c0b178e26746cd4c0b98162d9c83b8ffb1d9632ec5bc8ff31b4a25446bb4c0b978e366a54bcfad2222386c6708f2516a234d41058ffb17f633c44708a9716e13c267cf866b13f63c247cc8c0b195629042014c0ba0360f746b88d7d0b6a37646058d911f59302e86f89e3178e393c6d98ce118162d4c5a88be115f1302e5e38e4f1b662a2480d83dd1ae2302c73d911117e1302e7928503178e43748508ccd1c164244667866b158a312c4fd8c0b1e1238247278db31512406c1ee8d711e62279c52c8e4719322fac60e8cf89c8f31dc4f38bc71cae2fec0058d211c8e41dc5c68e249e6344445f84e47978e0e346cd8e47133a32ec7654ffb978e393c6d98ba320360f746b889b10efe36947fd8af8a1bf406c1ee8d711afa16d46ec90df1e62140c5e390dd214233348488ccf1c16279c7978e4f1b66395c6808f9f21da382480d83dd1ae2031c5f88cff1b2e3b546d28e1b13620f4c5bc8bc71b3626741758ecb1192323c5db4f319e4a36447d64bb79b8a39e2797cf2f1e622eda86fce0b13ce2e8c80d83dd1ae235f42da90df2002363460e8f3714f62dc26c6cc97178e395c28190dd214233348488ccf1a023e7c7978f311c16279c7278db320360f746478a411b1a3a7463b910b1a6a28645fe8dc91486438274eca8920360f746b8911117e134065628d009c17406c1ee8d711afa16d46ec9094a1232f1c86e901b07ba35c48488e0b1d3a3694544901b07ba35c4677901b07ba43545e38e571b362b7c4f18cbb1c9e36cc5c790dd1ae235f42da8dd9214239ec84a8d9113ce3eb46708c8f20a22be43f18f2518ee36246dc8adb1f3e002c3f48b8699df44445f85051978e406c1ee8d711afa16d46ec909516a2113c82882f919de434409b8afe95bf2a2480d83dd1ae22b7c5e38d9b178e393c6d98e7b16a2419c86a8cbb171e437480d83dd1ae235f42da8dd92142111476482f91bce3f3c56d8d91165234f256fd11117e1419e5e390dd2122395c8338f9f12463cc4705901b07ba35c46be85b51bb230dc56f8c7718e22fc484a8d911a3233fc4f38fad1322365c8728f251daa369470d809318be41dc6268e591f2a441482b4adf9512406c1ee8d7122222fc2833d0d519762f1c86e90911c16393c6d98a8920360f746b8906715be406c1ee8d711afa16d46ec8b5118ee2fc484a8d9119fe279c7d68d9719c23c946d289b120a2323c3f182f915f233bc7da4adfa2222fc2833cbc721ba393c6d990d519764244705901b07ba35c474e8da51362419c82882f91bce) (ReplayFast.packedGroup 6 0x38bc5bd90f71d512e0e8868d13162a06ac2af8b831de12dee7338a7f1cc1313e76a8e1b2092313c5664b7799aa333a71ecb4b17ce1cbc26c8c9914b235bc22b8cc5148238f462c8a9915862ddc6b784571c7a33145a5872f136e2dec5cd8b9d17860c04645907e97872d2c3978d6f08ae36ec4118bcf222e31a46558403158237fc83b8b6717852dee667907f19b22e4c5ca8ba11afe335463490ab0026375c6ba8c7b0602360a5bbcf9f1c5a3e9c5c88b7716f6395c6ff8cd91736322c63d8e2b089e334c63d8b7b16ee3c4c7f590d7216e23ac5ee4cd382fa10b42be88290a6636ec8398ec91cda01646694bdd800a358c5ee4e2b9c56434262ccc59080538f656088a50805322e6b789b71a9e359c8558cd4972333146b789b71f3e38b47d38e571a9e33645cd8b911916335485588351ace37fc63d850b1c7a3ee488989c71fbe04fc6764acf97ce29fc1218c99184a29646b78c471536115c4db8add159e2b1477d811b165a3c14662802303c23a9c83d8f9f1c5a0f74761838d1f4e395c6a78dff19aa2d2c5f384d9051e3c8472b8d6717d204fc68f4ec3958a440c62cc58f0e6d3a9e5a5872f09b23a9c634877f1442004c5e78f1917fa16746dd83010416430462c849f1d853a9e6d98d7f1a9e359c66a830100c6127c7534bf99f5a33847088a591ade2fe46d68c1d0bfe3bca5fcd057202e3eb46708e11184a29646b78c47153628d480e89b714ce42e460e90f517f23bcc7eb8fad19c22f9c65a8ca9203a30dc6218c41166a3c927ebcfd71b263c0c6fe8eff1e023fd41268efd1a8e31345594d479a8e3a6c4528ab9214d2cd639784d90406120c5a58b350e5e13641018eec966b43447588b35168a3184411817d067e24347bc8f811f0e3d2c5f88c0f07ba35c46be85b51a320d241a08e9f193628e45ef8f510b8e2ed44198b891e46318c7e28fc712023faa607d07b200e303c6f54c6196961cbc26c8203090636ec5ee8c6118b634cc26c8349068241cc76e82751eb234747bc8a071dc6171c44f8bb90f923f12699cd331b2e3b5470d83dd20f60c048034eed802638645fe8bdd18b62fc46d58d191afa16d2531cb9b17423362853cd6f10d6429a850ca6321412c5658a90a09bf73c5c6fd8eed08ae2c3a6fdc6791bf6140c76c8d3ea17f3c5c85f4fdb9fb64282847cf17211d308e61190a0a0233c5c80850c1a1824282593cf17164d40b681690a0a1b33c5c86c4dc79e2e43c2859d0b32141402e80590a09d4b3c5c7524cd99e2e33626ebcdd72141333e66790a095673c5c5594f019e2e3c026a7cf171a9d3bfe78b8efe9e073c5c7814dfd9e2e37f26b3cf171acd2c4e0448b12956f310c5508fd6a09b189c82688191ccd2dbe2ff8c6b989631aa63ecc7d1d9143be78b8d6f136e40448775007a142401c5b78d13173d2b464f38fad19c22b447924deb9e2e3bb2850cf170da64282814d0291e2f3c5c4f38deb156e371c5648e13156244341ee8d711afa16d456c8bf11b222dc47d690571bde311461f8f251c9e346278bcad9156244341ee8d711afa16d484a4bed8f723ac26f7cc25156237bc5f64deb956244341ee8d711bd644445f84deb9bd6338478b8fac9bd737ac7088ad91b2137ae6238ab71b8e2b247098c4315622fb46128a3f1bd537be5538c1d1bd5437e63d813f1cd5341e2228ec8a02732bc809903c97eb341c5fa4ac995922b644f38ab1221a0f746b88d7d0b6a4252564ca3f15b2364456490df13ce30946f78ac721622ecc558910d07ba35c46be85b517da3eb46d68ce11e4a2a9c6f58c3d17e234647518acb160a031c6d24acba1be279c52b8acb156e2ac45f6800b0dbe28641b68fcf15aa35d472e8e6d1eea443c3e08f55011242745c88aed1de53a8e2ec8c010fc62be2563cab1221a0f746b88f171f5a3c94563911117e12b2e86f89e7184a2ac45f68c371bd63c5c5538dac95a31f8c57c4ad5a1be2ecc76a8ab1221a0f7455b8dc715aa2b446318c89190a321c70d8ccf213a33543e08073159632cc6f880051eb235e47518bbb160e3e12565c9e7156244341ee8d71159636940d5902494e332242c48e6a9bdf2b646c89044a1533eb46708f729f9f31d450c8de71aea3f3a563cab117da311c6208dea95972ac45f682a715962b1c8544e5d99662ecc76a8ab1221a0f746b88bed054e2b2c56387010962386c8548da4a1bf2b64558910d07ba35c46be85b521292b265d98ed515b2354c7d78ed3156244341ee8d7117da18641538ac915962b1c86f8cb300b20c04337813f1b62443c6d28e1b1cba37bc17e837313ce34b453b8a7108d232bc1c38d8ea1bf2b6486f8ce11b223eb286fd0df21262ac478b905718f62ecc76a910d07ba2b6c856909295b7386c56d82031c0a2be278bcad91b212b6e86f8bb318f62b6c647890d02fa33a478b8d631652424c6128be709b22ac488683dd1ae235f42da8ab715b22fb46448c5b165636943348a3d15f236446148bf10906415c6048aa71bd630ec68c8bb1170642745bb8e931d2a2c5c5588bed196a220c7798243221d2c5e58b8eeb13ca41925c1cb8317023d325d8cc89067e3e2c0be8ab71cd63a5c5d882dd1e462eac8634b2b99120cfc7c5817d156e2c147358e9717623c8c5d48bab1656431c244909c960b1b142f5909c95b72f9c26c8ada96532f9c26c857f1996)))) (q (q (q (ReplayFast.packedGroup 6 0x38b284dca3d2089430651e8a2d202629045ce8ba1218240a488d909a947b43e41ee8d711afa16d46ec8d909e3f418c87c83dd1ae235f42da8dd91e4a36447d64b93a0c643e41ee8d711afa16d46ec8d1117263c7c7928d911f593c7e87c83dd1ae235f42da8dd91e3e279c51e8b771b2236b278fd0f907ba35c46be85b51bb2354c70b912114b62dda5c9d0f907ba35c48888bf096ef305c5ce8ba1205226dc4b38c4115362f1c6c98b769733418c5cc8b9318ba3c7a697c62f1b59407e83190f907ba35c46be85b51bb2354c80f903b0dfa404e87c83dd1ae2404a522cde717e6357c64c8a44a03f43e41ee8d711afa16d46ec90630fc63c946c88faca0c7418c67f8bf0a0c72e745d09063218231ec80f8fad19c23dcc6978d7f182a43e41ee8d71172a2e4c6cb8da50cde05941d28e97000a358c74490f907ba35c46be901f173a2e8483190c1182a365c6d2866f1f5a33847b98165172a2e4c63d8d2f1afe0e9474b80051ac6333c6048ed518b6411470d8fdb1a4e38b2744ce8909b24112831d063203e415c6f28cb31f5a33847088c1521f20f746b88b9d174240a41538da511a2313a831cd971851379680f8fad19c23dcc60a90f907ba35c46148d971bca36940b28dcf2089333e7d68ce11ee636246984de5a03e43e41ee8d711afa30246618de5173a2e8481489b71a2242ac66a8ccf16de36b2698ccdb09b24112697cb9d174234bc860901f1f5a33847088b9d174240a484d838d2235402e63b8dbe9a5f34bc8058e2d203e305487c83dd1ae242546148d971b4a05948228dcf119634c2805cb9d1742402c831902910d62b042f08e53153e3442697cc1521f20f746b8866f1b4a365c6145063a03e3eb46708e11182a2e745d09029054e43e41ee909b116e43048318cb30cde04fc1808d2f1c5a3abc70d5063973a2e8484d88b7218231ec65d901f172a2e4c74b80050a66358c8319045203e3eb46708e111b76415c7028af8a03f43e41ee8d711afa16d46ec8d909a4f2e745d090291f5a36b467082431c22295c6934c15982a425687c83dd1ae235f42da8dd9212930565ce8ba1182a38b480f90c118f6389c87c83dd1ae22e545c98d7d0b6a37647258b9d1742407c8608e27194a43e41ee8cbb17e233fc6cb8a771da9392e7258bf11b223314859900b19fe44446bf8d9716a236246af8ed51432386c6ba813f1b05392e7258bf119fe365c76a8c8f19662e745d08c151c5a407c8608c7b1c4e329487c83dd17262e5c5b48e1b1f46316c4118e9502f9392e5ce8ba1182a38b480f90c113ce14a463d8e27083a40a44a680e321f20f747258c8f19462fc467f8d971daa386c62d813f1b622e545cb89c31d0244047444db19b62426c5618fe318a2333c66a80f51cce398464c8cb51b0129de70d8c5b18f62e545c98b9716d204fc74b86ef0a663a567bd8ce919023a5280fcb9d174240a45ae909a9b03316c80f8d809c4f3054716909b21f20f746b88547173a2e8481482a71afa16d46ec8eaf1c4d30565ce8ba12052305418090c116ba426a60acb9d174240a460a90c116ba426a809cd7d0b6a37646a98faf1da6279c53b9012954b380c8514c15982a279c87c83dd1ae231ec5528c1513ce43e41ee8d7118ae2d3c5a98b3f1afe14cc3a68d9b20c62a8c5884c578bf631ec60a89e7167e1bbc0028d63191e315a552caa50dde00147048bf31afa16d46ec8d530b06428a552d0f907ba35c45ce8ba1205221ac5ca8b931d2e360c65d809d198a1a746bf8ac10e9a2a8c7298aa520b22be4604905a962344446a14c5798ae2c4473b4b3f98f62e545c98b3f1b05315e5e78c5716122c2c7584b3f973a2e84814886b198a20746bf8ac10e9a366c7298a9f1a213ef65ca8b931f79305660a90f907ba35c46be85b51bb2364482b4b3996722cfc84a8d9117da2daa842c8cb210930562948c1d182a2e0c10590f907ba2db43b58e1a97073b546cb8c28982b2e745d08c15191e14a45c18d7f0e9a366c84d8ac1173a2e84814886b1fc631446678cd51a4a344260ad0c1173a2e848148b5d21353ef67de869d182a28626cdc12321352e0e63d90f907ba35c46be85b5172a2e4c40e8d8316e23f6e0028d630dde232c70484d919b52a8e5ce8ba1205221ac5608aa321b6394c57481e116ed37965ce8ba1218237947ed4d3189b2336c4868d3113ce43e41ee8d711afa16d46888d6f08ae26dc5c18d9b21f20f746b88d7d0b6a2e126cdcb4b20ae307452b8bf1185234648888d97202e3fe476a8c9920be29fc71684d90e5e366c2948b6d19b6208c5e790d118d232ac5f18d7e9b3743e41ee8d711ade26dc67f91111b2e3fe46d28c111c592db687c83dd16da366c659830104162f2470d4b83a1f20f746b88d7d0b6a2e1487c83dd1ae235f42da8d1120ae3eb46708af917e2346488883ff202d3dc67d68ce11e4a1f8c57c4df59afa16d45c24f4f9e9e34446b7894d082e332c0058bcf1bba28645fe8dbb201a227c6558cb31926279c5188a2f196e29ec64b8c9f20f638bc7a78ccb14322ff46dd90070cde377420b800b179e403444f907b0e5e34446b7894d169215fc7588b45195632cc26c8df5192635d47b88f7f1bce0db453d8c77192e327c6628d2b170629b45698ad71b0e4284754898d094a38fc7b48cbf1cdd2e0e6628181173e105c5c14e2f9cce) (ReplayFast.packedGroup 6 0x296c60b8bc6989f401c84a802314c528b60f0883515c92e76834906b180d2b4649881a515a13d767ae8d96948b2e7452250639b2e418c62d8a2d1f5a338481e901d054e313c1ee907b129a2cbc4cb8deb1cc233146954f1f9b2e3c7c6274c599f42316284ad0951915436e51e90daa09b407c8264a83a03e2a0a55bcba1156d43be84a90ee95f728f457d500597424012635cc6b20c52c4e5899062a24728f4891506b974241aa78bd0951e2e43c48624da1a12a3682566cf1f159929d653a9062a1572e848554d0f9742343a85cd0b920c542fe84a90bea1a7434c8314eaf9e3e3aba872cf1f21c929865309062986730cc8314b5d96ba418a88dd11b20c543f65d090fca11f42548474ed79dae418a52ed09514b942ee51e90ba9ff32e847fc4d9fa03e367a866d0f92199404684a90109c533e847145037947a40da593d095164d436684a90d89b8f42546e3506d974241b26dbcdb720c5423687c908c9a6f2cbc8314cb1a1ea418a752d0951d494086810906299b3425466c4ef39de6418a70dce1b1da933265d08cc89b272e846c94ba7a12a2e9a774d0951dd13bae84a8eea9e4742547914bd597aa3b526c2cda51b2d353e84a8d4e9f7b3ef46c250099f424022818cfa120613c1678290629df73bec8314d67a12a359a824d0491b2d349651e8d249a073e846814e0f9e3e383a575d01f15d52d565aa8cb09fab2e847ea4fd397423f4a549cfa11525339e7d084e49bd33c7c6f44e63a03e398a602d01f1cc138ce78f8e329cab28f472a4e53947a394a69fcfa10805392651e8e489c8b43e47224c039e3e35f47188dab180630841b98deb15c6383a5e8d09517a241ec5c7910d1b422b745cd8a991a7e0e346024d3fa12a28f45e8907b1a222e3c6d08add17362a642f0903719aa2e6469f4c05947a3e8468885e1206e335469f8aa9155e2a4a5e8d095147a2e3c8868da11a222b745cd8a9917a2401c45b912319aa34fc5368a73180a28f484a910d15ba2e6c5c78da11a222f4480388b71532448c66a8d3f1672279a602cbd722412f466cb8f1f221a2f446028c2d19ce34dc659870117b237b47188da50b6a36ac6ec8c55159a364482b4d37a12a34dc57a8af3185a3d6c5e790831a222e3c6d08b9b17a2353c66a8bad17522ebc5a28b3d174a37646c890451ee2427c6478fda9ee33dc458e8c8f17d9339e84a8d3715ea2bcc616908317362f446a78cd5171e36846888bad17522ebc5a28a890962339c5d28dd91b223eb45ff8c971ee12ffe2588af515e62ffc7928b7f02ca00147ed8b22974b2e845d28b3d153200147c58de711c23e4c5e08a5f16452e965bf8c3718f22f0441a8cc89a6f42548418c2d17ae3d6c5cd8bd11a9e33546028b8f1b4234445d68ba9175e2cf454c90a91c1236445b885b51a6e37b471884b11b7a00147c58de711c23e4c8348ba51e36410c3f190a29eb742548418b9b17a2353c66a8b8f1b4234445d68ba9175e2a642ce86ef1eb6421c85484b116fe3e4c63c8bc117093d6e843909521061bbc84f859d17362f446a78cd5171e36846888bad17522ebc5a28a99151212c45bf8f9318f22f046738b8515a1339e06f8ce6a10f42545d090830dde427c0058c2d17362f446a78cd5180a34445c78da1153e2cf46f68e310b6a37646148d911f5a3c943f190871726302482b810d12ce3d6a616d09513ce42a45cd8bd11a9e33546029083171e36846888bad17522ebc59e8a9916ee2f5c6c885b51bda38c42588dbd0dde00147c58e091bce2fcc47090c31a6e3e4c8348ba51e3640ec37e8af89f2728f45d083db153e043441a8e551faa32ac64c8e869a6f2e8463a8d369b7b2e845bf8eb91a6f31e46038bc1106a41aa5e8d10d153238ec59c8bd71ffd2ce67d08aaf15522ce2841d083221939de41186ef1cee2f445bf4b6fa12a418c6618c8b14c6008c5b75055a0c6365c7cf907b221e404c1ee8b5d20a92ba651e8e5315d234da768cf1f1f42308452c8a2f18aa287456184ad1d5e1cdc7688c59123a36f47c98aac985f3c7c6178c2d1bd13b5676a8d969aff28f484a8cc51caa36cc6ff8dc71f3d365e6cb8c289beb37d471e8a7f1b592b9684a8ae51cad35ae3978d6aa183037c2dd8e78a02742546b38e56a00729b4801509ba12a3a944d88ecaa197418c5288997183a432a7b9cba109c22ada524c8b7221928d66aa910c95cb353c5318cd4a053418c51e902902463b5c61c81b315ca28d42f08ac3151e29647298caf198a2dfc6598a48961f3e845874d798f8235e25bbc9e7215237646c84b3994b20e3439b4b9997ae3ffa7dec37d20c528f64359062a03f25348314b558c32418a78fc2a720c53e8622b9062a053038c8314ba1936e418a5cec22720c543e638d90639ade3442716caf515e6379c5fd857f16452e4e63c85c91abd28fe58a910ca12b42544f38a3f172638b483190f907ba35c46be85b51bb22e745d090291b223eb482b8fa11e492e4e5c98f1f0d3a31e45aa8c8f203e43e41ee8d711afa16d46ec8a3d169e069478d8fbd00161b7c3808bcf16722e6251ed01f21f20f746b88d7d0b6a376457c8ce11b223eb278fcb9d17423c7c51e902920ae2ddc5c98a3d1f5a33847b9901f15f2426c09b8f1f145a404c06390f907ba35c46148d971b4a2d3c64780df21a2074c6788a5f13aa43046bf4b779626)) (q (ReplayFast.packedGroup 6 0x323c5f88af922222d2c1018e191d663ac46558b4520aa31a45bf830121523eb4670905713ce19a457c8dbb1ac605f41118cab2172080c2948d11183a295c80e8cc3158a31ec66190a913ce415c68890b91f5a33843348af90a52295c80e8ac31a7e40c465a85ff14fe405c59a4ac5958a42a44f390b9203a32d42ff8a7f181e2fe45e34ac59de634fc5608ac51bfe36cc5cf9077164e33641ee8c871fc22f541d68e3d1fa241ac1a08d1896ff42a4822841713ce415c8818d85191e3eb4670866915f22d2c7ae8f2504062fc48888e191d6632ac7588b4520aa088c6348d1115362dfc1ee8bd5214e36cc5b78d66a0ab42a44f3905721723eb4670866915f214a452b907b07ba41546108dbb104605f47bd8ce9221e2ad45618c811a7e40c465a8c311c35308665990572152279c85c907b07ba3e7c6888fad19c219a457c82030a52307452b8c7b027e386c3b58c21185e37a48718ae518aa37fc6648fa70a163b546b78c8f20f60f746628fad20ae33843b590f51c0a2be45a98e2b1c7a36d270cd0a913ce415c68890b91f5a3d747928ce11b0a19a457c8203183a2fc464785291afa16d451080131c323c4c5fe8d191b7641ac80b8cb314fe320c82b8d111f5a338485489e71b0a2fc46be85b51eba3c943348af90406323c70c8d19202e29fc0098bfd1b7632cc83581d31aca42e42948a57203a0c041058e57173e0f7478f8e1b1ace438c6108db31bea375c5ed8bd4990741ec7cf83dd1cae04fc6418e1b184237a462a8b909caf395c80951039a2235f47d68ce12152279c8818f250fc62be452980df21523eb4670904513ce34448818f250fc62be42dd8b4b082e407425490d10dce3d246798ca71ada2fc4888905f18822fe45cf8bc694a7415c7d68f2516263e7c6208c0918512f1e1ee8bd498833eb479290a913ce415c60e8a571882417c54d8bc71b262b92881d0a902ca411426c84172206232c529890d1b323df406f89ef1a2643327bed0452206232c8548a5310463df4653816509b2105c4868d991c0e2f3c0be90271ada344c866cfad19c22be4688904520ae42a480e8b9f07ba2f5486690c91e3935b60978d6ca20741146be8fad19c2440c6888d7d20ae16d485489e7185230241ff8e05202e31cc648510395f2440c1018b4b2152059426c84171a22415c4f390b920f63e7c1ee8d2520ae42a44f390b91f5a33841f4844f17aa37fc5fc8acf217629fc71e4d25a1a21b9c6cc8d12a20730246144e5796de395a648cd1917e1388e0118ae4a0ff2b0c5628cd920fd2dfe80d8ab52219429e0f490a721760d5c0918d6720fd3c768888bf097eb44345eb8bf51ffe38ec6a78ab519fa37b478e901b182e31e46458b51088a2dfc7118ec9196628fc66a82f90afa32446f38cb51abe3264054907b083a2baa58cc6451cc12fd65fa8c79200e2d748864bf597ea44325bfcc172106322c5a884451c463b2451f88c9190a35d45bf4bf59e3a2ad480d8c171586296484186e319162d4459c84451bda3b2471182f90afa232451f8de71aea32146488d5f1cd632d40548bf51a7d3abe83d8eaf1b552fd620e907a9637428c58d8b1917e93c768868da1157a3c745cf8e0f0e9a440c5728d251a21331e5eb8ffea14313ac20590a09e3b368478e8d03198e424c6818a6d16fa3e942c18e02a127160c57c4f1d9b423c748498aab155240b478e90932006354c6ec85b51afa36845798c2d1dae3baa816d07b205a398c0058af313ce38247d2502da05a401a849d10d173e36847078abd0e9a440c5728d251a213c766d08af31e3a30b476b9093207a3c7457b9041169e324c63c8eeb20f6403c3a68ac1143235d48869083036640a4587500f9abe04ec8074c3987422b92816c4ff2059398e76b8c7915522aac5a78c931abe3c6c64c900f20f625bc27f8e629daf18ec2e490a0985b401c5ae910ca05b18e48168c049dd731e47078f1b1432379c6ba8eeb0dbe30b45868fb122193bae775910d21063b5c619855f187236ac3808d829f6330cc6d54f1d8e9a2b047078b9f1e3a383c881910c9e3b2b946928d1095e73684707874d14b214a46818fa1173d440e6288ed69f432b046888a9f1a4a394c5728fa122052bd657a8af3200e436480586df1e9e3c72707c1232219308661084391c1d305e214908294e729cc71d90111a1d2e4e83d89e714a22a7448b8b9309c2290472289211faa404471d8aa9155e2a4a5c9c9e720f6245c3f18a5121962e4c6d08c171f6242dc6458b4d13ce38b417c910d21062b0c1c68b39088a10a469f8ec90cd62f446f550b797ae414a7d8c9e720f6432c6d690691b212e3600281f1190e142c5c690b71f614026644813f16fe420a5c9d07b17260e842838ae5173e279c8868abd16712e4e88689e714a241ec35b8a9d157a395481b8c2505ca3bec6248ae516722e7a84cc5c921322e4a60bd07b122e279c803907b182e248c4fd8ae5173e29048044c1793ce41ec54e8c171b5a401c7b9908d20d23642846c9e71ee629448468b2f153a305c5eb89e70fc6414c6be90e50cd236ac7188c5b02ca3a846d78bea991729740ba8095214238ea730c38d14c1305e5288da90e663912597c9e70fc616d46ec8b2f182e30246144b2f8b6a37644f38e051b2236b260bcc771e4a36447d64f2382ea0254791508d8f3e423270bce171a5a) (ReplayFast.packedGroup 6 0x411482b8ea11bba33d46e78b4b18b632dc6f38cb3168a386c8318ac3211e404c5c68fa6984b42a457e872f22062d3c6c48c77184a3c6c0059045179e35748684e059f5a338457c90a913ce440c57e8c771c0a415a57ed0a913ce2bf48228fad1e4a34bc88190a913ce2d3c09b8f1f211e40746ff901318f2357c0058bcf1a4232fc5a28c6920ae3eb45898f2498d331a42dd80d91eba33446b88c1707b9407682b8fad1e4a2c4c80e8b9f07ba35c47d68f251a5e42a44f38f9f1b6634bc8818f1f211e411409b90a91ace332c25885bb01be2cca6d9cdb318d216ec7ae4f1f9a5e3c7c6ff8c011f5a3c9458990569803323c634d0a9208a440c09b8b4f1f5a3c9463481d319e23c8c0c08c0098d3279c8688c69089e41ec6b98f5c9e47288479191029e3f3eb479290571e3e2c4c7cf4f1fa03a2e7c1ee8c251ae24114881813720ae42a44f38ccb0b76037c59983d319663c7a665cfad1e4a42a47ae89e6984b34bc88189d51b8e36ca826c0f9209932fe8548c8f169534be7d68ce11a5e2be485489e72206415c3f18f2518ee3812697d1031a5e04dc8224d2f9a5e0f7465f91032152279c6128fad0f72332c792904520ae2a9c52b8a7f0b76344454f8ac116263bec1728db71a5e0f7468890a914fe16ec881904503021ee45a780df21a21b9c0e98f4919e633c46538c011ada33145ea4db79b6e31e467a800b14322f3c6ba8eb7195635fc86d8cbb14e2386a6dbcac11f3e404c6db8ae5224622dc8874e1b9c3641248184a7fa152279c7d68ccb1e4a34bc1ee8d711eb92f5685d8bd4999742a43978d2f07ba440c4f3904520ae332c750800b18b62b045e78e1b209229fc6584d2fa2063eb4854901d1c7634bc7928b9315ea1cbc3dc904520ae332c6ee81811b9e3a840058de7196e35ac6598bcf168a40346558d5d20c52e4e8818b491f5a42a46708af91726440c8548fad1a5e3c944f38c8f1b12290480e8b9f1c76371c5fd8a1917fa34c4180911b20252e4e5c98d109a5f34bc83d8b1320ad34be80e8d2f173e2b4483e902120ad2b4656886df220642a480e8e3b1b8e32e44f38c191a5e353c7d68ce1146a335456e8bd1161a411482b8a571de632d46078feb1492179c6338fbd1b56365c3f08b490302031c3f18cd71b4a2be400586df01be3732568d10321522b4480e8e3b16923c5c8224d2f99323eb46978f2519c2310457c81872152279c52c901d173e38ec8818d1117262d246e38bfb14322ff46478a41199e3e841808a49202531067d68d2f1e4a407471d91032152279c57a8a491c324432697d1031f5a33846978af9169e2b0485489e7193240745cf8e3b191e290488d901318f243646af800b179e29fe64c9103169e42a48688cab13ce296469f8a7f20ad36666558cb51a7d446e88d910ca207440c6884c398a0e30e2881d01d220635c41ee8b9f1b3231045b38b1d1c6230246144b1d9b3242a44f38fad018e3c926cccb67220635c41ee8d991c622c7483d8eb12152279c85c8dac9d6330246144b4b8f722d2c75850379582178481b4b1da03a440c6b883dd173e2c748098fad19c22d4c57c8b671b3238c45f88c3715412fc67d68ce116a62be485489e71c0a36b2550cc2918122a845f88ab71b26388a58ecfad19c22d4c57c90a918f6279c702905696a740748818d7107ba2e7c5a98dff221a2c74854872f13ce296480e8b9f1c7633f41c6911b202631ec1808b271cee2f3c88b8cab1f4232ec8228f8b067e36ea88bd0a91696445a5a9d0a9203a440c6b883dd173e38ec4f38b531d4a1dfc6a081d31aca406c67e8a6114a1406e8818d71221a0f72530c38d197610a45308c4d202529462228eca9b33440c6b883dd1f5a33846cc8af9221a42a44f3852914b240746b883dd173e29446b883dd156a406c80e8e3b19fa37b485489e70a5242fc58c8c1716a631ec80486ef1a42341a58ccdab18aa2c64566905694a337fc3a68e0f1f413666854866913cd33b66768a4c96cf440c7d68ce116ce366457c90a91ae20f745288fad2152279c6b883dd221a1f8c792901d173e420c73090130cde31ec2f5816505d64302528cb931a2143067c5833f0776033c8608e7f14a2439c63f4f8b9f16437484f8ba69cc339848548fad13ce1f8c7928d7107ba30446ba8dc521520594175901d173e279c3f48f05202617ac84f90dd1aa930465c98d109cc3232485489e7071a40746b883dd173e38ec626911b1cc237fc65d8c11088a426a608cd7107ba42a45c98d10a18317ac3378e789e0b0e34626911b1cc237fc65d89b11cf1366685491031ae20f745b3908305d6443480e8b9f13ce3eb42dd8d991e4a411482b8483162641ec25480df1d6e28840098f131b8a3c1417589e70bd63abc8604f05a02631347308cbb218238dc1e98c7e98a32b0c628866b1e094136656809315ca248c8264eaf9ae20f7465984b10b123aba6ccd0a9208a136424182030b762d2c6cc8c11121a432a528d0a913ce29446558d11153a39146d48dac96cf40748818d7107ba2e7c5b38d129d6f3adc59d8eb2a19742a47d68ce11ae20f7482b90cb15f216ec83d9045203a2e7c4f38b131e4a136466d88d10cde36ac8729012a19741ec86589e69c3331347305111a152279c8658dac97e30ffc6d65103a152279c8228d7d0b6a3eb46708417220636147ae86691e4a))) (q (q (ReplayFast.packedGroup 6 0x16d450e8dd91aa63ebc7698b9b14aa29645524b9b973638a46fd4c7d9f5a31f463d83011eee16d46ec8d9098f7420c2228c7d18f6305c5a690bf14ba1bbc00285331a423d6478c8ec916822d0c5c78a3f1f7e157c6a18c8918b604fc7f490c70d721aa40228e9e9a8729740028de7217e420c2228c17169a1bbc6908ec9171e28fc838855f20f6443463e8d430cde40947bb8e090b6a2dc26a1cd431a2233fc7078d851c6236ac2da8c091da237645398cb11a5929766a1907b210611148868c7d18f6297460b8b4d217e344467f8e0f201240c46a18c7d217e31ec804907b2106305c6888cff1c1e0be42be8f591bce33b451f855f20e23dd46f8866f1c6216d46048ff91a3140c67648ecb15322e3c6558a3f0abe37c433780591b0a38c46b88dab0b6a362c76884ad143a37644f38d3f2062354c8908a5514f629cc6cf8aa5181232642d08ddf09ea0db45e28f4b1f8534b66a98d2c98fb3eb47078c7d1c6216d46ec8d9098fb31f483d8c17217e26c47578c1718fa41ec25890bf119235d46f88dc51362420c5c48c8f1cf13abe7658445210533b678c8cec98fb2d347079083221a111463e85b51afa38c47bb8cb30b123abc6d58c55155228746f48c1b17ae40ea63ecfad1bb23642671cce31cd92aa660b90bf196a2aa43f38deb17a2321463e4f779c1e38c47d68a891846420c6888b4d088a3ddc8418445169a34448868ac31512308c5e88c851d9215f44648a4d1b8a35d47358df11d7231e45c48f791362113c83d8c071aa63ebc73f8ca11b32295452d8d0515f139fe6478e7e9ef3323c73c4f77947e157c6f886ef000a06e46908f771ef2368c8128de71d923b2c7b09071166e01b44d8844f1f8241ec66288951ea61ae46038d90998b3eb46628b8b0b8e1aa46038d90998b323c73f4cb1848632c2603cc0720d1308e8868c2320f642fc6d08cc51582178455d8e53153e3442611cc2304960b2451f50d99846436476b8e3a957742fc6d08abb153e344255dccc51576314466290bf1b4217845608e5515262e7c57283db1a212a4e85f8da10bc22aa45578a9294df29bc5188a691a59308e6888c231c76401c55f8dc7162641ea55fd007184638ec85f8da114922afc8348d911f592c4e85f8da114923314589910c957f42546218abf14c5308e85f8da1200e308c83d90a11a22322c6a98cad1ffd322e52490691582310a656d0bf1b42292470c910c984734448038cc5217e36845248a9f158217847294b13957a2a7c2f08e52a17f42fc8868ac316722f5c7ff504da09a2c4c89050bf9c7642fc8038c2320f632b45cf8ae519163444855cfad215641a46c84cf3840233cc7608ebf01562cc48514c2398463a9471d4e0f9c1e36845fa841d20f63c946118b0e9e4b383c6d08f25182e2d72792cf251bb216d46be8bf503d22efc6558e0f1b423e947078da11a4230cc5c78a331dd130ce690857d18662fd420e907b161a28cc7744fa59d9603448414a339e4a37642da8d7d17ea07a45df841d20f623147078da10ee60804679857d1e2a09946558d11194e28cc76080ab0bb611d457c8bc51f4a2e246898b9e98672fd47928dd90b6a35f46d5910d05a230ca5facf2517ea41a46ec85b51afa41e45cf901115c62b946618c2f20f22d745718deb190a330c5cf8ae52022383c6d08c17161e37b471d8f2517ea41a465290df197241a437780050a6634847bf8f591ac63fac65a8d11169a2e7454d8d0f21fa04348778cd11d923f543038bd71932393480a912120a61cbc83950dfa1be43746884c2f9b56250c2a384ad185e38cc5758c05150629941218af101ea3f4c5568a91151e14c46738a4f14f1437654d90fd021a3f545eb824320a52b8e8088ae31e4a37642da8d7d2022434c6d5907915ba28d47078da116ba305c5878ded0e02420c4ce90dd1a463f22571d07b18a24432808d0791c763c945fa90692022330c56e8ae315c228d471d8f2517ea41a4808907b1c1e36845ae8c17161e37b45cf8dd90b6a32948868d13133a3f2417c88c91aea43746598c02998741ec7078da120f22d7460b8cc3161e37b45cf8f251bb216d46be8d711bd644346898ac3036611147e4857d1192303c5868d75196a36ac84f8de31a7e31546c58a59031a279c5eb8de918363c9a5aed00716ba4432587ce3b1c1e368485f900716ba443283cd07914b214a45878ac3221941e65eb8ffe9c1f3eb47928bf520d2383c560874d20f22ba472981e115ca2e7c6818cc694cf313c71d4f259b223eb2793cfaf17de3c9c7928a6717ce36ba621ca9f188604147e981911c91301e7fc8c0698071c041808d7d1c62300c6d589e710be37a47b08c1b17ae410a7bac6b91eea31d43548c631af132be25890dc94d729745358a691262069482190a30dfa1f8c6574a5d9da62f5c7d74b5196a229745fd4d439a863eb67d68ce122062be48888d2ea20734bc65c910315fa362463b8c97193e42a44f38a31145e324c5a7872f19e24344655904520ae29ec2418ea11bba38146b58cf51b9e316c65b8b451bce32cc80f9063198a3d3c69583dd20fe386a80fd01f1c5d33c657e9103169e362463b81d319e2335c8228e058302440a697cafd1a5e440c7028c251f3e37fc5a581d31e4633c48054b4b9c0a309483d83dd1a5e3e7c6ff90a915fa1cbc8818b4f1b1231dc4f390d11956) (ReplayFast.packedGroup 5 0x2af48864c4998922f046219007221a31245e08d851b42420c5168b9f17ae2dda841ce0f189216d47188a89210635f46118d851b42344485d8bbf15ca147c45a8b9d0f821ae463a8f531dce3e140dc8e6d1eb232147ba8ee8988736146d08d111492310a572cd911f5931267d68dd91b21448e6c28da114923444560912318922b945cf8fff1c324432624cd851b4229246888c49189629d43618afb221936166c28ab5221936167d68d851976420c222910d18fa401c5a690bf1c1e36445eb8dd90b6a35f47188ac31a6e3eb46c88dd90b6a383c7188d7d17ae361465d9083088a443463e9007169a42fc68889b11d960be42be8d211bce40ec7d69083088a32ec85f8e0f1b2237642da8e3113623b2c17c8de71a4244345618bd71f5e3b4c5378d85184e31f45a68a59167238ec623906914be37147e681a514d63b7c5f787e3163537167d6910d1b2237642da8ac3167238ec6a7838d2106111465d90bf1c1e38c44d88ecb119237142be8f131afa35c45eb8d8518fa401c6268b1519aa2f445868dab18fe323c73e8e37196613b465188b505d62b346c58bbf1e4e4484332895f10b22d5281dd03b17322fcc6228e3b173e42544f38faf1da629bc688907d1c2e41a47e681a50dfa2c6a84acb15212a2f448348b0d1b56287460d82c71792291465a8c671fbd34de83d8d37209a3b4452c838d167236ac6f58c8d17a23b242be8f151fd6329c65a8d9918b234fc5df8917116a33ca826c9e720762e648268b9e988f401c6888c471536313c77d811b200936167d68cbb1b0a41ec8418445221a31f48038b4d217e344469b8ac31f92439452c838d167236445eb8b9f1bd637645728bd10b6a248c8558ec91afa41b417c857d1a4236ac6f38e2d210232346df8fdf214632d448b8d3e9f933eb48038d37217e279c7e48e3b173e37ac5318ae517a242544918ec905f2379c5f98f611b222f5c834906d218636fc5a88af91932245c52a8a9d0ae239127e4cbd71ffd2dde59c8ffe997744348418c7d200e383c65d87591c6216d470c8b769b0b3614841844518fa2d3485f8d111f9226c476582f91a4216746f38bd71f5a401c6c88bfb193224c484288cb20d22adc8378a6697f7082c8038bfb1d0e3a348348cb5110628fc24f906f1c7637ac6278c6a9f933eb47078e310b6a37646c84d859f5a383c6c287e91c6216d46ec8d909b0b383c841910d1b0a111485f8fc91c1e32ac54c4fc9962a2f446558fc89b0b32ec3ac8fb11b0932ae2be88c91e26371463f8cab1bb216d471889b1191e39f2655cd911f592a668418445221a2d3485f8e0f1d923b2c54c8cab13621dfc6c28e311b56)) (q (ReplayFast.packedGroup 2 0x2e7c6c88dd90b6a35f489190071512312486c8d851b4232146448a351bd636ac83890d3143230e46ba8caf20f5338e6718a3519aa2b745e8903720f612c46de90990dde14cc7bd8da3181e2c346478c7f0e8e39f2671cc7920e2157c6714ac19b0a36845608bd716ee4432891cbd7224531266c28da11892) (q (ReplayFast.packedGroup 1 0x35c41ee8fad1c1e443471885b51bb23642886d10d1f5a2b0471d8d4f1b2237646249123200e31e454490d9169236146d08d11156a33f46718fad1582) (ReplayFast.packedGroup 0 0x6b88fad1afa16d46ec8d909ae3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081041000000000000440000020040400010400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081041000000000000440000020040400010400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,40,58,66,77,102,106,156,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b29,b33,b38,b51,b53,b78,b81,b84,b87,b93,b102,b117]) rfl
