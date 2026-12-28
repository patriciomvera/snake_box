import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 124807791796355)) (leaf 4505993)) (.fork (leaf 4374801) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 58039191)) (leaf 841863303177095435342177665044)) (.fork (leaf 4407711) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 105014032031887)) (leaf 464315605771)) (.fork (leaf 1247920940039705221736103870584) (leaf 44025258081))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 112705378295877)) (leaf 41877512257)) (.fork (leaf 4424149) (leaf 57596769))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 970595771292620742025836265480)) (leaf 66526426865737)) (.fork (leaf 70927023349823) (leaf 58384695))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 110512261243017)) (leaf 455590388467)) (.fork (leaf 4424129) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4358443)) (leaf 124802288115811)) (.fork (leaf 53823291506) (leaf 4342033))) (.fork (.fork (leaf 112706183635021) (leaf 136905641074869)) (.fork (leaf 55401045) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (leaf 1247920940039705215139034103928)) (.fork (leaf 453979579121) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 56679153) (leaf 18144022454287)) (leaf 4227333)) (.fork (leaf 85214097530891) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4538775)) (leaf 454248047345)) (.fork (leaf 4374789) (leaf 139105066262651))) (.fork (.fork (leaf 4374827) (leaf 106115691372703)) (.fork (leaf 80823433846787) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 141303956299993)) (leaf 1084509830362490931464203714614)) (.fork (leaf 136905641205941) (leaf 4227345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 7129)) (leaf 46440415236)) (.fork (leaf 101716973494325) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 35736342732825)) (leaf 1030033819615609697566438064160)) (.fork (leaf 464449839883) (leaf 53328528777233))) (.fork (.fork (leaf 66527500754985) (leaf 172)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 109411541508227)) (leaf 4497955)) (.fork (leaf 130303739125805) (leaf 4522493))) (.fork (.fork (.fork (leaf 53598585) (leaf 4456841)) (leaf 452368769771)) (.fork (leaf 56482521) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 127005338443943)) (leaf 72022507970563)) (.fork (leaf 117111747322053) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4538779) (leaf 841863304062557166928214392852)) (leaf 39033669476355)) (.fork (leaf 437603017411) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4243741)) (leaf 58006419)) (.fork (leaf 4276505) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4407727) (leaf 4260113)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4587987)) (leaf 85214231765019)) (.fork (leaf 69827109511271) (leaf 4440549))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1109271653573446052925511303232)) (.fork (leaf 122606352326811) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4489645)) (leaf 55253571)) (.fork (leaf 141304224751841) (leaf 4473289))) (.fork (.fork (.fork (leaf 4489723) (leaf 737863646672391243276268879882)) (leaf 69823350956087)) (.fork (leaf 1030033819615609698666218127392) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4563499)) (leaf 39035280089091)) (.fork (leaf 44535523123217) (leaf 470624609051))) (.fork (.fork (leaf 4391269) (leaf 15976151900248694787)) (.fork (leaf 54532587) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 42334217674757)) (leaf 106114751766673)) (.fork (leaf 464852542219) (leaf 478410187567))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 33538661785629)) (leaf 4407803)) (.fork (leaf 85214231748619) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 1208304440598833875863278780520)) (leaf 64328209031237)) (.fork (leaf 4588027) (leaf 120406925860891))) (.fork (.fork (leaf 57465681) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 85222151577731)) (leaf 66528440279095)) (.fork (leaf 54663675) (leaf 681))) (.fork (.fork (.fork (leaf 42817151055) (leaf 118211393151111)) (leaf 4325755)) (.fork (leaf 18143888236565) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 461630923525)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 55531042086981)) (leaf 35736342700049)) (.fork (leaf 455456154355) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 67626072694811)) (leaf 45501833335)) (.fork (leaf 44535388905489) (leaf 42414448713))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 99517815234611)) (leaf 970605442699177659059233914888)) (.fork (leaf 935920755438411884356153589818) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384737)) (leaf 931005867666333555936184696888)) (.fork (leaf 31339638497305) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 66526426882073) (leaf 68725718491165)) (.fork (leaf 767577834835439090877182820374) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140204444672215)) (leaf 57731273482279)) (.fork (leaf 53205321) (leaf 4555265))) (.fork (.fork (.fork (leaf 54696447) (leaf 29139004465157)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 827006209981051255601953849414)) (leaf 53330676293649)) (.fork (leaf 56187573) (leaf 70925010083873))) (.fork (.fork (leaf 4571561) (leaf 96218610196615)) (.fork (leaf 4309265) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 114912724066501)) (leaf 114912455172233)) (.fork (leaf 575) (leaf 54483429))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 136904835899561)) (leaf 732911280207620468745741565960)) (.fork (leaf 1223161534459014884902752075886) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 1064700371882249584611597336622)) (leaf 4571547)) (.fork (leaf 4358441) (leaf 12645390409731))) (.fork (.fork (leaf 17043571204103) (leaf 452771472107)) (.fork (leaf 96217938911367) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 57072417)) (leaf 46732801122309)) (.fork (leaf 51407077454) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53332555702301)) (leaf 91819355463811)) (.fork (leaf 100617059360903) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 70927023808609)) (leaf 121510330736837)) (.fork (leaf 53008689) (leaf 4243813))) (.fork (.fork (leaf 55530505183301) (leaf 119311441764553)) (.fork (leaf 57449295) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 46574649350)) (leaf 69827243532351)) (.fork (leaf 4571529) (leaf 4276553))) (.fork (.fork (.fork (leaf 4588009) (leaf 54499815)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55530505150469) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4440501)) (leaf 653)) (.fork (leaf 136904298930329) (leaf 41743278143))) (.fork (.fork (leaf 44535523156041) (leaf 990414902064898750246649135120)) (.fork (leaf 35737416605737) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 127008828350631)) (leaf 52822711)) (.fork (leaf 1010214688548219814063071363096) (leaf 4358465))) (.fork (.fork (.fork (leaf 4588005) (leaf 1158785629363652716749034913876)) (leaf 473980461859)) (.fork (leaf 101716972740661) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1109271653573455062323789299776)) (leaf 138004616012003)) (.fork (leaf 4235779) (leaf 89619526868995))) (.fork (.fork (leaf 55220799) (leaf 43488321625)) (.fork (leaf 138004481663099) (leaf 124801482776643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53221707)) (leaf 955748349207967563039883952259)) (.fork (leaf 127008828317795) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 55941783) (leaf 473711993635)) (leaf 56630151028807)) (.fork (leaf 123710025212113) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 4366867)) (leaf 55056939)) (.fork (leaf 110511187435657) (leaf 56335047))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1064700371882245078263190896686)) (.fork (leaf 4407703) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 50064736314)) (leaf 29140078370853)) (.fork (leaf 7194383321030331514884) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4555261)) (leaf 95115071070253)) (.fork (leaf 4506031) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 16084304263614980227)) (leaf 46843117578)) (.fork (leaf 58384725) (leaf 442032743119))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 47832447000599)) (leaf 110510650499207)) (.fork (leaf 52883652708) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 123705863954585)) (leaf 1208304440598833875861399470184)) (.fork (leaf 444985893593) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 435992208065) (leaf 66528305913909)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1247920940039705221737177874552)) (leaf 445254361817)) (.fork (leaf 55761537) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 57056031) (leaf 472369652513)) (.fork (leaf 4522421) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 56154801)) (leaf 4440531)) (.fork (leaf 623) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4227393) (leaf 120406926254107)) (leaf 70926889394241)) (.fork (leaf 136901614297269) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 649)) (leaf 110512261111943)) (.fork (leaf 141304358969569) (leaf 4456873))) (.fork (.fork (leaf 58384741) (leaf 54335955)) (.fork (leaf 4391241) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4440571)) (leaf 35737953542169)) (.fork (leaf 57662313) (leaf 133))) (.fork (.fork (.fork (leaf 4587983) (leaf 70926889590881)) (leaf 4522465)) (.fork (leaf 4276533) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 88521357615247)) (leaf 99513654485013)) (.fork (leaf 4325697) (leaf 87421577519247))) (.fork (.fork (leaf 118208171532423) (leaf 125907840344261)) (.fork (leaf 124801482793059) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 35736342749209)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4292909) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4440525)) (leaf 599)) (.fork (leaf 1188499817268455153417153937504) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53332287348821)) (leaf 1158785629363639204299945443412)) (.fork (leaf 1079557465668652625655670014100) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4473257)) (leaf 141304224751809)) (.fork (leaf 68727329169461) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 14844950634499)) (leaf 4440573)) (.fork (leaf 4522423) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4325659) (leaf 1105924)) (leaf 136903762026697)) (.fork (leaf 140204713140347) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 125908377215173)) (leaf 4210959)) (.fork (leaf 4522497) (leaf 55417431))) (.fork (.fork (leaf 35738356211743) (leaf 48185458718)) (.fork (leaf 66526426767385) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4522453)) (leaf 139103322218701)) (.fork (leaf 812149115309177476872504115208) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 51809779796) (leaf 58384705)) (leaf 53331750412365)) (.fork (leaf 99517816021045) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4522395)) (leaf 123709622509769)) (.fork (leaf 124805644050563) (leaf 1267728283084220669928156954752))) (.fork (.fork (leaf 4506083) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 767577834835439091427274276902)) (leaf 4456961)) (.fork (leaf 64328477483107) (leaf 135804653068439))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4309327)) (leaf 4268551)) (.fork (leaf 871577492225609516479488393248) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 56302275)) (leaf 129207851311203)) (.fork (leaf 52212482138) (leaf 4456937))) (.fork (.fork (leaf 123709622493337) (leaf 88521357615255)) (.fork (leaf 141304358985975) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 40266702889)) (leaf 68725718556749)) (.fork (leaf 58384665) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 66524279119897)) (leaf 4555235)) (.fork (leaf 138004481728715) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 445120127705)) (leaf 114912724066449)) (.fork (leaf 4522451) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 4456849)) (leaf 122606218076311)) (.fork (leaf 35737953558581) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 119311307448473)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 53401953))) (.fork (.fork (.fork (leaf 57285435) (leaf 1129071441495734758279226654792)) (leaf 106113677910169)) (.fork (leaf 4424105) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 97318390292525)) (leaf 58383297)) (.fork (leaf 439213826761) (leaf 95119232573485))) (.fork (.fork (leaf 56122029) (leaf 4538755)) (.fork (leaf 35736342732817) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 57990033)) (leaf 134705812644067)) (.fork (leaf 21441483431939) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 58384681) (leaf 125909316690019)) (leaf 871577492225609516479488393296)) (.fork (leaf 56628540153895) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 123708011454617)) (leaf 822024830477183337389646970892)) (.fork (leaf 45636067449) (leaf 4391245))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4555237)) (leaf 4530727)) (.fork (leaf 4530727) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 871577492225609516479219892256)) (leaf 58384669)) (.fork (leaf 48934106505241) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4473303)) (leaf 30238650343447)) (.fork (leaf 137997098901619) (leaf 26941055115281))) (.fork (.fork (leaf 53565813) (leaf 5021748)) (.fork (leaf 4407759) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 66526963769429)) (leaf 4210987)) (.fork (leaf 4473317) (leaf 43085619283))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 99509896421429)) (leaf 112707257376845)) (.fork (leaf 53332287348809) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 15971647750865510403)) (leaf 131407277777123)) (.fork (leaf 112707257344069) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 56351433)) (.fork (leaf 1267728283084202655529647472768) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4227369)) (leaf 127008023060679)) (.fork (leaf 55528894341157) (leaf 4571545))) (.fork (.fork (.fork (leaf 56367819) (leaf 931005867666333557036501762104)) (leaf 87421577486363)) (.fork (leaf 4506001) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 34638307581975)) (leaf 53942691)) (.fork (leaf 4456905) (leaf 84122371432583))) (.fork (.fork (leaf 4424109) (leaf 4309291)) (.fork (leaf 68726792233005) (leaf 99517816152117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 1084509830141125496230477217846)) (leaf 57088803)) (.fork (leaf 673482905652448238364382035976) (leaf 4374825))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 455321920243)) (leaf 4440493)) (.fork (leaf 56908557) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 990414902064898750246649167888)) (leaf 673482905652376172523805573128)) (.fork (leaf 127007083520135) (leaf 139104127590573))) (.fork (.fork (leaf 40132468775) (leaf 440690401997)) (.fork (leaf 56631493189671) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 130306155323469)) (leaf 136904835801289)) (.fork (leaf 4292907) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 585)) (leaf 55433817)) (.fork (leaf 473846227747) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 443777786579)) (leaf 1049843277800734667185996464168)) (.fork (leaf 121509793800269) (leaf 54319569))) (.fork (.fork (leaf 130307497500845) (leaf 141304358969537)) (.fork (leaf 668530540958600925356459376646) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 65427989127267)) (leaf 53778831)) (.fork (leaf 1104319288916514748262704726078) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4268551)) (leaf 139105067163771)) (.fork (leaf 57416523) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 21442020302851)) (leaf 4407743)) (.fork (leaf 1049843277800734667185862017064) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 53926305) (leaf 56924943)) (leaf 767577834835439091427274276886)) (.fork (leaf 66527500755017) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 438945358537)) (leaf 70926620958785)) (.fork (leaf 113811198697607) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 437468783299)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48856629288) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 137996964618331)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1005271995260933923337441165334) (leaf 734096635537178628))) (.fork (.fork (leaf 4407791) (leaf 123705863905425)) (.fork (leaf 24740152582149) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 88520954912905)) (leaf 98)) (.fork (leaf 42334217707533) (leaf 53746059))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4506057)) (leaf 53332287332425)) (.fork (leaf 16079734143533146123) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 44535522664463)) (leaf 629)) (.fork (leaf 66526426865689) (leaf 4522489))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 113811198828687)) (.fork (leaf 1129071441495703231432567619656) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72019286745091)) (leaf 639)) (.fork (leaf 106113677861009) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 54352341) (leaf 53332287348761)) (leaf 792339655980340863884071403552)) (.fork (leaf 593) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 112707257475149)) (leaf 473443525411)) (.fork (leaf 29138736029701) (leaf 4334095))) (.fork (.fork (leaf 135805190037703) (leaf 742796666782183246296282071052)) (.fork (leaf 139100905971885) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 52642485)) (leaf 4587977)) (.fork (leaf 1252872095844639916863203786938) (leaf 4235779))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53762445)) (leaf 103915996749877)) (.fork (leaf 105015642808479) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 58219437)) (leaf 4522491)) (.fork (leaf 50601672770) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4555257)) (leaf 1064700371882249584611865968782)) (.fork (leaf 121509793341517) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 87421577420827)) (leaf 107211175518211)) (.fork (leaf 457201197817) (leaf 470356140827))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 140200551833759)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 48934106112023)) (leaf 55958169)) (.fork (leaf 57613155) (leaf 4440469))) (.fork (.fork (leaf 44964896879) (leaf 57731139264581)) (.fork (leaf 1064700371365736244199323451438) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1257824460501553204927940493436)) (leaf 53332690001951)) (.fork (leaf 4210971) (leaf 56711925))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 137997098901595)) (leaf 54122937)) (.fork (leaf 473577759523) (leaf 114909770817673)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 34636696870927)) (leaf 141304224555201)) (.fork (leaf 136905775308983) (leaf 97318524526737))) (.fork (.fork (leaf 49796268086) (leaf 136904835915977)) (.fork (leaf 732911281978543928618877485064) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 625)) (leaf 53332555767885)) (.fork (leaf 99515801968661) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 53975463)) (leaf 4309293)) (.fork (leaf 101716973658265) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 1010224360840251973481320742936)) (leaf 42336097181701)) (.fork (leaf 1158785629363652716749034520660) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 67626206978075) (leaf 18143888220177)) (.fork (leaf 58186665) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 55237185)) (leaf 57645927)) (.fork (leaf 732911281978543932467369525284) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 643)) (leaf 4596271)) (.fork (leaf 4260169) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 673482905652448238364382052364)) (leaf 4276521)) (.fork (leaf 95115071037453) (leaf 57826173))) (.fork (.fork (.fork (leaf 4440523) (leaf 4407779)) (leaf 121510062301261)) (.fork (leaf 635) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1267728283084220674327277469824)) (leaf 87420906365063)) (.fork (leaf 100617059377319) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 89619258433539)) (leaf 53582199)) (.fork (leaf 4497955) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 72018481422339)) (leaf 4407799)) (.fork (leaf 128106594902153) (leaf 58384657))) (.fork (.fork (leaf 119307280507017) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 119311441666247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4489633)) (leaf 44535388905541)) (.fork (leaf 53330676293661) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4260137) (leaf 47380054034)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 139104664461493)) (leaf 67627683438675)) (.fork (leaf 4325729) (leaf 64328208916533))) (.fork (.fork (leaf 95111044505613) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 43435608825863)) (leaf 439079592649)) (.fork (leaf 99509896388629) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 476933612333) (leaf 106115288703129)) (leaf 4301323)) (.fork (leaf 57039645) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53332287234073)) (leaf 56892171)) (.fork (leaf 123709085556881) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 31339772813353) (leaf 14844413698051)) (.fork (leaf 54303183) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4243717)) (leaf 54876693)) (.fork (leaf 47834058006599) (leaf 55777923))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4588033)) (leaf 18144022437905)) (.fork (leaf 58399683) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4342041)) (leaf 51944013910)) (.fork (leaf 53330676293663) (leaf 55530236715013))) (.fork (.fork (leaf 129207851573347) (leaf 4506089)) (.fork (leaf 106114751783085) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4538849)) (leaf 693292364427837485998026178568)) (.fork (leaf 53795217) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4456857) (leaf 732911281978543932467369508872)) (leaf 139104127393965)) (.fork (leaf 4473315) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 5021876)) (leaf 111610833232003)) (.fork (leaf 4432411) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4424097) (leaf 55024167)) (.fork (leaf 4538839) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 55630449)) (leaf 35736342749201)) (.fork (leaf 461496689413) (leaf 114909770817679))) (.fork (.fork (.fork (leaf 55450203) (leaf 118207768879239)) (leaf 74225826193411)) (.fork (leaf 83022322917507) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 46734412161093)) (leaf 4473241)) (.fork (leaf 693292364427837485998026178580) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 134702591025205) (leaf 85221614641283)) (.fork (leaf 940910596906454227163330347068) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53328528744465)) (leaf 4325661)) (.fork (leaf 990414902064898750246514917392) (leaf 55990941))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 103916265447477)) (leaf 4506085)) (.fork (leaf 141302345244833) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 46173003905)) (leaf 4456953)) (.fork (leaf 437334549187) (leaf 5014111))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 66526963769417)) (.fork (leaf 457066963705) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4588003)) (leaf 4506061)) (.fork (leaf 792339658304644129070137147440) (leaf 4342113))) (.fork (.fork (.fork (leaf 455724622579) (leaf 693292363247137775041065943048)) (leaf 1153833264669796396540917596242)) (.fork (leaf 76425118900227) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53332287299657)) (leaf 4260161)) (.fork (leaf 44) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4489665)) (leaf 435857973953)) (.fork (leaf 100615985488007) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 97318390276241)) (leaf 56171187)) (.fork (leaf 4489679) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 57432909)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1049843277800703140339202981928)) (leaf 114912858317001)) (.fork (leaf 641) (leaf 4456929))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4522419)) (.fork (leaf 615) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 443375084243)) (leaf 124808194449539)) (.fork (leaf 92918464454791) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4563499) (leaf 464584073995)) (leaf 85218258313243)) (.fork (leaf 655) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 85221748859011)) (leaf 436126442177)) (.fork (leaf 4407767) (leaf 58384765))) (.fork (.fork (leaf 122) (leaf 4506063)) (.fork (leaf 56531679) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4358445)) (leaf 140202833862815)) (.fork (leaf 68725718556701) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 85218258296859)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 57219891)) (leaf 4596271)) (.fork (leaf 129207986053219) (leaf 57252663))) (.fork (.fork (leaf 55614063) (leaf 117110136316053)) (.fork (leaf 5014110) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 112705378295821)) (leaf 464718308107)) (.fork (leaf 4276503) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 57629541)) (leaf 123709890928845)) (.fork (leaf 931005867408065628105368862776) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 140204578889967)) (leaf 4358525)) (.fork (leaf 53332689936415) (leaf 4456897))) (.fork (.fork (leaf 48453926946) (leaf 35737416605713)) (.fork (leaf 4538783) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 127008827564131)) (leaf 4587989)) (.fork (leaf 647) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1188490447982663666200514658400)) (leaf 89620063739907)) (.fork (leaf 4555201) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 65427854876743)) (leaf 101717107974313)) (.fork (leaf 99509359501333) (leaf 24740957921293))) (.fork (.fork (leaf 56628540137479) (leaf 127008828055651)) (.fork (leaf 141304358772929) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 53286355050)) (leaf 965653078595662189055595044870)) (.fork (leaf 4473321) (leaf 47245819920))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 141304224768237)) (leaf 140204444672231)) (.fork (leaf 583) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 56875785)) (leaf 4342043)) (.fork (leaf 58022805) (leaf 136904298930389))) (.fork (.fork (leaf 4538769) (leaf 668530539777937239348428750854)) (.fork (leaf 103915460059181) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 92919001325703)) (leaf 136904298930377)) (.fork (leaf 48051224604) (leaf 4407751))) (.fork (.fork (.fork (leaf 4571543) (leaf 1030033818471898054197563752480)) (leaf 4325655)) (.fork (leaf 665) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 106115557138605)) (leaf 990414901474535384244131266576)) (.fork (leaf 631) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 107211712913411) (leaf 467805692693)) (.fork (leaf 54494462076) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 139103322218709)) (leaf 99509627953173)) (.fork (leaf 72022507954179) (leaf 475322802985))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 140202699514015)) (leaf 4571537)) (.fork (leaf 4538777) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 53331750395921)) (leaf 58384685)) (.fork (leaf 70926889607261) (leaf 39192829977))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 140204577906811)) (leaf 57269049)) (.fork (leaf 970605443289509498214958530568) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 107212249784323)) (leaf 4538785)) (.fork (leaf 141304358985951) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 56515293)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 97318389293101)) (leaf 4399639)) (.fork (leaf 123709890896077) (leaf 4243757))) (.fork (.fork (leaf 136901614280873) (leaf 56859399)) (.fork (leaf 114912724033613) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 76424849481731)) (leaf 98416693764227)) (.fork (leaf 1064685864255900868649226977326) (leaf 4440451))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 54843921)) (leaf 671)) (.fork (leaf 4211023) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 577)) (leaf 122608365592731)) (.fork (leaf 443643552467) (leaf 4571551))) (.fork (.fork (leaf 4571585) (leaf 4325657)) (.fork (leaf 4424161) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 454113813233)) (leaf 123705863954577)) (.fork (leaf 4440475) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 657)) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 812149115899509319876720754696)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 4587991))) (.fork (.fork (leaf 88521357598865) (leaf 139103053717709)) (.fork (leaf 53331750395977) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1163730740281207899548793618518)) (leaf 137997233119347)) (.fork (leaf 4473237) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4292893) (leaf 4465183)) (leaf 467402990357)) (.fork (leaf 70927023611969) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 136904835915945)) (leaf 87421443301511)) (.fork (leaf 57105189) (leaf 4424081))) (.fork (.fork (leaf 450892194535) (leaf 673482905652448238364382052360)) (.fork (leaf 123709622493385) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 123709085556937)) (leaf 43432789811215)) (.fork (leaf 827006209980988204657079271438) (leaf 56498907))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 127005338427527)) (leaf 125909315919971)) (.fork (leaf 55204413) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 53025075)) (leaf 134705544077493)) (.fork (leaf 120406926319643) (leaf 53188935))) (.fork (.fork (leaf 4440533) (leaf 1247920940039705221737177612408)) (.fork (leaf 812149115899509316028228730888) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 66524279136309)) (leaf 4309253)) (.fork (leaf 106115691372719) (leaf 141303956185305))) (.fork (.fork (.fork (leaf 42145980485) (leaf 633)) (leaf 57731273269289)) (.fork (leaf 30238247673863) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55040553)) (leaf 140200686117039)) (.fork (leaf 66527500738601) (leaf 463107498759))) (.fork (.fork (leaf 138003407790235) (leaf 827006209390692394298373619726)) (.fork (leaf 4424165) (leaf 4456951))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 67627817787491)) (leaf 120407194820635)) (.fork (leaf 137997233119323) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 43756789853) (leaf 138003542139035)) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 124806046703747)) (leaf 250)) (.fork (leaf 68727597867061) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 56548065) (leaf 4456919)) (.fork (leaf 645) (leaf 688339999733990172990103502854))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfec0374b3b967604425b8c77514260a4a5b7cb2d0f4e0dcc3f6860516db004c5b5c34b09752c865908b1d12c200cc29c82b7058209340b58671164d2d9e5a48b4309ba1f5c48980af0a96250c5954b6995ae20dc31984eb16ca153c2058b69163a25845908acf049a05ac5ac867105ea2c9c20b82c1067a14e41328115029a2d9a5b4c2b706fa28441604b678bee2d725b2cacf0b1e2d7a5b1c2570e2a2af4560881e96c3163c5688b5f8ea62d76507838496b726744d189a713521b0a5accb1d12c228ec51b824d02d619c45924b579686276c4ec89d316ae27644e98b5104ed2d5e4958a7b04ee175434280ae96ab244c5a9c54b12852d465a1832b015e1c5c342854b0baa250c53e8b4f84522cc25a6c8af0b9609ea598c8df1662265c4cc8859090a01ec21c4b319636204c06f874f00f621644cf848496972d0c5a584dd015e2cc44e682769663188c26e89130a9602bc3eb8b3096972d0c26e80af13a209da5a4c623168707b45a3c7a90452237c5a28b471332267c5a14b47968e0a6436f87a905f608a4495807b14a612125a3c0df0872204c58d899710b2292c5268485125617c417d86de968b266c4d08b4392aa2c6c42c8b418e9e204a59fc2b706fa102a59ec99d13461b0c0cb4b3b88060cac07986fd12b2159c06188bf01b2201259cc40314fe25cc01885bd166f17544e68276966b26744d189551636216402d88130e9e2cce1e58484966317545958a7d12861214114807a965b236c5964b2f8bda2cb637d83e696572cac4e682769657175453d8277139e24aa594c3f714661c3a593ca3514722c961fb8afb0e1d2c8e1608a35106e2bf41fb4b2192022c7e4498b1d92c20c6a58dc6650ac12c663e384fe962f05b427f4b15912e13fa589c5ad09fd2c4612784fe961f1c1c27f4b0d87ea13fa585c03709fd2c2649b84fe960f084c27f4b0589fe0ee40d34b0389fe0a240d34b0189fe1cf40d34aff89fe1fe40d34afd89fe140c0d34afb89fe0d540d34af98ab6178257bc1fd0bc12bd635e85e095e71cec32d84fe95e31cec18684fe95df1cec3d884fe95db1cec25c84fe95d720e439d4ae983c61cea573c03d0e752b963d0873a95c7127439d4ae18e8a1cea56fc42d0e752b7606a873a95b71a7439d4ad98e7613d42114ad78e76066c2114ad58e76175c2114ad38e7609e42114ad18e7603042114acf8e7624b42114acd8e760b9c2114acb8e761e442114ac989fe06fc0664ac789fe0d9c0664ac589fe00640664ac389fe25fc0664ac18e761d041a84abf8e76109c1a84abd8e76034c1a84abb8e7620041a84ab991ee178255bc4710bc12ad642385e0956715442f04ab18d661782557c39b0bc12ab602685e095570dfc2f04aa98bc204bc1434aa78bc208441434aa58bc21b341434aa38bc20edc1434aa18bc223341434a9f86a2026c39d4a9d86a223fc39d4a9b86a2183439d4a9986a20ad439d4a97895e033254ac14b01992a4e44080cc952316340664a8f8dca0332546c3d101992a2e03f80cc951323940664a878bea0332542c41501992a0e06689250fe92a0606682df0fe929fe066847f0fe929f606688530fe929ee066855d0fe929e6066874706a129de066842f06a129d606680d706a129ce066880906a129c619485e094df0d4426d80cc94db0d440c080cc94d70d4445380cc94d30d442dd80cc94cf20441a84a658a320d42531c69306a1298619d835094bf1f8c1a84a5d86a204740004a5b86a2213c0004a5986a2155c0004a5786a207dc0004a5586a21ae40004a5386a20e840004a5186a2013c0004a4f86a2252c0004a4d86a2195c0004a4b86a20c1c0004a4988b2069a523c28f034d291639f81a69487069c4c784fe9483069c35084fe947f0d240d34a3d834e230c27f4a3b834e09fc27f4a39834e107c27f4a37834e24cc27f4a35834e0bb427f4a33834e1e5c27f4a31834e1eac2114a2f834e12ac2114a2d834e21fc2114a2b87ba0a1a514c08b050d289e1de8422944b01b42114a2391ae108a510c4290845287e4018422943b13c42114a1b8ba6108a50cc2750845285e21188570e752856211855f0e75284e21187b90e75284621184c10e75283e21183e50e7528360d381170fe9282e0d388490fe928260d385530fe9281e0d381f30fe928164b882869407165c1434a018dda0a1a4ffc3d9050d27f614388cf0bc127ee2f1828693f30a1c14585e093ef0a1c28285e093eb0a1c0d585e093e70a1c00485e093e30a1c06285e093df101414349ed91661fd24f5c7290fe927a605b87f493cf24843fa49e586121fd24f1c7f50de203324f0c7f5011203324efc6010fe927763fa875b0199276e3fa80ed019927663fa85270199275e3fa8371019927563fa801f0199274e3fa8967019927463fa83210199273e3fa87c9019927363fa84d10199272e3fa88550001272609e8286938f21c414349c58afe0a1a4e1c223050d270636b8286937f0f0c14349bd800217ac3fa49bb896200024dcc14f000126de4418000936b164400049b3845a00024d8c6e9000126be000845306a126b6000882f06a126ae000853b06a126a6000803506a1269e000864306a12696000879906a1268e000849106a12686000886306a1267e000856f06a12676000820f06a1266e00083b506a12666000806706a1265e00088cb06a1) (q (ReplayFast.packedGroup 6 0x31de2618c770ba1345e402874909f12c7605183f7163a183a64dcc010cf2326a68ac2bd00a1344e4bc8b011a2311443878d0f8f860fca686c4cd049a0adc1be82c0945f30b45174ca98a2232a2653c19f194d335e66b801a96432c842e24c53848a314a66cccd904e12c8e59185f699ff33fc4164d0b922e25e41604d098526341e2a086d49a0b1ecc681c46d000534063e783fa99ff1c3c67ec7c30e0528be5168a2f000933ee05c8cf9824e0d4a67bcc2b197133d61a5863099cf28e457f8b03160a0fdc3878ce7106d2c9e26683f30b561f0c5934b2588a20fcc2d587c31649326e5e88c9a99e70d2c4764c4998920b02678cc49058133be38e877299db0abc3424cbb99760b02675c76d0d8d332e33d8cca99d309b44914ce7988a153c2d5840b08a21a2a672c6b10dcd338e205854e98ff31fc45f4ce197fa20ca599cbcf1665337e1b782a699bb0abc09480610b49336e094806111192cbe60c8b2e965b249c4a74b2f87921b6c5978119165933664c18cd7853e2c8e0a68b231642099266ac46b0e61332605387cf19922092669c67b0e21330666085a499a319ec1d38ccf8b3a111a666cb5f0fce00ea665c25300dd2c7e1be8b1f014533262ce8889088e04d433d8cc504a60a440374cc789ce1972662c93917ca1912661c7350f253306030880502521d2427c841a997f106c0948060997b0dbc0a84cbb95fe2c141fb8b3f906e2c7459f854e997329e45608ac7035932de07288b6996b22fc659c6fd0186159c4ac4cb18ea613aa591c1f1022a2c8c2054caf83ba2aaa64dc071129a326c3684cad95de0da2655c07506be32a62ed8ca7925e082433483eb18a532964aa8858994704d4037888907f6328641287ce993f139c0d44c9d970a305c5d38a2192b628842b44c9b8eda0b7264ccc610d2d325e61184f30af21bca64acbcf0345324e11f8c91900a06cc3a487ee991332244cb885908722d2c22686fd12b2159c06188bf01b22012647ca41077532365e88ad1159e0d0434b82db123e1e1429e8bc314d229b45554b5196862d44342892b14f61752645c4fd14c60a0a4f3c15f13ce08f2644cb1b1026037c5a5844d0dfa25642b380c3117e03644024c87969224aa642c6fd100a256406c8567117e030a641ca4b090932062a5871704ed31fe06c880498bb31744ca4c7d985a0a444268bcb026531ee1a98c65033931e65018c0d079a08f263bc357024e216a599cbf70fe52d164d28b3316892cae195864d0722152c48987170d0a2caa635cc1d1562044c6354c758b521fca639ca5114ae2cc2632c8b1036d31c653882eb18e2319445e4c7194e22be421a82eb0ef927ce5be89f3139228142b6806501e207e43a88b7498df0d2c4ca4c6d8eda2452635c1610fd131a61b783ec98cf22c41ab4c65922a1db44c64c6389ce143a630c76d03bd317e3188c5d8696004a62dc35d08da003262cc9950696261a5aac9cd139e1754495868516a9315e489854a98ab03cc1958b430e2e1374342854b089a17540cb89d5149e24ac5988b49928608a2629c53318a6209c0c18b4898a72d9c0cb822918a3293c52a8b3096bf163c5af4b23906e2bf45808b23188a1c3c5198a39189d2c8e3458451049a16ac15b837d1645313e1fb82c1163a313615b837c989731143874c49849a0adc1be840b0732153c48b883712f22bf4623c4510b560fda622c9610ce12c7658e816a963f2c7c04e4c438fae2d225a1c0af16852d1e4218b469883025447d4c3f8c120ab261ec75f089130ee29781d298730ddc0154c3792de1a0261ac3270fa930ce26c817e986322942dc4c2f84ae1c52616c3ff015930ae485861c98530b1c3bc4c2788c60422612c38b0081308e49f864898430bdc3d24c1f894604fa60ec8730b01306e11286d898330f1c03b4c1781ba203260ac5150379304e1b18016982325f43474c0f866e1f7a606c8af0b95302e13487229813137c5964c07830e2cb2602c8ab1659300e2e08b2c980309845964bff8e362cb25fecb2d07c6178255ccab916592fee2958b2c97f3073c5964bf786e62cb25fac02716592fce4b58b2c97e319f45964bef864a2cb25f6c7d316592fae26b8b2c97d305ec5964be7852a2cb25f2cb2d0e962cba5f1cb2d01b62cba5f0cb2d0a262cba5efcb2d03762cba5eecb2d06c22cba5edcb2d002a2cba5eccb2d12f62cba5ebcb2d0d1a2cba5eacb2d066a2cba5e9cb2d0fba2cba5e8cb2d0e0217825e7cb2d07e217825e6c66500e52f2e2f38b2c979319944204bc78cca15225e2c665071d2f0e332847906a12f063558b2e977f0e545974bbd808e2cba5ddc945165d2ee63288b2e976f0bfc5974bb5965e00b41434a05940a2cba5d9cb2f0d060a1a5d8c90d165d2ebe30f8b2e975b0b245974bab8ef62cba5d4c465165d2e9e0858b2e974b20fc5974ba38a8a2cba5d0c1eb165d2e7e1c68b2e973b2cb43488b2e97372cb419c8b2e97331f845974b97965e13945964b95965e09ac5964b93965e1c945964b91965a103c5974b8f965e24745964b8d965e18ac5964b8b965e0b5c5964b89965e25245964b87965e09741434b85965e1c6414349ef93de2cba5c1cb2f04e62cb25c0c419165d2dfe05e8b2e96fb24a45974b7b8c6a2cba5bcc2e3165d2dde3c68b2e96eb19940e34b738c36134c29486f90476209409a87cf109a) (ReplayFast.packedGroup 6 0x267e24d88250d7e1be2641c5f1053210e4641899f13323292641cc831b09352639a879307623522654cca910092c6e19e8416996b201465a8b4e96cf283c5b38acd0606020458d851f07092d9e5b38653106d2d9e4738b669913197c655c09119b314a46b6c4d30c36268e4d183c11ad92d9609d8b5796ae2d946868cd896af32ec5b24b6786d62c6e2e78b1b0242197c048852909a6186c5b38a4f13460f040dc88bf0186159c4ac86fd01e62d5a58dc1210cbe024429484d30c36268c1e081b9117e030c2b389590dfa2d3c17a81210cbe024429484d30c3600fc36a8b1b19560b140bc81cd11ea12041884cab927a32aa5b3c19713460f040dc88bf0186159c4ac86fd089a2d9c1148b49100a32a41c483c0934700fc36a838916352cf659e86d50a82296c4d18292967b2cf45268c88967b29640cb4b1b96362cf44ce895519112c6e6b88292964f1a2c5938450969331cc149899d12aa2d245984db19b62341c58d4db194ae2d241494b1b9636292c6444b1b94aa065a5a0cb41163526b66c4811108060cac1578b3c9b1336244d1c99d1346269c1d54b49933a268c02d4d8b9b5e362c2a54daf9b5e2d244d689991b5936be4d28b35125536b64aa8b309b572d6c52e82929ae329746b84b35966a36ac066888506a136ae6d587f50f9a03326d5c001113a0d4259acb351b5600042d883509b571fd419180cc966b03340ab83509b13269c4d48d8916692cf64d389a9167936a661f8280968b31cc1148a5b14ae19344a18879168a24aa5a5ca511b0a2d2c52e844d032d369e5dd82a3099133c661c88f0988b30742e84b3f985a2b0455d811b18061e725b0c7610b5235a660b8bcf181a35a43f64d878bd20d1a59bcb7913f227dc5c28bad16ea206c481812b144131564fc89f7025a01945c28a2117222dd2686ca3d147628dc6864cd5983221d25a1cb4304ed2d565358a6d0b25310e60882389b3f28545c28b931b3d287e61f84c9143e19b25a8c0f30656100c0888b51188609dc52a8a4f166208a452c89cf1256250c1958b550806153466a4c43832e113462185d5139a09da5a7c0f30656100c0888a83169e293c0cb8a83150229fc2268c5518862cda5a7cb2b169d2d7652e8b5b05262d740838a3714761c446c38b61167e1c3c6228a1119e1361e6c3867a994f03646534da5987e2e5c5c8895c997330ac3fd8cb89b471bdc5ee88f296cb284c5b24da19286161a6cfc7eb172206c45ba84cf0541367648186cf13f5366e2b5848a9b33122c2b5878e9b2f30642c14d899b1221e259fcb6114222cfa6cac78b129d364e5ab8805196a03ca6c8c6f910492c7e58f82c09943029c37c8ca09afb18cc1d3859d088e19ec3888b03134626ac1498107032e15f464486d50a82029c3e788250df2253c49382f516ae35f44024d8f88b62e4430a4d67982e359a6c6c71d0ee5362e4e88d7901e61bf44ac8567018622fc06c88049b130e444954b658b1e10f419e80bb03fe057415480250b6a20ec3ba8711052619ec5b28d87888e13ac2ce8633074d361606f8439102621644cb8b1a9a1b31245afcb3f18952d7652e8ad116b62d74149833d020e1c4433d84470b3a0e9c319841709d60bd465d8b5e964f2c9c6864d838dc60ea26c0c541044135fe50a8c17170a256c095890310361a645ba8b970fd535f63a482af1af713e465fccbf0b4935e6195871704ed288660b89ef144135de60b89ef03c22ebc1054d75957230743f44d73957e2aec57c85ef0ef931362be81e7014e1f3c41286f9129e249c17a8b59947a2d6462682c09ae32944644819696a72ae460e811311712cae5418a8114fe0cac5958b5510f209dc5a2871716a624aa6b7c06317261ef265ac0d9196935b665488049ad711b41ae4b5196861374079844d1656065c43c8a4f14aa29645a28c5513c22d426b4cc5d0fe5359e3d38b329acb10845ef88c49ac730745d988151752158a6b0cbcf0fe6357e62e8b4c9abb353462f8b4c98cb0d5c6328b4c9ab730440804d59955a3034325848d14e2182c6118d4d18be06726abcc2d15822aec662895719d733ac0ef4d5590de1d0a6a9c24d0c1d35460ba87c1118d353e55c85d102461fa26a6cabb157a07ea6a5c2db13162b6a6a4c16311f9334660e8ab90fd20dec2774b7186961fc266cc2f519b207fc0ae82a9004a16d441d8b710e222da46684b3f95f62c041fb8b3f0581351e1b783009a8b2abc0b08d269a87113462185d49a832dac4c34d3f909a2f2c1a686a500060d4c16d891f04da22c406781df0f6602e4662808f03f630ac0b78cb89a7b00842f2894c98ef307455c84b3086a31da689cd131466312269dcab314f629f40b08d270682261c16d84110f0a26545e185a9166534560ba8d1499772c1441b854f1976102a66dc41b19b60d0a69cc36f015132ee5818cba9a6f2f2c4268604997732ec5198a351a6b1c3c1608c4519cf0df412682b69977339c65d4d33909a33225dfcbbf13212ca622883f30b561f0c5944d31908a1e0c4794d2f8df203ba696c2b9001628fa695c81909d5349e55c8d269a532bbc57985929a4f30742a687e89a27343420583990a9e245c41b8d130581326e2f28c9a96bb2b445918b5c9a4b30b44c84d2392f202ca690c4e7035d347e25087429a3b2d942754d1b987a1bfa68cc59d0eba0862671cce3106d))) (q (ReplayFast.packedGroup 6 0x2afc6128ac90e552f365c1834b043e2f32787c05b090a21643268e469e1b2e0c3b686d3179936fe50a812710da36fa785ca1508da15ec6df4f09942a0d2c10e8dbe9e0f28543b686d11b7d3c1650a83bf1b7d361e50a81391b7d329e4028ca703652d964028b651b0d330e1a18cc307621312629c34318a6030c2b34ced832e33b42ea4d439a86065a6a4cd49032d3c0e0cb82af06553c060cb844d09b93bfe0d9880b0fdd3bf613b87310b7a11aa5a3c2770e621c5c5a34b6784ee16f40884cfd85820fdc051870f19fa2d9c07d84e296cf1e045b34d238582348c3b94efb85821dcc5b383330c49339e67382c09df30b0419982d296470e1401d87530fcd2c6e1c282f516462c6a6c0c38500762c8c34a4cb199620e1265bccb7070932ae17a849b1956249c02a4cd785ea00ec66b84169a5f0bd421e8b1a965b2cb417a4c8999120b8417a4cd999b208ec09a4d6d843234bc6b64ca985261d0c6c08ca899a70a4c66981069def175407986849deb00c42ea4ef387ee028c2d5876a99ff33fc1fb4d0f81461c3c687876a9aa7354c0514ef18d7e126a680c06f1a02268a590c8370ee62c842a74ce599ca20da777c83700960202776c03b087a1a525abc03b10321f9a68fcb571a3d27ee371857313f52dd6371843f16e93bae37189749dd31b8c3ca4b998ad60d945cc4ee78ad6039c5ba4ee58ad61962771c56b04a13b862b58216960f049c3cd8b0695b7049c2868ada9dbf049c3144edd824e264a76dc46d036a2b6a555c46d01fa2aaa5e1c46d0e4e2f0a76cc46d01c53b5e236859a9dab11b41824ed388da1002768c46d080d3b3e1a5835b15b53b361a582369d9702fc1508b749d9302fc31e4ec7817e080251fc8f90ffa28fa762c8f910ce27ea647c8f9092e323a761c8f90c713b0647c82e89c5f142c3578e2e950b142c2748a849d7f142c3b44ebd8a1605da75dc50b04b13ae61b78571160d3ade1b783011c5d3ad61b7872f150926ae1b7874d13553ace1b784ca9d630dbc0e14eaf86de033a756c36f0ced3aae1b784829d530dbc1fc49df8c2608cc4ef4ea78c260cba752c61309a936e62ba88511b713a8e2ba881b16e93a86398825b05993a7e398840308d53a763988913168d320e4958637072205126d0c92b0c6e36846414e9b8eda21945834e998eda004456d4be78eda23645f34e978eda14f45554e958eda09bc5424e938eda18bc5e14e918eda1092747c76d03153a363538c8e9d17034451f4e898a1228fa743c2ef17313a1610a89fa9d07123c4fd4e81823e36e273fc47b1b7139f63c38db89cf715b46dc4e7982aa277a73bc4b713bd39d63aa8b749ce714845ba4e7180ca2dd2737c131160d39b61788b069cd7124c5834e69900e2b6a733c3c517cd39964188aaa9cc70e5c7174e61809238ba72fc1911509397645a8a849cb701e44d54e598b9a2f0a72bc7db122d39564a386e69ca7071445b4e518f9e029a727c431068d393640584f89c9703cc1954e4988060442629c95918a52d062538b409c8f21e45a0c3cb168135fe60687890c620b6c208872f002613dc2378a849abb308c6ae4d9f9b3e35fa63bcc3718ed31c66068c709af7305c6bd4d57986e355a69ecc231a7934c66088d30992f076464b4c9b9846285457b8c9a9b4f30fc6d349e7981a279a69bcc111a6d2efe6168bbe9c8b30b40024e43986e017a720cc370629309e61387649c7f30444834e3d98261a2271dcc39088938e660684f69c6f303445e4e35981a1762719cc0d0fd938c661c86029c5f27843d64e2d981a1ed2715cc1309c1306660c883c9c5330642a14e2798221dba712cc2d0929388e61f87369c4330b43ce4e1f985a04ca70ecc2d05e5386e61b86669c3330dc3dd4e1798220f8270acc11011d384e61b84c29c2330dc4ab4c2f985e207a707cc2f01d5383661183a29c17308c4a64e09984607ea703cc2300a1381660886049c07308c2ac49ab935610da700cc3f12b937fe54f80b49bfb30640a04dfb987e177a6fccc3f019137de60989769beb304c1984df3986e25b26f8cc11020137be60882ba9bdb30dc0e84deb986e14b26f4cc3706e9379e61f83169bcb308c0464de398460f7a6f0cc2311dd377e61182349bbb31041ce4ddb9882212a6eccc410d69375e61b867e9bab30dc0144dd3981a08f26e8cc230de5373e50a87ea9b9b30344454dcb981a12f26e4cc0d0b3d371e606815e9b8b309c2df4dc3984e22a26e0cc2704bd36fe5e880709b7b308c35d4d47981a067259ccbb3167135164f0849f17e60fa40b0854d1a8a1eb46a38340988b2ae46224b53956e2d4a6ddca01144136e650281f89a4f2fcc6934d4d984635326a7cc1d1a9d32765008c9c9667305c5994cc5985a33126b2cc3f1ac92ed66088da2979b29cc5e64b75970a2dd2647cbb5191d35be61f8d6e9b1f30446c74db7985a1fdc5cb850098d72ae46354d67956a359a6dacbf31a892cd659a83aa9b6730b45038a0b068a2e042804d0795722fcc6224d7b93de2eb44ad4cdd826a22244124b2b88da169a59ccc1d00ba09042b14b3f97962cfa6bccb450a9629746bc82af032d2d2660c87769b5730642304cb5996a1b5440281e70a8215f46d58b4916721d24114811109f22cac20d8cdd032d31d65e78c17044e31d259cc80516721d246bd87629b0b261c652c34b0e25) (q (ReplayFast.packedGroup 6 0x18cc1d38ccf186226bc5608abb186e079c7288d911c1e29fc54381ef151a2cb47c580e912c63ff48098ef09c1f30dc0f38e511b22347431983a7199e26bc7bc8b2d142240547fd8cef1f193af652e8d911a3a18cc1d38ccf135e3de45968b651a922bfc5628ffb1f1a28446858c31168a2b0455d8a51203e03a44b1808519ba3bc458e8cc508ae0e0475e8cdf1c1e2d8c1598f3aa02b2c0c57f902119cd30de68e857d204e36447288a5d0afa393c6a48d1d18622d1452d8ac114ae2aec65a8c370226098c80f80e91ffa33145428456986f15f452e8d1d168a30dc54381ef151a40547b14c37996a34744d78d711f0230dc6188abd14b62b0452b8abb1cba3ad467481db070238f4662810f1ffa148c7e8848d1c1140868108c4e9eff2d1462b8a5d2049409e8138a7f1efe2cb2813cb4518ae297468b8cbf204b33b44e68fb6a0472c746a990219466312a80fc9731dfa3a7c80ec9cd1de9406e4e489191cf54066292831f202f312c6234f639ec63a7a80ac9af1ae23e0465a8c3115822aec07489631ffa32ac809ccc516c6404666f8380a01f2af455d8e0d08d2380a806cabd1576192c4108e0c964b1334292831f1649402e2be8b2d194332840f35009997e3c0a5a0ca5b18e629444d0cc83133626844d28b40a00f003c7cf500596f23fda801cf031a2e32fa800cacf1f313ffe6748ed3157a2aec5288d4d1793380c1658bc89ffb2da41d38d71135e336466e8f8f9f1e2cb2591c58f1ff62b3c5914ffb9ae226bc6ca8c891b223e3a7fccac11576301c7124ff789e639c27c6cad7159e3e327faca0f19613fce1258f109fe32bdc0358f0a9c1f2b0455e8e0e9fdf2eb47994fed94fa29ec7494feb96f6389a7f4cd0d0b1d3f9e31385251d193f965fc8f109fc7182c7194fe1897e3c727efc8911e213f764e989d919da2d0a7edcd1f1a2d3f665878b191c813f5e53f8eb89fab392c7ea8f6b1d3e23846404fd59e023a744708b429fa7089c43b8e9f1b413f466808d910c662cb41d38cb5199e332a7e7c9bf1302279a7e6cced16853f2e28b885f05223824662877119ed328e7808b429347268c00784f319452dce5b989a29f8f191c0b4887717ee2ab47e183131f8d3f261898b489f8f2ccc5ea834d1f8b34e45a44fc3955a16a45fb88771e2a34146214fc19e062d1a7dfcd0b19c93ef65d48df09f772e9c7914fb99c9a32fc7dbcf0319013ed672583cd19013ebe7818fae9f672ab45fc8c8a9f63350c78089cd16853ebe5a38fa71d393eb65588bf918e93eae72489731dea27345b34fa993362684787c9551e1d3e9e4e68cec991336546448d911f4b394465a4c8f8b92323a7d1cc7f18a53e865e08b869f3f271c5c08e709f3b025c71b4f9b953e2a6c07b8daa965313345944f99941e36027cbce4b1f2b31fc6594f6b949e36bc7b5899b13423c3a7c9cad10b1e2c8e5078b229f232b645688f8c9b272d6c5278d95191236446c98f8f9ca23e027c6cce5141e32da617c771185d3e2e6698b451ed225cc4e98efc9cab3e1c51e8a3b146e39546728ef915fa2c0467f4f8999ca32da7c3cf51147a342a7c2cf6912e6276c4e98f851dfa3daa7c2cf0313a62d1a7afcc0900d6145c70f4f83940e28246f686a91bd53d764ed89d91eba3e0c4e98b4314f6276c7808f5d1ebd3e0e7b58d429f03079c684857d1eff33046bc4f7d968a3dac74c4f7b99de339c7b7cf6f189d3de64e98b431ed2276c4ec8ef519022d147b58cd319da15f46604f779ed2276477a8e9d1d3e33b45a28f65997e334c7b24f7594e629d46214f73947628dc7b8cd53163a3dbe57d8c4a9edb110c58f8cee9ed729647af4a539a3e345c65f89d31eba32cc63f8d5516ba3d4a6d0cda114a618dc326814494a729345298b309ed32d943b18d49197e3d9e5ae8f658afa345a7b1ccc11e053d86225849f1c662db46214f5f990e31427aec9d31c9632027adcbf11e293d662fd84091add3d5e5f88aad049608fc7aacf1518b235d26bcc9d31af13d4e7818c809ea328ec51b84cd164930b661689db13b2274c7818ced14fa29ec6d68c81190d30b64e98b429a7f308c6168d3e96df2ad46088b6e9ac32ad460b8d609a77305c5f88d3a9c8f016c242885912560e447234b4180b6121442c863700862d0268ac4a51846345263cc9c118f13d3e4f886e30bba24c2670ca41024e24146704f4d93e202fc0d089309e9727c447c88c112613d264f88613083a24c26e7ca410eda11546704dff8eda1c7c6ff4b87970e06946e74f4793e209f44984f459482027c6704f43948218446704f418b8e37fa6d1c1ef18221b7424f8da29b4f2ec46d34c7b956a305c5fc8a71179e3034325848d104231ec1414d51979e305c2528d509e7f29d460782c29e7b29d460781049e7729d460786189e7330f40b34f3798422af40b94f3598422af43854f3393de305c1d94f3193de305c3644f2f93de305c4ad4f2d937a302c1fe4f2b937a302c2db49cb981e272c3ff4c1d976630743624f299766307402e4f27976630741d64f2593de305c4ad4f2393de305c2b44f21976630741034f1f976630742b14c2b98562b1c2834f1d983a2ae42774f1b983a2ae445c4f199836080a78bcc1d15720652656cc3b19593c565e78c170fe5325660b8c949917305c5e78c8a9e27305c5e782829e23305c5e784fc984b) (ReplayFast.packedGroup 6 0x342c4e689cf13a630c46b98a5b18e639446c88b2d14fe2b0c5628aff16063bd45948e49190609247218b2302fa02ac7c54e43938230a456081c11f1639ec6208b7f1c8633ac6644a47a07241044e789d3201a30a46188a5d157a296c56b8abf18e6338c8178b271b221b2c0968e5103ce15f468b8cbf1e063dfc7248a47151a2a246418a03138209247e88e030f1231a46138d6d114638b2701cb4b157a2aec7048e03128230e481b5039a07234727c5c935140627047c58f28948f2b5c6718b27126a339c4e78b4514b631cc7248e9f19062ddc5d48a03138239ec7948b39148e2d7a820cd7312e62d144d78b6720822844824904b1a3a18cc1d38ccf209a3564529504d9ae625cc5b39041168a29747db8cbf14224124826904b1a3a3fec7c68a11165a4054677504d9b2239440f3857d1a2d35660898f78a0972d1452e8fb7197e28446b9897315ae343465d8ce31a2e2da4673900f1fb615f41d38c4b04c606240f38a331dfa39446278d91165a40040748ed19da23372824cd7312e62d9c8208b4514ba3edc65f900d1ff63e346b889af1a162a1449a8d351a3a18cc1d38ccf2092412c7c08f7903de11bc5b28efd16462ea40748085110e05f47948ffd1ee6332c4ff8cc30aaa3562825d0491a6a34745a28a5d1f6e32fc5968d911ca2079c2be8d16a08b025c6a350499ff63e3480a8ceea0832d1452e900d20822d047db9049208a34746188e511b22409c68f9047111e2c8a824c1e70afa345c65f50479ca2364431983a7199e30a44d7877f115a0dec7bc8b2d15862b1472185651ffe09247e85045968a29747db8cbf1a1a32ec68b8fdb0afa079c7288d91165a40f44479000a07b2da41d38ccf185230c452d8a570efe22b472e8fff0492332a821cad7164141065088d7312e62d9c5a28a5d1f6e32fc8208ffb1f1a342c5a28a5d1f6e32fc5428c811682410c81e8d1d1ca2364453f8b2d16b23fec6778f8ca08735cc4de8ef4a083079c2be8d1697932a245468e511a3a18cc1d38ccf18522af455f8abb14a2092444780f519962f24591503d9ff63e346858b4514ba3edc65f8a8519022d0481e8cbb1a1a2d1452e8fb7197e345c2be81e71ca236445968b69074e4034618903f95122a347288ccf18522af455f8abb14a2092444780f5199640045e4cd191d7721146138165048e3aec67a8bc91c1140f65a08d73137a3bd281bccdb174e3c924dec9350d96280c4e18e2d13da26f478f8fcf20632e44738500da01a40c481b8b2514ba39247818cbf1a2e15f40f38e511b2235cc81b89cd1c923bd453f89d3165a40e468e4b259ff63e345088d0b168a297456b8b411406270481586cb0d8225445938a851d86338c65f8f031efe40ec74f884516462c947948b91123236e281dcec313a62ddc5d48db91e522ce45238a3ea0732b5c5905037a01a28446b9897320623fec7c68d0b16ce2d045018b4514ba3edc65f8a850d96270c6e950359c2a40ce5f28df8a05f343465d8b2c9ae729745b28d48a06340c46b98cbf03ce15f468b50319ff63e345088d0b1ae632fc54288c918622d144d78e511b2240c48178d1ca06318cc8139031074e347c50489d3140e34347b48ccf12e63de45458a87151a15343bf8efd1646258c0428dd51de23dcc6208b6317ea1bbc6908aaf1e3940c67288d9114222cb480a8ffb19de3e32817cad7164126f64de8a5b14a227540f48e469dd33fec6778f8c9b9337244fa8dca950b3fec7c68ad7164e3e1c6718d171a3a15f40f38e511b222cb457f8b03165135ce7fd8f8d1ae63dfc53f8b69074e403452e8f031c922d045468a87168a3edc6bc8a11186235c45a58ad715822aec365902b13ee2804542901b12322e5c5c18b7f16ee3a7c2a68fdb1a3e355466d81e71ca2364466e90271a3a338c7748b3f198a2c7c2f787af1d1a313a6b9cb2719dd3ba67288d9117ee0e9c6678c3108ae0e046638cdf1c2a2d8c4a08ee8950b2b5c5428b211a392a1653f8d7115ae2cb46c88e5103ce35543bf8b21164540ae4e08dd2a01b40348154ed194e239446c88b69074e333c6188a5b1582295c55d85ef198a20d422b83811da22a1466f8d73150e2a342468b631dd3332c18e8ef09a6b2b5c590500d95ae2c82807ca5d16ca35245b483a718622d1452d8a571a2e3f6c2be811304c606240f38e5f203e394476e8d91165a40040748963010a33747788b1f180620a45fa85fd1b513d8e2e48f3aa05b170c237901e986f2d1452e8f031efe07bc74f502b935e34745088633074e333c8158d1d0c660e9c66789af186e2b0c8168c37158635c45a28a5d150e07bc54681131ec634747fd8f8d165a2d646774f639b2239440f3857d1aaa3d8c72881e70afa26bc6b88f811ff63e345088d0b1a3a30c45a58ba901d223ac4b180851ffa3f446558b63010e17fc1ed8ce918c23b748078c39201a39440f3857d1ff63e346858b4b126a34d4774864b1c1e149418f8f709dd32af455d848d1c1140362668d531a2e403469a8cdb05ca27fc7748d7aa05b3de47bf8b2d197e364472881e70afa345a815cb2308de3de47bf8cbf1a2e15f40f38e511b222cb480a90299ff633bc7c64f3b96ee272473d501394563a327c5cb911cf534d65a58ac11576300c8068e2117ba383c7fd8f8d18820c7c6d48cef105234d2707cf2913fe345c66d4c379a3a)))) (q (q (ReplayFast.packedGroup 6 0x3edc65f8ffb1f1a380c53f8cef189a345a701ca110c660e9c66789af1ef2380c7fd8f8d202a33ba701cb2d1b2239440f3857d1a2d3dee7fd8f8d063e14947bd501996064062715d015208d3afe1cf8517198927ce7818e9e9f1f18cc1d38d71135e35b468c8f8ea05f2b5c5908d1c964b33446fb4fdb96fa39ea821d01519dd40f681e8ad72086274c7ed8a7f165a364472881e70afa40245a08b250efe40bc4478b21164540be82189d3207a3f6c53f8b2d1b2239440f3857d20122d045a28a5d1a2e32fc7818b250a9a3a7c8208ffb1f1a40bc5938ceea05f27444e786cb041a40ac6e48d8f13e640ba592ca5d1fb6410c4e9903d14fe2cb46c88e5103ce15f468b8cbf1e0640245a08a89151a27248208b45157a2afc8138b25140630a444780f5049235b47e88c2702ca091c75f8cf51c56364472881e70afa345c4e48ad7108a2c8c6718b27025a380c5e48b729c5738ac74f8a5116ee2ea41cf8df119b21c243908db897932dfc3908e7a9fb7410c81e89cd14ba2d1462b8ced197e274c7ed8e5103ce15f468b502f936208127edcffb1f1a28446c88b2d202a33ba76ecc0301fe3b746fc5043a07a41047fd8f8d168a29748078b41208629fc7db8cbf1422342c81f8a8511923f6c5a28a5d20863edc65f8ffb1f1a28446858a85207a40fc8078b410c660e9c66790411ae625cc817888f04922c8c4228efd1752345c2be81e71ca2332c5e4839f1ab63372817ca03168a29747db8cbf1ff63e345088d0b150a1b2c4e18dd29fb73f6c591888f205e2cb46c88e5103ce15f468b4c7388e63492821d03d201e2d044e190411ae63fec7c68b4514ba410c4478c73201e2d046b98ffb1f1a2d147688a111a162a1464089bd1de93b465a28a5d197e3eda639d0271f6e320465f8ef5142227544eb8d0b207e2a14591820d115a407c6c78193040a2de44c08e70a087410c72881e70afa345c5a28a5d197e3eda821d03d201e2d048218c7320823fec7c68d911da2284465f8d0b150a23248178b2d202a3ba2817ca09140e37b2639cc73208235cc7fd8f8d168a40bc7688a11164632fc68588ad150a407c64086cb041a27ac77a4c739b2239440f3857d18e5390e365820d13d531ce5a28a5d1a2e32fc7db5043a07a409c8078b411386403c5a08a031ff63e348218cbf1422342c54286cb1ba5410e5a28a5d1f6d3b465a28a5d1f6d409e6b88d1f1aaa079c72890271b2140fe817903f1a2d403e6b9897316cd3af65bb901a98b33c7462c8ff2a07b347456b8b20a01b3c4c67d8dbc9b0b36147144ca196f22da64e38ff69a6b064c6c749eb9b9227ac6c74d5b841a2dec6ad4fdb968a29743bf8fb71fb632fa814cb7b1f7941066b8904113a640a469a8b69194228448068d35205240f2806cffb1f1a342c7bf8cbf150a40345b48d35205241044e98d73168a39446c89027165a40bc68f8ac31646098c75e8f63203d40360f3857d1a2d328653f811319412da669a90292082274c6b98b4515ae34745088cbb19c62da467383a7207a40048068cbf1a2e403c7ed857d1896044c13181e71466407c7288c4f01d23b42806d00d208240a469a8d1d207a40040558ad719c62c9c79d8c36a07b06242378fdb197e3dfa69aca112082274c8068d35207a410c65f9039197e27344e78d7314b631cc77a8e491906390c0f3857d1a2d410e81e8d35205241044e9900d185230c46b88b4514ba3c0c7bf8a7f150e2a345968d911ca2079c6aa854d1d3e410c591888712c63f446558fff010e2d8a81cca7f208f2cb468b903f9b2240fc2be4e439ca23644817888f164540f669a8ffb1f1a342c8149041139a273c4e9900d185230c46b98d71168a296c5608abb18e640f47bf8ef5197e39245428c831382390c72890471b22347c8134e4383ce32d46aa8b2d115a407c5bb8e7b186609247e88fff106a33143908cd8a07b29fc3bf8ca1965a32846aa503f9ca2079a69ad029208227344e7900d185230c46b9897314b62b5c5608abb18e6347465d8ce316d22c9c1d38ccf1a6a347465d9029208227348068d73207e32fc68b8fdb0afa1dfc0f38ef5207a390a81fcd1d19762da41d390292082273c8068c311ae2297452d8c731e063dfc724877f1906355481f81e69a6b400444380ab1a6a32fc68b8fdb0afa079c7288ccb1b2240e45438a8d0a9a3ffc41a808716c63bc4339889512c62c7c66e8ea11806320c71089c1170639ea81ccd7314b631cc77a8e49111e320a69ad00d2082273c52e8a5b18e63c0c724888f1905390e7248b40a05328448144a4781ea35b2814d02903ce15f482089d3148e32d4596900d1c8634d45919039185214d46b68cf31a2e32fa679cc31157a2afc7bf8c37150e2a345448963184e32ac1238cf316c540a682089d3148e39446c88b2d202a40a2721ca47207241044e9846f1efe32fc68b857d03ce39446c88b2d202a40a2523cd351a3940b66b9902d168940e67fd8f8d2082273c8068a5b18e640e45238e4303ce15f48048c831f1641044e99039148e40347218cb5165a079c2be900919d63f444e78c7314b6320c6148c3101ea35b45288f7f1a2e32fa7c5cb2302fa02ac7c58b2719dd3aee61985171cf62dfc66c4a51957a2afc55d8a51151a2a2475d4ceba082273c8068a5b18e60924641500994ba392468b90089c8718cc1d38ffb1f1a) (q (ReplayFast.packedGroup 6 0x41be3239050a0db35046214dff971237fa835c103048626aa7cacf95209141a66429048a0cf315c832cf951e01418e556906190ee16a4599505f90ee2cca82ecc851a85416e1a28e70a0b32bcc5768e96a0af25547235055979607d47025053821a168c70d81cb1cc5414618c8b489a77293c43b8d3aa09f04b47388f25183e30e47054d0590ee2ab424f85a91a0a2ed270dce19059e386a6e2c21b1b8928be5938285145e34945dd8b1e94a70af44d5504d945a28c4743504b82e2312a77ecefd1ed63f02824cb431c963c046408f6a9ad32fdc6b449af9e3e1aa47904f8f8dba2ac45fb8b609aaf2ac45cd8ba718ea336a7d4cfa9190d2db60f786dd1b462db4719502b96ce40ac59d8cbf135a3422553cb3d1b6236246848d8b1b422a9c62b89cf18fe320c6598b31149e3c02553cd891a12362c6d08c811c9640bc6594da19f5236827c5cc851eb940be63f8b671b1234227fdc5f316813d2e7a58ffb1f1a3dfc65f8a11201633ba7cfc00f1f3d3d2e68e8ad71641383e45d85231bc12afe5148b86a05b28448164c71951e385a816cffb1f1a40b4638900b19dd2dbe55b860b1b6a316c71b4c719ff63e346388b2719dd31c66388b4516de297465f8fb712323c0c55f8e0f1e9640bc79d8f8b1d3d31c67fd8f8d18e22c9c6774ff997aa2d22638cb6f1c1e2b5c6388b2116453e2e55b860b1b6a00346b58a711c6d34de5f98db51a8234da715c7a71e252afe7fd8f8d205a2afc8058cee957f2afc65f8b4514ba3edc7158f031d3e2ddc7fd8f8d20362c9c6774e2b96de29fc7a5902d1ff63e345a28a5d157e162c6778b2716b238ac65f8fb71b6a2f2480d86971ffa2e0c6308b3f1ff23e2a7d0ca291f412afe7078abf164e2dbc56b8c71154d2afe7fd8cef1f192dbe7fd8f8d205a3dfc65f900b19dd3ffe6638d3698cb2adc68382f918c933ce6f08de509e61e7c1024d9f8c2e367a675cbe919d540f65d68f22a07335ac7a14d73975e1c34792500f94ba39248078d731e06274c81c8cbea03b02146f84e0f9ff63e34707902d1ff63e3480e900b19dd4076816901d14fe40f47fd8f8d1e962d1452e8cbf1e063edc5e4891920363ff479d8b831d3e36d434b8c61167e33cc7c58cee9c1f2c9c677500996fa13cc7bdcb751cfd3e2e7c58b1ea03b40b47fd8f8d1efe32fc8058cee9f4b18cc1d38fa4a07b40f480e8ad71ef63d2c7fd8f8d201241046774f7b96422c8a815c9d320712a9e5908b22a07b2c9c7fd8cef1f1940268168ffb1f1a40248058ceea01340b453f90091682270c1068f4b205e3fec7c68b4514ba2b0455d8cbf1af23c0c7db8ebb179233bc55781611ffa3c6c34b8c61198a30c435b81f5207929464ee9038a03b3fec7c6902d1efe32fc8058cee9ae735cc724901d201d35a63d38d689e9728447a58ffb1f1a40b4528900b19dd29465288aa720362ddc5c88b83179224644e989350d9640b4813902f168a2d2c52e8cbf1e063dfc7248e9f14fe2cb46c88e5103ce15f48158c0d14e2182c7bd8e0f1ffe2dbc1f78b729e973fec7c68b2719dd39f673e8f4b1d893ffe60688c9126a375c7078c3116dd40ae7ff902a94a340b47fd8f8d168a29747db8cbf201633ba4edc9db20712a9e7fd8f8d154e2c9c6774ec39d8639f2553d02d1ff63e345538cbf201633ba553caa714a22d1452e8fb7179240b47bf8a7f1ffa3c0c0e08f3b1d3e411c7248d79102e30a48178abf1d7607d45a08d5701ea04347c74c8f991e39f2823ca7f208d2a9e7fd8f8d154e2b5c4d7904918e22c845915049a05a26bc53f90090d96409c5a089c31406374a553cb2719dd3f663908b7f1b7131c68168ffb1f1a2afc8058ceea08f35e48234abf85d629c4816902f168a297456b8abf157632fc6bc8fb71562182c4e48ebb18e238dc34f898d18c632f47eb8c6d091201643be8fd9154e020a5afcabd15762d7a805cb591c55317662e8f14a01335cc4b98b672012274c80549af9ff63e348168633074e333c4d78f791efe32fc7158ceea0572d04501902a9d772b0c5968eba96bf1e0c7044d059a0a2cca6b8c633074e333c6b889af19963e047e84f6f99ce0c7c2928f6ea06f27fc5d38b3899d708fc6ba502199ce17f42ca90209f173a346274cf38bde3fe2750cd6b1c652d8e75b8340993332646224fff911e2d024f5c2971bd93ba677a8e489d1b189c51589651d193b467688ce69d1b2edc746503da07a2c7a4decc63091140f65a28e9f16ee40f2768c2a5046240827f3c039180e3d125e4c9c9179140ae8158b409493316c78d4de991762efa80cc78305f23572816cd1d15ae2c82820d04119cd407e5578c44a0830f5c2599020a07b2ec46f8503f938609246e94c37a0663812701cbf1188940be8178e03186e32fc7fd8f8d1422342c81f903d2082409c0c48b23150a407c5bb901aa0833fec7c6902f186e32fc5088d0b150a0834820902d16ee3ef2816ce03186e32fc81f903d205a2c8c8178e03186e32fc7fd8f8d1422342c80c8a85119224d4820901b12322e5c5c88de9183a3ca46778a4913ee339c7f38f6e986f40bc81e8ffb1f1a3dfc61b846f14a2356e5bb901b164e33ba528cad716422c8a626c48d1a8d380e56b8b211a393e967c78d191f4940664e98d170afa079c7288d91165a2bfc80c501f9ae62d140898263203d40be8178b4514ba) (ReplayFast.packedGroup 6 0x3b9602b8ee51bbd431621d8f1e9c9f079c2be8e4f1a92419c4b98d0916ce3622861c99d1a12412463f8cb2a18313cc5ba50bf9b1e377c6f8821b1746272a737c6a518de416473750bd93e208ba70fce1f1c4a166467b4a31933a3424833504d853a3a8a51ace851b36288285dc1ef093e2ac402c83e917ee3e3c2d48c75154a0d3465e8eb71632164a517cb7d18622dcc3168721001e28ba743c6cb13923a1a730cf391c513a1e73d87e51ba532ee4e1824913cd373607a845f1b9928b65168b011641344e5f68d129a1b2fcc6a74a2d989228b46868cbb165a364472881e70afa2cf46d88d17197e26b46848d8b18fe32cc7808c571f5236b45988e87209239846d08a7103de42ec6868cbb165a364472881e70afa345c65f89ad1a1231fc55881ef0dba29c41f48e33036e319c6da8ca916da32cc8248b7d140a2e146248a35209a27fc51890bd17963e7c66c50bd986226340f786dd14e22df450289c7170a31241428f6117b22f6c5ef8bfb217a271c14e8e70a17b3a0c4f88e970c9e011457c8cb9204633645dd8721001e349285dcf8f18a53a1e6868cbb165a364472881e70afa345c65f89ad1a1231fc6598f0120ba2d0a730cb7d138e343465d8b2d1b2239447cf8e711fee1d447e88b731cf6050c60983cd215f35046544a319a160e6251ac1e70afa345c65f89ad1a122e845d38ca7195216846934d138c8e310a624cc49146a344a516cd0d19762cb46c88e5103ce15f459e8db1145a2c0468b8cbf135a34246c58c7f19663c0462b8e9d1f5236b459889c716f2338c5938ca11fa228c41f49049216e36845588a710b0a12346a3869f036e35ac65e8c67215e2ac402c83e9182623846548b5316222c3c8598e60a15f39ec3a88e70a16729944744a319b223944780905d168528b66868cbb165a364472881e70afa2cf46d88d17197e26b46848d8b18fe32cc7808c571d3a3ea46d68b31145a28c482490b3194242dc7e890b91b4128c66868cbb165a364472881e70afa345c65f89ad1a1231fc6598f0120ba2d0a516cd0d19762cb46c88e511b622cf40f3857d1a2e32fc4d68d0918fe32cc7808c571f5236b45bc8b8516620e648558af315de342c5168a31146a31246508fd1215e0fa48248a051d0e2ea45d68ca918a62abc68a85a921620f4a85cc3e90b0a2ac42468a711a8e06dc633898d0d3e364472881e70afa345c65f89ad1a1231fc659904916f2271c7cf8e7119b2307c3a88f3b11c232a455c8c6b17b62f745ef9059197217bc75c4cb9931a318434f8eaf1c4a32e470f50b796f2271c2f98e710ea239ea85aca011f9d42ce5948a41189142c665e834ca15f36447288f0120ba2d0a856cab502262fc46a750ab8d16338a81cd0391c7142a65338e0ca14f08ac14d8fcca14b10ec1e68fcc9e7f2d946a44b2b9656309a7bccf791ed23eac6c44ea99922324c7548d391e7d428e54c8a9d17fa2be474b4feb8eae3faa72bca9b1a06421c72b4bc19be2234c71f4e459c8a2e745e08cb715ee17940108d869de728f47798ef8934b35cc3868ec100a604dc6f24db3970236ca70eccf71c39321e6188d91074e0c742918ef119ba24ec5e58e149a83127c6da8d4117693f762a68fdc9dd334ec7bc509996ca18cc1d38ccf185a2cb453f8a81150636b47d49099139a42842be8cd31b123524774509996ce42646c48cd30af93ea67d489a5190d30b64e98c2d197e345c2be8cd316ce3622850cc572136274c4e68d17165a32fc53f8ceca13f3ab469c89ab1c522ba479b509d941e32da779c4cd147628dc6878afb1de5426e68b8cbf1ea542666608fb6a0a329c417590970d3e38da67ecfdd14fa29ec7d48b309a2b16a48434d3d894a34f468a8f7ca12b2fc45578a7d14f605847d48d75166200342d48d03210d36ce1a28db31c5f3b2c0344c2b9ca236441d38ccf199630ac1d38ccf199639446c88c311c5e3bc484a81c90d2e3c6c1eb84b319f930ae71389851de212d4717c1e50a8e29ec3bf90971c5e0ebc46886ef1c2230bc28b8c2aa1270fa45578d75130e32940068ed506821a5c7ae8cb31ca236446ca8e5516ae425c77890951c4e303c4c28c912126414457c84b3086a2f5c6e7509783ca151c75b5095986231847488e511b220e9c7788cf70f8a337428b8cc8a1270fa41c383191d6e34a42338e9a99a3151c5b1c77f16c63342848cf8b165a32145a74b259056261c5928d749f2f1ccc3358f971cb5423e847870898bb29c4246864b18ba351a847c8e11136284481d508d97460cfc71f4e579536293c6818ed3178e3d6a843cbf1210d294e4af8a529c1329c424685850ee238dc62f8e0898932c9c266839919c6312472b8afd160228e467f508b92d2322c64f8d869a2713346894b99945a28c45cc5087a10e3d6a7e4ca9f15363f22844cf15210f0b2c7885085891a2fc43258d609e7f36ac5a480a51e7d420e66c8fcb873e3f2a840c5471a8e26f4708507f8b522f3c5388ab1091a16146a3898d002606dc6378c75192a2f6482c817500422b6a83ecba309da38fa83dc12d1e4941d613190751c6541e64e6905d18fe3dac6598ef718ad41de53882eb0b862d3283acd6b17e600346ba5073988e00746a95071891a2d32750cea100193e5e5738caca0cb41947b58f971d3d41968328e9ca0bb27340f3857d1a2e32fc4d68d0920b9))) (q (ReplayFast.packedGroup 6 0x24d4611848d1a8e1a7c4c6801318d231846378c271a66355c5e490ef1bda3c7c4ff8cdb0b52359a663cccb198e336c5fb85a918ea1a941a68c6f19f2318465e8d391d563ab475880131a8e19ac1e78d191c4a30a42e18c131b2a23245e490ef2086148c23989ea9c4b33745e58cc51c4a008c0a98bd713563e5c79b88e915d2306478c4cc7825a27fc5d38a209bdb3ac465e8c1b03aa3244323831914a632b44744f798c660e9c6678f7916592cae87b899d21da42446848e510c660e9c6678cd30afa428454089c721861b2c5958ded10ee2fdc6638aff0b522ab45998c9f18de340c48d89870f6632ec8618633074e333c4ce8cd30afa43b48488d0921ee2cac6f690a11502331c43b8ac715862fdc7cf8ffe9977332c7fb8f9f17062df466e8e0521de046c0fa8cbb140635546ed8c44984f040c12184c7184d331e31983a7199e3de45964deda1422a044e3812d0d9618cc1d38ccf1bda0e9c6678f789bdb2cb45618ac7169e345c66d8a011f3e37b47288cdd1846050c148884d1a663ffc41a8457173633a46638f25176a30e48544ded99963fdc65d8b7d21dd2cae728857d21422a048488d95138e032c3658633074e333c6098b2b10ee2fdc6f68ac3158a2b1c56485a9155a3c54352834d1a0633e46308c690f66321c5958aad17ee15f48508a8110ee16a478a834d19be1a946308b05158e2b145618c131ca242446ca89c7133623243658633074e308c69e8d331a322f2407a90ef1b9a280c6aa88ad2192410a643cccb049213cc7fb8dcb1f3e374c5be8c0b19ba280c8778d5508be22b468c9043190e377c6108e5b184e008c1e78cc49bdb18cc1d38ccf1ef22cb2864c29708e643246f68ef11862358a821cb0516ae28448218ce49657304c728857d21422a044e386cb0c660e9c6678b2b199e3de2595cb2d15862b145638ac9169e345c66d8a011f3e36e47168dd321de302c22f8c29049234646658d3302062cac41a50f7a1da18cc1d38ccf133a334c2be90a11502424468490c321ee29c466490c30c660e9c667899d19a643b48488d0921ee29c42be90a1150230bc55a82271ef22cb45828d17197e3ebc3b085a9194243a46654cc999922ad41138f7d160a345c65f8faf0ec216a46508e332196332a7bec633074e333c7bc8b2c999329c48508a81138e266c1068633074e333c6648ccf1ef133265968ac3158e2b245828b4f1a2e32fc66d8faf15621d845d68b7919423e7c7388ccb183e161424690710d3e26346368c610efa332457b8c311efa389c6078a52a1d312348744c2f982615f48508a812122083431983a7199e30bc6098a710afa271c4ce8f5d1eee356468b8ca11aaa336c6658ab10ec216142468d4718be299a617cb2d15862b145638b4f1a2e32fc66d8faf175a2de46508f9f1c7e2f046f88ccb181e3bc46188c2f2022332287bc9990afa42845409091138e08343658633074e333c6d090f70afa42844cc8da1150242444e3820d0d9618cc1d38ccf18263d5c5a78cb31a2e32fc7d78b79194242dc6658e7121de3f3c85a907d13fa280c66d8c9121e635527abc633074e333c7bc8b2ca1ef43dc5968b4f1966345c65f8faf16f2328485b8ccb1ce243bc7e7851b216a41f45018cdb192235542528f56a1ef333c7bc50f5825a280486750f38b5208fc59250f192d2227c74c50ef968633046764fff9846394466e8fff1a6543b66c88e5120ba26746848f94937b09246e94a6797522de410689ff1f7a30c48274c9b9f5236b2742cb7d140a271c5c2899909e6402477388e31e8e3a127aacab1044e16a45f88f549dbf1d845388ab10dba38cc0db8edf002633d45b58c63160a2bfc2468ddb0c5a326c5da8e6914ce16cc7034e118dba1e0c0638e11137a43727a2cbe51e89436675190d895072ea45bc8e531dde266c4ff90e71be238fc6188085181e3bcc5298c9b1ef92a0631983a7199e3de45968a81150643ae7d48b30a1d3351c865c01318c631bc64a8175219543065bc89c72181439e5d6889b1d82288284ece55159a4272872caf315de020a7a6caf315de0f4a744cba913fe3c8a745cb2716ae33bc6724d2d938e2e144cc8d2d1d163a247398f4d053a27ea7dfcfbf16ad3b3e5f88ecea1c731bc00990e18ec2351a86fcacd199943763b08e349d432adc3b08ea119d5430e86189d321ba39446c88b2d15fe2ca44e98b2d160a32247298a111a463bba86ed05d21853ffe7ff8456a1b713cc81f8ee700ad43660958a20a1af050c3c18bb4964b2fc48438c6f164936e65be89c91ef6374c4a88ea30ea236e27bdcb7d139207044c08f7aa18718cc1d38ccf1ef2430c7288d91165a2bfc5088b291ca236445968b051b2a394c6918eee9e7f3cfc4b950d5a18e04ac6dd50cd9402271c4cc86610d8225447a48ec1219a3a8c5c88dbaa19b3b044e38b85053a433476250d39b663372868c9c7132e38b46e980f513023cb47528e729ac724ec61750c9886622546f64d339ca233746678d33199527b628d8bb31406279c716851d13da43246b150cf975a2882861cdb1167a393c7d490c31b5943365c78a20a19700847344d519a06354464580211db53b3e6ba800d130e340c6a88c8b00423b3a69ecaad0b52417c64f8413069a1a94263906b004634f26cfc4f3138e28a46cf50c9824a0b947a489faa18f271c0078b811d45) (q (ReplayFast.packedGroup 6 0x27c44d28a3518aa3bca64bc4f3138e3a8c29f8c969b6f36d44c38b6b17e6153424f89c7028634dc6a08c4319ba30c45c1800f1b6d43665bc8a7f1ca236445968d95138e278431983a7199e43345d690e721a2304c43d90af21b22eb45bc8a7f1ca236445968633074e333c4ce8cd30afa43d484950d9999613cc86c509390be308c557816107d23d746598a3d147628dc53f909317ea2fa46158c90a15f3de47c3812d144138be5c08db79c5e36da553c9c7133a430c53d8a7d14fe28b46848f8b212232246c88a311f522cc4553844b215e2df463f8cb31e0229c455889cb1d16272c55390c3146226746848ab114e242bc63f8cb31e0229f453d8fa91662112c7c59091145a16142468d470d3e004c0db8cbd18de2dd453e8a7b1f522cc42258ab10b0a29c42468d47036e319c34f8cbd191229fc0b0811316de31ac8728b531d3a2e6c7048ec309662c1a761ca7f1ef242e47614b75995227fc62985a91e9a32540ba802115b53a2e6808e8b09e62ac45388b7d0896271c0b08ff71dce2dd42d78f7b1d113a2e65489ff18a6089c5958e9d1faa2ea465090c120122f8c2d78c331f7a2f046188cab1d1611bc17590809d17437c7454f7b98fe3d54629811302c22ac4538844b1f16322453f8bad1ef63b8417590511c6e32ac0db836d18ce389c6758985194d3b865938cef1ef1272e55390c3146226746848a71215e31fc6598f0114fa29ec7d48b31212236444e58aa7218628c44ce8d09156229c48578c7f19663c0453e8a7b1f522cc42258f8b212228b42c2848d1a8e1a7c00981b7197a31bc7708a7d14f63ea4598844b15621614538848d1a8e06dc633801319ea2634630869f1d5e2df47c58c892122271c53f816102263a846da8c6b194e3a745cd8e09132e420c7e5905116ea336465585af0f8a372a4cbca7f1ef242e45938cee9dc332a4770844b15621614538848d1a8e004c67a8b6b131a318434f8c2316fa281464489c7170a27845d38997093e07bc5b68a2f16e6435c31687211a2208ac80d8fd91d02121c5cc8f29206e110c6878efa9a2333bc7bc49979d5e2df464489c71d3a3f5453389971a22420c7e58ee719b21c847404d11974e355c6888a211b3240da770cc530b5232547a6817500422b6a4e5cd0113962ac4538844b02c23d546298ee11d11272e65489cb18a62cac7ea8e84939713cc5be89c7174e39d47608a209d13393c74e4ee1938e13cc5be8e751d822eb45104ec3964e33ba4cbcba716fa271c4cb89191ef63b0c7708ee31b3638fc5e08e8911ba272a6e5c9851c4d38265be89c71ef601f47718ee71be22f0460f8c311c1232aa761cec31e3d2f8e4e3822b123240226abd0df1aad2f6e0f78bdb17c63d827aac16102263d527bdc07d12323a027bcd0df19ca2d5a857c99d1a12412463f8cb29c9f1b7483a4b2b83de3e3a841c4f3001e420c7e84aa7a18629f453d8a311f522cc44ce8d0921223e2c5b28d4912e640ac4e38aa71656393c5be90b718fe3fdc7cf8e7119663f443a88f011cf63a7460983cd16e6050c8574e4f933a34248248c7f19652cae8618a31133a342453e8a7b1f522cc45b28d4912e640ac55384cd165631fc72790f71402280c7bc8c529c9f430c4ce8d09165631fc6598f0116ca35244b9902b154e2df453e8a7b14623ea459883e9212236447c58c89138e265c4f08a7f145a393c74e8db91ef627f45008a0318a632a45f881611b96058453e8a7b1f522cc42d483e91332129484a9087150e0d3465e8eb114a641ac65688e89b97340427990c120123a8c2bb85af12320c2c4a887d11b963cb485f836d195607946688b2716ae437c6778ce4a1ef127c4ce8d0918fe2df41f490911b22271c4cb89e11b72304c37083cd19522fcc69d8db502c22abc629800d130e3b545b590e521ee04ac18589510fa231a46da8987194a2dac0b08bf3093e3e2c644814321ae310c6a08a1117aa18b47df906f1442331c6a94c699a0209242798dc71e5a15e429f8dd09aaf28447df4cc7974a329a7bccd3b1951325e4cb830b0fa2325c7964b2b933a34248248c7f196543de4e390c71d4633642798bcb16e6385a86dc9c721b5289e5138dd09503394c77784b31652284469150ed97e22acc6ba8b63001a29946818f5a9c9f3c0482485f31d39430e8618f3f9e7e42646c88e511b622cf482e8dad1c9e3ea24dec9c713793b3e5598ecea18718cc1d38ccf133a334c2be89c71332430c32090ed212242846848a8121ee2cac6d086dd14e23de45a78cb31a2e2ac43b08cc71f1e38cc66d8013036e2dac6338d5721ee26648768633074e333c4ce8cd30afa42845408b2b1b421b7486190911a123de45a78d170ec229c45588cc71c6606dc633898d18c21a7c6348f8f19b632fc6598ac9158e2b145618d95184638446138d331dbe341c6aa89ff174e37b485390429bdb24d45e48f1f1bda43ba6abcccb1fee2e0c5c58b911a2632446ab89ff1aaa2fcc6ba8c431836303c49d8d97030a3bc26abc9c71fee2e440968a20998f18cc1d38ccf133a334c2be90ed214226645958da11502430c8488d0921ee3de45a78d170ec22ac45638ac314e21b7472882631aaa331c31983a7199e267466990ed212243dc2be90a113322cac6d082631aaa304c54090c31a123de45a78d170ec22ac46598ac9158e2b145618a710dba) (ReplayFast.packedGroup 6 0x29f453d8fa916623d7451e89d31b2a394c8488b651a9225cc4e38e2f17b6430c31983a7199e2674669857d154e39446c890a113322e546d08a71156229f453d8fa916620fa453f8b2d1a2e32fc7ae89d321222d946a48973145a16142468d47036e319c56d8cdb13fe349c5bc83e915621614538848d1a8e06dc633801319ea2634630869f1d5e32f45038a091b2236544e3899d199e27fc6aa8d5902c23c6c8728c411c9e36446ca8fcb1dd22a02727ce4f213a232473889811baa02846f5509d9ca63bbc51e8f511a45393e7bc8b5919dd349e6aa8efd02c2349a717cccb1c5e29c455883e90afa345c65f89d313fe35540b08e4f147a36446ca8e53138e40147a8909d1a463bba727ce4f1df938be66d8b2b1dfa40147a8909d1a463bba56dc3e915621614538848d1a8e004c637869f197a06dc2d48c951e9a05d40108ada97b7430c31983a7199e2674669857d154e39446c890a113322e546d08a71156229f453d8fa916620fa453f8b2d1a2e32fc7ae89d31b2a394c8488b651a9225cc4e38a2d17b6430c31983a7199e2674669857d154e39446c890a113322e546d08a71156229f453d8fa916620fa453f8b2d1a2e32fc50389d314162d946a48973138e38bc8618633074e333c4ce8cd30afa2a9c7288d91214226645ca8da114fa29ec7d48b3107d22ac42c28a71091a351c0098cf50d3e263453f8b2d1476312c68b8f5d212236545168ecb14fa29ec7d48b3107d22ac42c28a71091a351c0098cf50d3e3ac465e898d1476312c2be8d171eba304c2378a871516044c52990e51aaa2ea477c8a8319b616a4474906b19593b2e765907f16f206dc633869f197a2ac41f48f5d138e29fc0b08f5518d6439466d8bdd17be2e6c53381b7183e003c66e8cb90bde2c1a533ce751d82288283fcd5520fe051c4e38a67213a2a0a83fd07f19b53b2e5bc83e915621614538848d1a8e004c67a898d18c21a7c7578c630c660e9c667899d19a615f453f8e511b222cb468b8f5d140e282c8488d95138e2e144cc8ecb16f20fa4558858514e212346a381b718ce004c67a898d18c21a7c7578633074e333c4ce8cd30afa29fc7288d91165a345c7ae8d951eaa31ac66d8b9b21ce42bc7e58ee921253b2e6aa8bb317523be47e58cdd001e3e7c7658ee71cea39540348f471d8a391459b8cda9c5f3bf45b68c31109a33740078e2e97b7332c5ed8a3d1ca6271c8028f51213a348c7774bdb9dfa127c0f786dd16da2f6c5958e331862336c4c68013036e36cc5b58c6719ba36d45e58153023607d46aa8c431de22e9c5ec90591dde305c1f78f83134a23247794c179ef23e1c0968a209dd33e7c66e4a83938e299c5414ef99eba28dc77c90af19b541b60b08d2717e641b25cad0c30c660e9c667899d19a615f453f8aa71ca236445968d17197e28ec6258a7d14f642847d48b311eba28dc5068a0713a628248488b651a9225cc4e38999145a2e544fb89fd1402280c66d8d551dd23bf45bc8c1702c22fc453e8a7b1f522cc42d483e91b2236541d384a51a2a4254352834d18de304c543877f197a26ac83589871df223a461087711a323c744478c3b1de231046e189631be63bac1554c1799c2332a5cad0c314fe2a9c7288d91165a3d7431983a7199e2674669857d1a2e28b45b28d4912e629f453d90a11f522cc465f9091172a355460b8cdb155a16a45d983e913a6278451a8efd093e21dc5fb905f069a340c4d587b3184233fc8618a7f154e39446c88b2d1b2a394c5168b651a9225cc31983a7199e2674669857d21423d7468b8a7d14f63ea45988cbf21222e546aa8c1719b62ab42d483e913c2274c51a8efd20be0d3465e8f4d1dde340c3d9849f10ee1a945fb8a3b189628f451b89c71a623be472d86cb1ea2348a67fcccb049213cc67f8b831f8638546098c311dca26f2670c24909e63b2c35684ac99ff13cc12483e9093e16a443b8aad20be0d344d58c21138e41347658dd3074a304c6ef8c311a093be66ab8ccd188e2bdc2f28021196f3014783504d938e2e144cc904c946b2ecc4e38b8513322de451a904d8cc21b044a88f49209a3b1260bc9d31ca236446ca89c713c20e9c6678c17219a2e9c51a8efd21a22e0c5c08cdd1cb632dc6c88d951df2211486a4ef99ef23e1c0968a20996f332c6cf8c9d03ea32dc0968a20996f145c51e8a3b146e394c72a909d196e3bbc77c8acb15ee3d7c604806b19fe20d407f8ce11dae3c2c1188e3a993b3de47c3812d1939396e44784a91ba543465d390cd1ca236446ca89c713c2333c8688c13095242bc86a8ccb0492325c6e350d5893e050c86b87b302b633a47488c611f96435466e4a3596f216248684b9594fa29ec7d48b3107d218cc1d38ccf133a334c2be8a7f1ca236445968d17197e3d7450389d31416365472989c7170a27840b08aaf172a29f453d8fa9166218cc1d38ccf133a334c2be8a7f1ca236445968d171eba28f45068a091b2a394c4e38b7921b2336c51a8a7d14f63ea459885a9155e05841f4899913c2129468a9095069a33e46098a87197a396c868906b11d230843308d1918763a9c07a8dc2946b332c8028f51213a348c7774b959dfa127c69d854d17e636d466d800d130e433476a8b6b21ca3bbc6db8ccb049213cc6e38c97172a2e0c5c88b811886385c66e8a631862054c08d822f1de2))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc51a902b13422f6c63f8cb297b7412485b8b2719dd28d65168b5b1a1241e48344b2599262c92826cbb316f2271c5c28999140641344f68a34945b18cc1d38ccf145a2f6c5818d7d1b2a424459689d313ba3da47ae8973185a26746698d090afa394484d8d17197e33f487789d91b42112c5388059156243047c28633074e333c5ed8b031afa2cb47b48973185a26748488d09138e2c046ca8e531dde28f46918633074e333c5ed8b031afa2cb47b48973185a43044e9899d19a615f484d89dd13b236845388d171eba32fc67e90ef089642446848e511b2a2c045168585091a430c867869f131a004c5888cdb1d5e318467a8d5513fe2e9c8638cdd1f9642bc0a38a829a47332c8028f511a453e167c2849f0dba42ec5b690751c66336c6188d550d3e32f475b8467121e2c6468c88e9182a2e9c4ff8fbb182e3b0429a86071f05430631983a7199e2f6c5818d7d165a3da44b98c2d133a334c84890ef13a615f484d89dd13b236840898d551a2e32fc0f78f8508de304c7ae8ab114e233f42258d091b2a2c0451690c1199616142468d470d3e26340098cf51506426466d4a83975227fc54190aea1832de44e39005218239542d78b56a18729c42468e3893b32f6c8778b031afa2cb431983a7199e3da44b98c2d133a334c2be8d171eba01644ee89d3213632fc67e83e9212234244ec8d95145a430c82f90c317b643bc5818d7d165a18cc1d38ccf1ed225cc616899d19a615f468b8f5d00b227744e9909b197e33f41f490911a1239444e38a0713b2282c5578ecf19b6280486690d91f0a127c7c38d451b6e003458c8ccb1daa09244748dc714c6325c5c1906ca0bf35545018a351f0a127c82f849f140601641f48e51138e2d645808ccf219a434472d8b83170233746cf8ba721aa32726cfcccb1b3e327423381f51d6e0e047af505f99b616a4556905f069a32f475b8b1911d1430e5ed90ef160635f45968633074e333c7b48973185a2674669857d1a2e32fc4e38b011b2a394c77789d9212228b460990c317b62c0c6be8b2d13ba18cc1d38ccf1ed225cc61689d3133a334c2be909b1a2e32fc67e90ef1eba0fa48488d09138e28345038fdd1f0a2de486c8cdb1a2a282466589f719c1430e6aa8a03146a3e1442290c2a1b32f6c5818d7d165a18cc1d38ccf1ed225cc616899d19a615f468b90ef13ba274c84d8cbf19fa42446848a2d14024362767d0ef17b62c0c6be8b2d13ba18cc1d38ccf1ed225cc61689d3133a334c2be909b1a2e32fc67e90911a1239444e38b011b2a394c77787b71d9e2fc45598ccb1a9e09240068697130e340c5b58c8b187243c47798f85093e21dc6218bb5179630c48694ef389e6271c5bc90051d463bcc18583d51bc1430e5ac8a3d2186374c3658f511a4528268778a8b182618cc1d38ccf17b62c0c6be8b2d1ed225cc616899d19a615f468b8cbf13ba274c84d8cfd212234244e38b59140e28246ca8b01145a3f745f8877f15663e145bc90db1996354400690c31e3a3b1c6e950cf956a1d842d490cb1c6543be6be8633074e333c5ed8b03165a3da44b98c2d133a334c2be89d913a643ba863d0c70256433a7c4c8eb1f793d7e7af8cef1f113e1e5578d0c9d8f31043658ec71f0e024c6ea8f789afb2f6c6be8d911ca2079c6d88b3d0afa3ee45ed8d911ca228c44ce8d09133239cc6d08ab114e23b9c6548bb31e7e01646d88b3d1f522cc41f48f8b138e2e144f08d7d160630d45ed8d911ca228c44ce8d09133239cc6d08ab114e23b9c6548f3f00b236c459e8fa916620fa47c58c89138e266c4f08a4315f62c045818a2d16f22ea45f18b7918222ecc7c589ff18fe32cc8248fd5138e2e144cc8a111a5a28ac2e48e7c97c7428411385a921d2340480290c1099a16bc73c88e117c640245e085c91956311c6ab846f20a130d6832849f03de1b7485d8b6d1c66428434f89ff197a3adc61a8621121e2c646558d6d010623a44f88c151f7621740958ea51d4e431c6ce8f2b16e614740c68dc49f7336b47d48fb91a1226b468b8cbe9f7325546c58fb9139e2cec7234b57982611bc7de88eb16ad39ce6c88e51133a3b9c6548a0316ca35244b98b95209240bc6594ee797b636447288a31133a34245578db1167a3ea45988f3f07d23e2c4e3899b133227845168ee717b636447288a31133a34245578f3f00b236c459e8fa916620fa44e38a2d1ce62df487b8aaf00b239446d88b3d1f522cc41f48f8b1912271c57d90b70be613346dc8a0121422fc468a8d01201224642e48c471aae119c87650f7a0ca153469d8db51a8a42840068b1914023b5487b88e9099a298c7cf8ff716e63502739cd911ca22d946a48973209240bc6594ee79b4229c40898b111c661b742c290651a022de4279900521823b9c73985af1ef6277a588c113155e01641f4869f036e32f46338b5316222c3c8598eb6a1db1dfc8768a6116c52e561e68db8a14331fc6294d8599d62fa46c24f3f9e7e3644728905d133a34247ca50998b5243a2861c88f19de3de268acaad0b5212fc68a8bf1069a31bc65e898711d22c3c78e4bdb97b6430c7288d9121323da44b950c3a18629ec53e8bdb1b5a3ea45b28d4912e640ac6c48d0920cd2a9e5f28c4297b72f6c8618633074e333c4ce8cd30afa2a9c7288d91214226645ca8da114e229fc5968d17197e) (q (ReplayFast.packedGroup 6 0x377424481591cda33c423382a51c82386428b8c31205233626ebcf91164e33ba647cb03099a311c8398d5318fe28ac5db8cb320923f544e48b770b92323a6eecc631bb93db663780131bbb182c655ca7108de0bac71b4a9f946a29fc5968d911ca228b45ad8d8d14aa34247b58b03210a2bfc6548fd1156a322454f8bdf17d62fe45848cab119237745168a3516b629fc5968d911ca234248428fd11ed62c0c6c68c8914aa2bfc6548ab514e2428c54f8beb1612263460981471f260bac3058e369bbb29c48518475131a2a7454c8bfd15f22aac6ee846f05d6182c71b4ddd94222bec7c88f931bba0fbc4758f6d1bae30cc7a14eff9b1e3ef419f8b771dfe3b8a584cfd91ed62c0c6c58c4918fe08346508cb30d8641245bb8b08953f2ad453890a30dea1a9454c8a9d17fa2be47328aab1ed62c0c56a8a9b15a23c4461c8f3b195608346788af917fa2a7c54c8bff1cce2e0c5e685ef1e8608c47c981471f112a261f788eb1b1e26e46f24cab9f222c9c6774f3b9ed62c0c5d48fd91b16312463f820d0196328465986c320923f545bb8f3b1c7e07043a889b91ba12bfe55a8a7102262bfc5f88ad515b22a6c56885a11aea003434b89870682340c76b90a3194a3c447eb8f9b19e12bfe7ec8d8b1fa22bfc65086c3041a2fc453f8b2d15322b5456c8a9b153a2b4463f8cb320922ddc6538ba3067e3fac7138cd918620db46558a89195e42b400689871a063b5c5b88f1119e217f460188291b5132be0898ab914e229fc74d8fd7131a1a5c6578d7510fa2a4c71b4aff99123e445938cee95132fc456a8a9b15a2428c35286970dea3c44622859519e1421651a8a7f165a29546448d8d0c9628b45ad8d911ca234247ec8f6b1606362c55a8a9915362a74538908519522a244c6801318de42245ec8bdd17be2fac74b8aff0c9e01141068cb919b22dec7cf8b090d852bfe7c88b2719dd2c2663f8ca719663f548464a89891a29c48388a891a8d42165388113210928d65168c8916b628d46848e511b222cb4508901519de3e4251aca2d1dee31fc6594a559b1a28b47b58b5b15322b6454d8a9d14aa29fc5968d911ca234245818fa3175a28d40968b09195227fc5104b098c162ac45388ab902c22c24117887d197a32ba51aca2d19123e445938cee9613182c0b08113156e2ae453f8e370d3e26340db8cbd1d2e319c2c98b53161e2c2474d4a55945a32247c890791ca236445968a11202a33ba77bcf6b1dee315a83ccb5b1a1241e277bcef7139a41226c6ca2d1b1a28b452a8a4f16622d6c52c8a3516ba32fc3b1897315fe29fc5968d911ca234248158d8b13423f6436189b11cb626c451a8a2d16b62bfc53f8b2d1b2239446848d8b1fb21b0c52a8a4f166229645ae8cbf0ec625cc81589a119123e4454d8a9d17e6291c5168c891f221b2c5938cee948f291c4fe8a011f4605846da800d1a063b548448f110dd608bc7e88c391876302c2d182491ada21ac6e08b2719dd291e5168a7f165a2a6c54e89c302c236d4557800d1daa08bc60585a3148e371a72dcca91cb632247c886cb164e33ba72dcc7f1386280c72d8c1119123dac56c8a9b196641247da8c791c5a30a412489b31fa2360c0968bc91f7633647d1829117ee2ab44a09089164234fc75d8f929b1b278c6c98f9116b236326c1cf91164e33ba6e0c0cb0e7237443968dc0996b2e8465a49b1946a28b45ad8aff14fe2cb46c88e511a12362c7ec86c314aa293c5988a5916ba32fc3b18973205626844e189e11ed62c0c4d88a2d1ed62bfc5ad8a7f165a36447288d09160628d46c58fd90d8629545278b3114b22d7465f876312e640ac4d08c891b0640ec106903f13fa28047d18e5717e20954006903d0be62ddc8468ca71f922a1c675503d997e1d8c4b99049205e32ca81fca2d16b629fc5968d911ca234245ae8cbf0ec625cc81f85f3209240bc659503f825a270c54d8a9d1c5a40fc60589b31fa240f47d18ab3210e0584858503b964e33bc7c849b19952280c2c489b11b1619843608951142240ec4ef49b19c5a26c48479049205e32ca847cba916ee423c71f50b1a16208ba7ecc9cf20d13b8e65990489b073dac58189c31b163e44365895100ae360c2668c491dc6284463f8d0b196641244e785f316ee1b0c7ec908d1cfe33646538c33123217245f485a11f26311c3bf84b3180e3c5c34b8af91b9d2bfe5168c891f222d6c57f8d091ca236445968a11202a33ba57fd0911b22394483c4b5d945a2d742be8d16a0f341e48344cb58fb23c8a51aca2d146a39446c88b2d19123e44508901519dd28d651a8a2d191229545278b311ed62d6c52c8cb51a122cb47268cbf0ec625cc57f902b13422c0c5ca8a9b153a2d3c63f8f9f19b22f2c5f9854d138e32cc8248161155e36d45be800d130e3fdc76a8b6b16e631c41174b4f9f222c9c6774b959952280c5ca904918fe32ca743ca03138e2df41e68e8696073a7c6428e4a95ff28b45ad8d0920f241a2743ce871ce128d65bc8c11138e2e144cc8a2d19123e445ae857d14aa293c5988f6b14b22a6c31983a7199e28d47288d9121222cb45088a7f15fe2c0c5a78d0b1966345c5948cbf0d9608347fb8e710ec6332c7d589a1216e320477a851b216a27b47e7907d19b635544fe8b24946b28b46448f9114aa293c5988b5b14b234247268cbf0ec6) (ReplayFast.packedGroup 6 0x40b46098b4b196635cc65a8d531922324c6da82d9198539d67d584f31cea3a8c760830b144e3cc252dca010492270c365812d20f2296a611cac1208e2ee48078b41140209244e18c231e96284483d8a5113b6342c5c88a850a7e3fdc365812d1e6208144d98dc69583347456b8b20a0f3371c4d98f309ff740b45a28a5d1e063edc7248ffb1d3d40068168b4514ba3c0c7db8e49079a2d0252dd02d13ca3fdc52d4a8f85b2386c5488bb498ef12245f9902d18262b5c42f878318ee2a3a52dc9cf13a20812661c9871f2b32945b58f94957b40b45a28a5d1e063edc7248abc9f2b1e8c7ca4abd8dc22d02547ca8f1cd93e5670b8bd51f2a2d225dccbb915ae2c8468e4bb997722af45088cc3197e402c7c64cc3a08e2ee4661853f14b6409c80090791a1a29747818a11156e30a48168c13168a2b0455d8acf0196162c1758ccd153a33cc7078e9f186217ec7fe8bf3195e32646625001964e3e3255ec48d1ae1296e56b8b2099872ee46618d8d1696296c66d89ff174e2af41758bb894b7363452d82eb2001330e5dc8ad7197e330c7d18b211a393e8e4ff8ba7091a41ea54dcb4514ba3c0c54d8e9ea0f735c45088d0b0a7e41ec5424abd964631240968a2097732ee455e8fa3205a304c5a28a5d15ae3e345908a11201632fc7818d8d15363a7c59190a316be1e0c2098c63167e2ac46ae4b3f95522cfa52dcd79165a364472881e70afa345a5dccad716423472514ca2917712af656b8f8d16422c9c5ac8a111a3a409c8058cbf165a364472881e70afa29747818ab7208e04b47d1902d18262d2c6598b45167e06dc55e8c6714b63f446758e9f0a7e32447f78d7b0fb227d48028faa94b7319c5f98c6b1efd2cfe8168c13167e38d255ecfa3157a296c5698a5715762b3c34f8013036e3ad467a8ecd18ce05846de8d4d16a618fc7184b3f8c163dfa851cad71f1a2c845938d1d025a411c6b8853f214536368168b4514ba363276ecbfb1dba2cfa7d5cd0d20f208127cacc151e61405680a8f949cdf40547374f679ece3eaa6a4cd491df933366668d94a05f35248174ffda02a3ff266bd0150c66335c7f48eec9637405458d4f8d99de3e3272ed0151cb93ad680a8eb499872d946614b07a02a2c1a735d0151cd539b680a8e6c9d73405475c4e9ba02a3a6a72fd0151cbd2d9e6a48b669d2b405474a4d2fa02a34ba685cd0b1f192cb680a8b2c9aff40546bf5079968a29744e78f529a1b2d1452e89d11ea53fde4e38ff6a1472e9c4ff8f249f472b5c5908fa29b1b08ac7a94fa39f1a3e8c6c682f91a3a411c8138d71174e27fc29f8f25025a2c9c6774fa39b1a3e8c8168c1314e22dbc7bf4caf9f1a33bc8108b1e9f472b5c5908f8d197e284468e900b19dd27ce4f98a9da05a2d1452e807d1ea5363656b8d8d1642347254dd02d168a29744708f529b1b2b5c5908d8d1efe2d1452e8d8d1e063a7c508902d1f6e01f44708b231532409a823cb651696336c66190471efd2a667c68ab714e240b4609860b02c238dc67781b72082319c5a94d8d9f1a284465f900b19dd3e864c48fa0a10b22b4695501d8bca3c1a7f8cc091fe1422e5fc8c01211540567c68a11202a33ba5d8cbb110f6407253fc23f1e392ee65dc82bf06b22e1a818c12d206236ea848c9c71fee2e5c55f4f659eca37e26d6c9a11b59364e6048d9296b72de47384d69831231124f1c2d11add381e23e8c011e113e065fb8f1298e72e040078bbb103a31ca644c64b1e25297e71b8a5f16992b966d48ae51bf12afe0cc8abe9a572fd432a8c449fc32abc7f04da19b5e3682672cc571a3e32cc7804f959a5e338c2c7505d9ece3eac82e8d891a123e527c6c3990b1e283c6ca8f8d145a33945668cb099cb36547c68a2d19ca34aa6a4c9731ecf1d8c65f8f6716ca35226cacd951b2239446448f8b94263e047c5500fa01e28b24d6cdb1167a326a7b2cf0709f52aae5e88af71555269e4d389d11eca3d4a68fcd1f18fe345c6aa8cbf135a334a706ce0d10d2381a726ce4d14263422516ca2d13c635a45168b5b212229fc5968d911ca234248428d8d03de2a6454d8a9d14e23e8c5f98ab7157229c40f78a9915b22a7465790a30d2e36d2657ccaf1a1a0034555887d16dd3e8e6548fa3025a41e26c9cbcb17cd278e4f18d931f222d6467749c993922df47fb4a8f88ce386a6b4cb27145a32246778f909f473e8c55a8bf71ace1e9c6b48d610d4a340c547887d1d2e1ecc5f08c42a12328b45ad90911a1239446c88b2d1912284480a8cef1f2141e65d389ff1441424651690911b22394483c5085a10a3f445168a3516b629fc5968d911ca234247ec8f6b1606362c6c68a5516ba32fc3b1897319123e4457f8ca9153e375c5f58bf91422342c6478ca10d863bfc4708fd5205e32ca77fc20d1dfe0f5458e8f6320d1375e54f8a3514fe2cb46c88e51145a2d6c6c68a551a123dac581908515fe32a47e88ab516ba32fc3b189731912375c7b58b0314fe2b6454d90ab18923cec5848c7f041a30e46598f1120923f54352834d16ee3d8c74d8d391f7a290c4a98f9b07aa3dc26ebcdd715aa23847ea902f19652b561068a7f165a36447288a2d16b636346848aff19522ad46448ad515b22a6c5688f9314fe2cb46c88e5116ba32fc3b18973145a32247c88d5b209240bc6594f939f2611bc1758f6d1e22))) (q (ReplayFast.packedGroup 6 0x37da586c26316193f1656e8f4098cb123463250178a6e0a946b24a3b97de03dc6fd501594fa29ec5e14e9794da29a474b50dd941e3d9c5668a11202a437251bc4bf155e3c6a58dca4b149a39727b9cbab003a287a6d6c95514fa29ec6d64a4f9e02293c7b94f6794223d9c58d8d0b15e228dc51d8afd1602405a636c6791ece28446858af115fa2c045078c6d163543165cf81d52189361e0358d86a0df379c5118de2961b2adc6224e239bf22c347114a2d97f23f7a865cbf51fc138767488c611c393d6e6818f5a96a330442a68b50957b2af486550e9957a43a24d3cabd134d417655e905c9c9b2af47264ce5957a339268fcabd1a3d43c655e90f094632af45184d51957a354269dcabd1a7540be55e902e9fdb2af47f64d819b0228b2776ceed1459334e55e8cd29cd32af47344d4b957a352a74ccabd1d313b6e55e8eda9cb32af472c4cb1996228b25e1cabd17853a4e55e8e929a132af46844ca9957a32a26e7caf91b9d3d860b0877f1e352f9e63f8cb3194537fe6ff8be697db2fb47b04b2b94e22caa5eac4a5192932de57c85e5196d3d8618c8313093e2ac453881ef0dba3d847f14d138626344c5ea906e9ec33d8434f8bd51f89435e24f90d6984b2b6477b49e3810a278a7a0cbd11e81407657b8c0120393d0634b8c8d18a329cc53b8be694b32af47f686971b69361e57b8c091b0d29261e68f52934329f44d08b309c6b2df4115901a9f4f3c046518c571d3a42dc6d04aa98efe1edc78d4d078b861e0c17c80c7156e31946838aa914d21a5c4c38e9516d629d45da4c9b9e063a7c74e8b4719363e9a54ac9cf13aa3d4a554cab71552386454a8a97149238d2554c5650d8e35ac71c50dd9422342a71ccabd1fda16142258e3915524372527c46f1ded3e667cc8a2c9ecf2d645078b1aa04b36848128f67149e29644d08c50966b3e345908b591a5d3fd653d8cc199824092578caf114592d0e7c68a3916413d4e7a98b4319da2b6653e8a7b21d528e651c8a3315fa313a7e6cf5319363f32568ca2d15a22b645908ff49ee7315c6d04c9b94fa29ec64d4af199c63fd2636ca371476405a870c58521c13a3e7478c6d15e21df270fc835051a387a80acb1f1ee640527b0c1ef0dba3d826c2caaf047e36125b0c22715622d82715cbf7156a38aa82bcb3520ad2e265c48f409bff29dc6ff4af195e229bc6124b219642163a671cce30b1d363e4758d8e9fcf12247f34fe395623f8a624caaf18913e765588f9c9b272f446c94c5d956a31726a0c54d1a8141be5f6906e96db112c5b65075956e41d2838ca7120e12dbe0898b6e9a6f153469b4c6584c63192721c51b1c853d661c18f589ad32adc6b44fdf955a3f7a7d8cbad144131d655a8c74a123185c8484e039566380a843cab3210d3d6e5598f5a9def3bdc7d84f0f9b5e3c3a68ec617157d402e3708e7a9ff33fe470a5025a04a315a5a4ca7514ee2d2256bcad72092345c66d4ad7939a345c66d8d42945b2af45164ff3955a2fac7f94fe7901e3f9c7094abd957a2b5c590900b1a3a32fc4f29027159e27cc5968f7e959f2b5c590900b197e2b3c6668f7f157a2c8c56b8b211a3a27948138a11153137a62068de893cb402c65f8ad716422c8c55e8a7113ca2ad48168c1315a62b3c54d8d8d17ee1e9c6668d5f20ee406434f80131efe3b34678801316d6318c56b82d9184608c47a24b23957a2b5c1758b21201634745918cbf1b1a27cc8138b2d1efd2af655e8cbf2017284456b8b211f1a34748054abd95ae2b3c55e8a8f20022b5c6c889e51ff62ab47a58db5001a261c1a08c671a42340c76b8b6b1fae216c63b8f8115ae414c5908d1ca0a73fec7a58db518ce0d047eb902d1826058442d905314ba34844f28aad18ee261c5b58f031c922d046b88fa517720ac452e8b451f6e032c4e48c231f5630c40fa886b1bbe22ec7fe4bb9964e3e326c8d02716423472547cb2119993f5e56b84b307ae3f5a7a2c2a51fad2cb659689e4984712244f28bf7205a304c56b8e1b1846119c548837910fa39b47a28e169f0327948168c1315a62b3c7c08a8f19e12cb655687a718913f8e5388fe298930584538860b20e927ce5a28a5d13e53e565d58f20a08f25047c04d5f93ca40b4609900115362ad45388e2b0f4e357a4f2cf8d13ca34748238a111f2a31247ca8c3913ca34745ac8b2d1b2239440f3857d177228448058cbf2002409c55e8b2320823fec5608d710f062fcc823900f16823d2c593812d140240b46098b4b19663b747fe8f9f1f5632d464887a30b4240cc78b4c4983c22c7a7cac9e51a3a2d645968d911ca2079c2be8bb91422402c65f9001204e411c8078b411e963fec593812d14022b046b88b4b19663c945d78ba11f2a32424f2cad716413e562d08bf3205a304c58f90210c5a3e544c38f169f2b2fb47ca4c23a05a304c56b84891c32384c23384351cd940ce4c38b6b16e240cc70b4ac197722d1452e8ac1201e411c5a08c23197e3edc4f28c490a7e296a4f2d02d177229745a28c23197e3edc4f28ac1208e403c5a08a010492270c29f8e751582411c5dc900f16823d2c52e8b45184632fc7db853f14b6133455e8b231af22cb46c88e5103ce15f48009027140a3fec6868a010492270c4f78d7310ba04ac6cd8ec900ae0e946e389b51e92374414e8d9c9ae72844685853f17e6) (q (ReplayFast.packedGroup 6 0x2a5c02c8a7115621d847198d6b0aca306c5d38f8f16da42844ff8f21135e2c1c62082eb05b2390421a8d0a960f3bb45838a41168631da654cfd518fe32ca78fcf1f183a27fc8508b6117f23e346548ce7163e01648254b07836e2c1c5668f989f8f2c9c5688c2314622f9c7268db1133a34245d38fc7154a3e2c6098ab10ec22e144e38b6f214227c45d989ff1d060a745ad90650dba38cc34f8a2b194e2c847c68ce715f6312c82e8531065a2db424f89af1aee3adc776802f20712dbe6098aa51f1e2dbc8324f8b964e2b445f38e4d146236c44ce8d09174e3f1c4f889c7194e2bcc552876115623e2c4cc89ff214216a411390e91a022b445188be71c9a2674684905d164e11bc5908eed1c6a41a2680ce331f1e2d8434f801320ca2f745ef8cbd18de2de46508aa1192a34045718c3315c2352a619cad1164e2c8469783a718fe32cc6518e7b179230cc65c8cdc93332a3c59389c7170a266c4cc8bb31d062ce47948f1f148a238c0ea8a3f1fb639da654cad120b9329e5688a3117ce39346d8899d1a122e9c7e38af3154a1d845588ca7063232a46da8bed20ca3ec48508beb21d2298c1a68cf921c634e465e8eb10cd62a846718387213e38a404c863b1f2d338e568905c9f63308c7d84bed95a239346d88a3117da41726dacc231c9a28c45f38db1133a34246548ca70ec22ac4719801318de36d45688e4d1b62338c5184db5a0ca298c8508fb193fe3ec2531cbeb18e9338e5f6905c96df2b444708ca318fe32ca5d3cb9f174e329a7e3cfc7146239346d88761133a34245908eed16de0bac6714b6f98462f9c7268db1133a342460a85a9214227fc7914aa797be2a9a671cab1181a08bc5388cbd0d3e321454d4c77988e31dc67150678dba3f52590cb211602419a654cc23044e1b74850906513fe3ec27e3cbe71c9a26746848b2715a238d463f8cb319452e9e5588ba9174e4194850906103de3f1a4d7ca8f135d2f9e726899d17ce32a283ac6dd20e941ae7588a5320d632b25f3cb27146239346d88761133a34245588f8b138e2f9c089816116de1234335858b079e298c5938161138e2ac434f81b7197a319c8728db518d641945ee8bdf16b632e44d18a5d074d298e7f186dd14c629848328b5b06b21d4476c8b2720262bf44d68c7f1d7a3b8a76ccb53001a0d0476a8ed91d6e43945508b19195a2b2c8294b6f964e05840898a710ec22ac471b8b6f0d3e06dc5889065197a319c8728f1b1d7226b475e906897cf2b4482e50679f1a2d0c6258ce6a0272c9c6208f8d1422404c62749ad89662c847764a3195a239345188da1135a419c4ce8d0917cd414e5908cb0935b2b446098e4d146236844ce8d09135a32a41e68ca318fe32ca4d6cad11c9a26746848db1135a414c5688e4d146226746848db1135a31fc4df8cb302c242d46a149bf9d9a2c9c5f98aaf1aea003476a8da1140226fc5c28d71171e2e445d08e71194e260414e83191b8e3a0c60590bc9ae3308c6dd8da0a0a7428469d905ca0cf2c9c4df8b7d1cf61d4473849ad95a22c9c726899d1a1231fc6598fa69c9b393465f89ad15a23c0c8338e491b123422811ca0f19612c7658f8b1d163e29048299022963b2c7457e8ce296833fec2fd83831add3dce7fd8bb71ee53d9e5668f6694bb2c846974bb199e22de45d8500b964e26fc48c8b7d20152b3e54784a9159d42d67668b27138e368485a9030a0a72c046714f8193922c9a554caaf15512a864748aa10bf131de7eb8ce6977f36441338bbe9faf2bec6254cc195a233026d5c7671b553b5e5ff8dfa9e9729c43b082eb1a8d3fee1a78b269b230a14593500181962c9a547c935164d3d163208b26984704b45934cf1841a2c9a766c6cb164f2c9c7c64e1594e629d470a50e1891a438280cc2d913c9357e7018a8b1e3936360c7895f11d12a6e5688f01184a293c62b8a5f1b41438653890e095a70fa40b088e897ab16a45ea4c2595a230927b3ca0f1ecd27ce681800d0d4a2ffc4f9823f1bfd40b65688ab517f2208463d8f1314d63a4c3524a99974e27fc5104b238e0a351a702c6870a7e3cca843cd03210d431650190c4a0b72e044df905a9b0b0c646c24b0d97e62c324f4c8451a0936c65688db0a0df0e0c1a780cb11762eec220906e94932b445d58a03159e27a45244bc3978629cc7024bc395a235ac5e18ccd94d229ac7194d0ba046412c6854c4995a2296436e8c489ec300347b08e5c988f2bf45808c4b188d3dfe7768d81159a338a657c2fd1b9d40e65388f8d189e2c7c57e8bff15f22c8477682eb046240e2839ccd30af92bee57d8c4e9a1741cc6854a11942232ba7b7ca111edd408e8118d0a9da32844768502194224082820ca112081313e5088c4e963b2c746854c47988e342a51fca11147d339e5088ce6963f284458f4ebd80fa3af2596cbff15f210d47a149f38b2a2abc78e4a7f97d229fa567cbab14063ca2875c5c920272edc8094e23a1962fd44c38b711c452cf62468d609a1728446854a6d94da29ac1174db19b622cf451890eaa04f327c2098e0a9c4301ac7835061a0c2340c58d4cf7940236824f4c9e91e51320e5fd811b1bf127a64f48f209663320c5984e1d98c23a4470e8cf7093238824f2ce15021e385a622cf1d15163112612cf0118ae309253fcaaf14fd316611f8c5894df2acc7018f130c96) (ReplayFast.packedGroup 6 0x22b47b18fae95533c046c48cd30afa345c65f8aa91f4e304c4568f631f5d3e9e8208a3319ce28dc6254aa9a08228cc6738aa91895328e4ce90731e05315e5578bf111224222780cf011a2e15f45098cd3199e43141d34f019c9232fc7815073a0e632fa534ccc11b4131365358a6918992d4670a8e5e99f725048238cfb1c19409e8138f1293e7416476d4e6f957227cc7374a7b99663096612895514f62d447808c571b42402c6515073a0e6345a53dca7b1f4e312477b4b519dee30944aa8a7b1f4e2d445f9849f20923e047cf90b71ece2cd285bc3a7199e42dc66e8a311796050c70b87b302b633a47488c611f962c847764fa7984a25547d390491e023a7475e8b211dda3e3477b8a7b02262adc60681611e352a6e8208f8c9e373c0462b8da114f641041758f1b18b62a6a53dca7b199e0e9c7ae8b211a5d387e60488d51c3d29ee53d8b211e0227a47e18e9d157a3c0453d8b2113d23f0c6298e9c957b2af45184fc39dda3c0462b8c2512aa2cac6d0900b209127a653d8c251eba2c8469783a71e02315c4aa89e914623bdc7e189e9157a28c27e1ce9d1656127c4228da11f8639445e58cdc93d329ec7808c251dee314c74e878313d1314e6128a7b18ba25546088fa6957b3094650895498bb1d842d48a7118ba2f6411385a9155a43845e7898d20b22af285bcf811f3e28c44268cdc96572ab4595906094f730944aa9049138a2df453d90b718a642dc6188a7b184a25548248b7d1e02335c612895520922df485b8c2512aa3d747fb8f9f1462213466e83a7164234ba66bce9d175a37c403e8b211dd9314e6298d1f1ce2335c61289551c6a412266bccd7074e3e7c3a88cdd1cf63f547768cd71862213408d815314622c744cf8f73070602c463b81711add42de6128955209242dc7c08a30a16f3bdc85b8a7b184a1614225895520922df44e28f011ce21d4473d8c132186004c5b58da31d3a3af45908eeca16f29ec8248c2512aa3c0462b8da120162c847764a7b984a255477b904916fa3c0462b8a4d149629ec7fb8a31216e392c7248c2512aa3bdc8248b7d1b12334c7438d5521423fdc5188a7b138a3c0462b8143108a1e0c86b87b302b635ac6748e9118c238e47e58da116623e7c738904f19ba307c82e83a71c1631b486e50b79d3a42dc6d08a4f1f3e112c2c28a71218635fc34f898d1d5e31847e58cdd074e3d9c59a4e879dee412453d8c2512aa3c0462b8e871b42293c78689c914613c365388c25089641245268a4b1eba16148618d7f0d3e26340098eaf18c22dac7e590d71faa2f2466e83a7164234ba743cc2512aa3a1c8244a7b984a255442f8f8114612cc65018a011a3e314a783cb211f1a3bb458f8e8d189d346e5bc8bad1c4d41765d78bab20b937ee3df84fb1bf237ec3ac8d1a995f32bc7834a7da04a29f453d8b309c47316c7ce4ae598061adc5724d2b98022f4455b81891a560034681869717ea2ae44b487a71fe6388c6ff86b71e1936465de8abe9ff730047a050c59ece2cd24fcc9f9170d2a6e7808c571b4229c454d4f619a2e32fa711c5fd1c453d6e2d48aad149a292c8208f5b1ec13f064aa88771ce22de45be8fc0937734847014f3397fa2f3c5fc8bff1bfd294e2528a529cbb39745698e929847308c4dd8f329533308c54c4e0598463812547ca8f2189394682d8b26a0df41bc5934a49951e2922527cad1149d3e565478f94a02b2b4480a4f2598463c92875d0eb164d3af675e8b2695af2b4456b4d0795a2341a7facad11fe93e9e5938ad11f4d38e65688e3894b32b4452c499f933e394268ecd1d164d2a565688a9493c73fec4f14f5395a23d4a651cad119453f365688fcc9c6b38d45934c9b95a2326a5adcb5b164d31ce6c88c72a12342445934a2994522c9a7d0cfa1164d27264e48b26957b2b4455e4de99b2237a2801cad1200540c68188b26957f2afc5934e879d0e2c9a800ccf120022a22878cad121e13fde7fb8b26a11b33c48464d5195a23542852cad121493ebe5688faea16f42dc593504fa09e2c9a5b4cb69164d32866508b269fd733c47f54fed95a23fb2746ce8d164d406e80d8b2697932f245934fef98463fba69accf11a69390e7218b26a00f401c5934f639ec62c9a7accffb1eb139c67388b269f3f3e7c5934b87970e2c9a73dce7b164d337666e8e509cd32b447344e9995a23a6276dcad11db539665688e589a3334647284a31999628c2749cad11d2533b65688cec9e032b447804f0395a23c0a766cad11f6d3f065688fc09b4f3fec6d34e839d062c9a4f3cecd13cd28866118a209b77308c6dd4a1f9ff6287a6d2cffb1b493d167a28b2e9c7f33c471f4ba798463cca798cc231e613cbe6118f2e983b2a3c60e4f29951e3ca2793ca8f1e4d34266118f249e47308c7914e2799e2389a66acf4519a935be7fd8d6e9c033fec7004dfd9e8a37f2692cd911a4937c66788df09bdf33c46f74de79ff6379a6f2d0011bc9378e8008de29bc340046f04dd39d9a374a6e8d0011ba137267668dc89b8f3b346e34db197be3c1a726cb27175e41ba5f3c679203941766aa90a09f8f3a1c5934e519ca228c65188ad11f8e2a2c82e4a31951e28c45388fc718362f9c7268db1133a34245d38f1f1c9a26746848db117ce28c46548c8520cd32a65688a311c9a3f1c5f38db1133a342482e8ca9151e)))) (q (q (ReplayFast.packedGroup 6 0x37dc60d8477165a35947358c3d1352324465f81d71e8a0cfc74e4d3597ce34d267dc821179e2fd455c90470c5a25043528d0319f233ec3d9800d16a2421474b8aed15ee2be45788af915ee2bb44a081b7189a292c227830f11423a6474d845d02ea2b9c5759047069a32f45aa84bf0cc637d479e8bb495e31a9482388211f322bc46278e8d163d275e68b8cbe966b2cd44eb89cc9603339c5808a391895402e5a38e9f201636825ebc69717ce35224ebca1113ae058481849d793ae292c5268e951872283c50b8d351a91275e58f8f8c99ef300c6415031942240c45fa8b1f1f192ffe6fc8d6517fe300474d85371db540c6667853f1462283c5578f1d0d2e35245f38b1f1f1935265908cb0939b28444e64b35966a28446a44b35966a28448184d49999e3c046c48cd30afa352468b8cbe9a93333c557895520ea2c6c4e08d6b18ce43845868a31139332847d75075999e29c43b08aaf12aa05845a99075001a35ac8708a31194227246a45031999e3c046c48cd30afa40c468b8cbe9e4b3fdc4e48b911d9a33dc7925031999e29ec7808aaf12aa3624669857d206228c478189d702c20fa450b8aaf1e3a003434b8ed521ca3b6c5f38b1f1f19275e4e0902518ce36ec78e8ba119253c0e6678a7b1e023c0c6c48cd30afa2e6c5f48bf31b76368474f8c91065a3fba818c9c709e627248188ad99d9a3682676caed1db5357e0068b1b17e22acc6af4b35942227366678aaf12aa3c046c48cd30afa27346128ccf1e023624669857d1a2e336a4e6cbf10b52273458d90031a06418c8448b351461273666785a917e22abc4aa8f011b12334c2be81611a763c740068d031a2e422465f8a311e062cd665089c9168d3d9633c8f6493ab333c4ea4daf9b5e333e6678f67874e3d9c59a4b5382c22d4a69acc011bf71a5c5fa8a7f219637ea5c6c43b1719274667c89c0971b0f347a949a78a363d4a4e7c1d518393f367f686971889266e5c58dfc98a33a5c6288e949b9f30146e74a13a08e2f5474e4a9591c23d4a64dca95193534965bd8d249e8730147a14f6598022bdc2f284771ec929f62f2802115ee2fe480e908b0d4a3c4c3258a7c98ff31fc53d49a993523d9c1d38ccf1426334a4d4c57d1a2d27564ea857d1352334a4eac9d51a2e32fa4eac9d51336273c7e64daf9b5e2b444d34d6185d6358266ac4091c022e3466a4a959d7a3f32710cc091c4139267818e4912aa2a544e890571d7a3f340708d349d3b3c0c5a38e9f1d3a273456c8cec93a327444eb8fcc9b571e7c6f1cde50856378a5f7c66f14762fbc3318bd71b55358653882271ac1287e5dd8441143d408653d8c2520423c046c48cd30afa345c6a88cdb202a0fa476a8a3319ce312c25f8aaf15522c0452089c5151a2a4458c8b17146e1a5c6c28c91174236345508edb182a2e9c61c901d1e0d27168108a3319ce312c554901512aa27145be8e71183e0fa476a84bf155e2c0452085c91cf636346098edb146e2bdc4c3834116e23adc5328ad3162a3c1c5fa8c011c0e36a2810cc41204243ac58f4d51a02a28cc6738c4b155e2c045f88d51146240544e48954955328cc6738c4b155200346338fa70f6e1dfc233901520820fa47ad8a611cc54106554800d1f4e28cc6738c4b18ce41045578a7b184a3c046c48cd30afa345c66d901508ce1dfc3db885b1ad632fc7818d4507d2398c607838714c232445d089551e96386c6188d1b1d3e36ec6d04fa794f63c046c48cd30afa345c65f8fa719822aa44c38b6b001a35ac63390411466339c6258b0115722abc56f8a5f17e6341c51890c517e62abc0068d03157241847158fc518ad431656b90c5074e385c4c38b6b0d2e32345398a7514ee27946c98c3119ba2dfc6f44c8d98ce270457b8c8c9c2f3b6c70b8c9117420bac5388e37139229ac7878e5f0fb229cc53a8ba720321c3458f4a5f9e023624669857d1a2e32fc7d78adf155e3e9c6608aa9130e2dc434b8c61001a3b4c6b58c671466339c6258b0114be29ec5bb8aaf1552003468190411466339c6258ab91e023624669857d17e231d462b8fc51e2631643258d2b192228c458f8ba319420f547138f0e94bf2b5c5388a5f175a29c46b58b011f3a2eb46508e051e1d3e7651880c715ee17947ce8e8f0a2e2cd41d38cdd1f3e3c3c3438ba71872078480e8b1e94bf0bac52f8b4d1c6e3b6c5e28a6b1cbe29e45de85b3202d2ef65198ce718962c0458f8a2b166a2c841d38cb1177a0afc5c38fa1183e3afc66e49c19496270256ecbd118ce1a5c56e8fc51d2e27065268e5e9c2f12fc5578be91c2d405e23b90169c4f0cfc7134adf9e023624669857d1a2e32fc8128adf14563c046c48cd30afa345c65f8a3319ce312c25f8aaf1f4e2aa48208ab917e627045f28c56938329ec7808d8919a615f468b8cbf204a2704633885b001a3b545808a0515ae27bc5008e8313e23c8c5028a01138227bc74189f1155605241c98a211c262ebc16c8b1e9e473b6c0c78e1719222e843758c151e452b7e7d785f31ec53f1656f8fc498af00346818a3319ce312c5808edb18ae3f7c5188c391b222c846584e17930e32940068ed518ce063c3378b551692397a5f2ca7b001a340c8318bf3155e261c5b58ab915ee3fec7a08c8d163e2e745f28adf14ea31648238e17192228c4618838308122e946f34fa79826) (q (ReplayFast.packedGroup 6 0x341276bced71d3534166828ab12099341658f8f8ca09b41346828c3912aa29345258a11206a3ecc3528d031d2a1ecc3518be710ee127c67b8bfb1ece29ec5c08ad0a09b2c7c7c64d059a0a2ac458f8f8c9a0b34144aa8a4d149628448268fc7155a16a443b90630d4a0d346818e95197a1ecc35183e9093e3d345fd90f115ae33dc7b38fa11ca236846728b8116cd2ac65388ab10ec229345258aa717f216a47d6822716c21a941a68c9f18de3a5465e8013150e2a2c7a68d4713562a8443e83cf15ce422c7344aa79e02362466d857d1a2e30927c0cca11f022d1a682cb1f1f192e064aa90631a061a8c67b8f67170221dc3d9849f17f62b5c27986a51c6a2f246098d05154e30c416c8bbf1efe36046278af7195d3f1e7808d8919b615f468b8c24a09b40d45f3c5a912aa3c046c48cdb0afa345c53d8be7197e0fa4812904d1f5d2f9e53d8ca317ce2b5c6508b471d3e3f1c6d04be797f22ab484486a5069a2f9c65e8f4d142e3a6281acf011b12336c2be8d1718492fee5fd862d104240d2632ca7118c928465088b1f1f1928465088aaf17ea28b459a8f01172230e4510899b1432286c30b8ad71786275c80f800d0d2e261c5b88b211f1a2c045ff8c310aaa11dc7b38eed08e6349280fd01f1e3a304c60d8b5b20ae2eb4865499b966a28b45c8899b166a28b45c88c391a6a35224cdc53f15ad2eb65d687d9211a0cfc4cd4b5b938e2d6a510ca2d1e02362466d857d166a2fd45578fcd19822e446c48cdb0afa28845d08c93206128866d08a0114412e467808bf517222f5c50a909117ae28545c88f011b12336c2be8aaf1786275c5d68ba71a1230547d08a7113ea3d9c2aa8b5b20ae1f645fa8aaf1f9a2ae46498d291e3a16cc1a089f317a63aa2848cad72122415c5c9909120ae2eb468e8fef18462e5c50e89b71c7e37445388c131852076480f8e231a312e4e4eb8b0d04c61a5c4c38c6716d62dc442d8d1d1f4206645c98b9d1ece308c08d8bcb1ba236a44f28c2907de3e6470e86751c312d6e1ac8b5a97af2f5c56b8f0117222fd45578ab91ff62eb46508e0520ad3fee4eb8b0d1ff62c846584bd79e022e445578bc313ae2eb47808d8919b615f45eb8a7f19220cb45d34d35959634d25e1cbf5161a098c17c862d001a261c5b58bc297233c046c48cdb0afa2fd45578fcd198236845008d0917223cc45b48f011b12336c2be8bf5155e3f346608da1140234245d689d717423cc460a8ab90c5a324c6948f1d15ba16cc0068edb1daa2bcc57786ea96d32b5c4e18b690492415c4d98dc69a532abc5fa8c9319223c740068697130e3b546528b7116922ffc7498a6b1a51392665088eb1c9127564ea8a7c9947333c6514b67999e2d9c7668d8920e52b466678ad1164e2674669857d1a2e32fc8248fb719663684817905b199533966678ad119c929ee6678d1f14f53aa67548a7a9fa727547e94f4f9b5e3d3a7b3cf6719b9336e6678cd2984b336c6124d199ece346256bcccf1461415e6d789d520ad32466488a7a9cf336bc4ea8e789927324c53d4d8f999e30946c48cd30afa345c66d4a2d945a363c59a8a11199e2fd45578f011b12334c2be8fcd15ae283c6fd4a2d963e3e324d3cccf14f63624669857d192242342f989a69bf730e46fd8b21196137ee5e78bf5155e3f3455c8c0115ee31443528a2d1bf5363e5088b351b1e333c4ea8daf155e3c046c48cd30afa2fd47e68ad719f628548018821113e28c44dd8e031e3a304c8658abf161a35a44eb8f9911d633c45bc869b1be239c45c989f8957f333c4ea8daf1e023624669857d1982368455f8199138609245cb8e7120ae37244da8dd0a007333c4ea8daf14f62abc5fa8c5919f63c046c48cd30afa2ae48018f6719f628545578bf51f9a2ae46768fa119b9400e518900314e241647018f1d161a304c4eb8ca1157e415c5cb89b8a007333c7b389d51b5e2f3c7808d8919a615f45fa8fcd2006330455c8da11f422afc0cc82491aca33745c98b97173a415c6418de113ad363e58f8f8c99e3415c19f8cf11b1d432e6678a7b1b12334c2be8c92937728540068edb16023e324dcd08d192537866e88de1137230c471f8df9182626ec0034ced979e300c2aa8df90d4613ec6818c51145a33b267dcf0119f6432c4b48b211961432e66789d51b5e29c45e78aaf17ea3f3455c90591c06432c5868d69182640b451889d71942415c8008d811596300457b8c511bf533ee67d8969164232c267dcccf13aa36bc7b38cfb14623c046c48cd30afa2abc5fa8fcd198236845e79003157231641248d6520ae37946678f67146209245e78d031da63c4c5e38c8319ba22ec3cf8dd09bcb00343518e03182637244da8de51ba230c445d8df693e700344f9869693af333c6c48cd30afa275c74e502d94e22f3c5fa8aaf0c963c4c8168a731cdd41665e7800d0d2e3fec6819059145a3b6a6fbcdf9180633726b2cf671ca232847c08cdd19062d1a7fdcaf71ff5320e6018bcb190637fc27d4cfb999e27546d78a7b155e2fd47e68f011b12334c2be882118b233ec6b288211bee340c5168f67179e2abc5fa8fcd15723e7c66e8ff118063b6c6fd8aed18a137de7b38aaf17ea3f3467d882101f200343518e031bee11dc6fc8c03200e33726b2d0571aca20846818a2d1a6a35226b2c0f9001a1a8c70190cb1e3a) (ReplayFast.packedGroup 6 0x28ac5b38e791b423d3c50189fa95b3341471a8acf15b129266828f011b12336c2be8a491a2e32fa803ca0f200d3f5e54d8b211dd9339e7eb8ce6a00f3c048038c2514f6357c68189ce984b3c046c48cdb0afa345c61250079b1e3c046c48cdb18fe35548038b411e02362466d857d1a2e32fc5f88aaf142632245908cb096832d0456b50079e02362466d8c7f1aaa401c56b8a23199a36ac4eb4a2394463c046c48cdb18fe35548038ad70afa345c65f8bf115722abc6828c5919222e947e68fc51f1a2c847018fe119ce36ac62589d7115a3d647764fcd979e2fc47e68aaf1e26316456689a115ae2fc455c8bcf1e022f1c7358d051fe241bc7b34e6b801a380c7f088231cd630147338a7717112f1e57b89d7178e2dec57a891094472c846584b419a0a310454d8b211dda17ec1c18b411446378a644c64b091a29c456580210bca32248069027069a31bc3e58ead0026411479a4a13942626845578d05187e008454d8b211dda411c3528cb71e0d284e5908cb0a08f223c682904714262ec40428e4319353d6644c8f589f9b2b345578fcd15723a6a803d0070c962acc5908cb0a00f3c046c48cdb0afa345c65f89a1200e421c5578bf11f9a2ae47808acd15ee00842f28ab31282275c5bd8f6718123fc47108f411e0a03e47f08eb91e861a9421a8a6ea00f2c846584b7b96f6401c4d3905695672abc5f88fcd15722f3c56680211e263a6e74d86a49abf357c58d800d17e22acc4aa8a4d1496328c4e786a5069a16a469d816107d232f472e8f811aea2c3c56b8a87094a41aa4e7c9551946273a644c02119112bd67108f66999b2fc45598b0d04c61e9c006898718ce35ac5b58ccc9b5734141c18f0119420f546d590569d37340c0068fe11d362bd46028c5098b32ae45f88ab314fe3f1462c508794fe092c843800ca01b1794010848d0c9640324e7cbf1139d34167808d051b12336c5088c7f15323552682cf01142234145478d8f171a2c7c6c48cdb156a2f3c63f8d5517f229c471586a5069a340c64f8c6f1a7232f43d982d500262ea44eb87a720ee33e41258ed116263a4c53a8a771c2a218460c4e939d2629ac6a3887d1bb22ff474b4cf9956a2fe46c48cdb18fe355471586a5193e0d3469c8cbd18822ea44eb87a719f2304c637801320ee340c16a87b30afa345c65f8bcf19222e7c5e48c1d1ece306c601811b179637fc70a8f3315463a4c5358083161e376258fcb1f1f192e367808d8919b628445478c7f1aaa363c6828c411342271c5018d8919b615f468b8cbf171a279c7948f2715ae2e6c5cf8c1b19222ab412590890d4a3eb41a64ba997f2362466d857d1a2e32fc6208ba9152a307460d8a6d1752362466d857d1a2e32fc54a8c1d049622446488bc903aa14c47b38f531ec6311c8788d871d3129b65368e9314e62d247998c9103aa3d4c7b18c4f1f1938ae715896917dd3eb669c8cbd1da32d245368e9299f3340c6378cf90f66004c6664a8f9a0a3c045478a111da22c7c7c64ed194f63b441138ab512aa328c5268a4b0b521d847d686a5069a31bc74a8cbd00263d3463d8fe3142a2a1c5458e9913562b9c5504ed194f625546518bf9149a292c6208f011b12336c2be85a9139e1a941a68d031d2a34e43d98f8d1da2407443b849f1ff232445cf8b211dda38d45b38da1140612a4794501d97f2255465189cf0d4a3e3458090f11da2292c5268e9507d2327c209834d1f022b5c252901d16423a6477682bd14a6402c7068c0f17522de40a38c311bdd2fbe5908a0f19613fe61898e2910c23fe24e7c5a9155a255483190891f022b5a547cd8919b615f468b8c249a0b3c046828d8f151e273c5f7896920452fbe7808d8919b615f47c68d17197e2c045fc8ab5142231fc6aa8e2b0d4a340c6378cf917de3fb43d986a3002632445cf8b2119ee340c3518c9f0d4a3c046c48cdb0afa345c65f8b0117f22ad46068c11165a362466d857d1a2e32fc5fc8c0115ee27546c38df9195e2b5c7b38c31189e2dec6f44b2d9d3222445968ca11c92415c776833f15ca3fac7b34b2d95ae192c68180f914e22fe45968e3d167933de4eb87a719ee30dc6668f671dda3dbc6098bc8939f2c7c7c64bc9973e2f244e78f529c57362466d857d1a2e32fc5fc8ab51c563f947898ff313ae30543258c9117522a5456b8ca120ae0cfc8468b8b16ee405c6fe4bef9a061a8c1a68d390d4a2fe451d8bee952b205454a4ccd999a3dd472c501783aa3d4a596cd030d461a9459690171d3530de16c85c3186d408e5909022951f2a3c58f8f8c951f34144d08f011b12336c5088c7f1aaa363c2be89c71a2e32fc4f38ad710423c046c48cdb1a0a363c5088c7f1aaa283c7808d8919b615f468b8cbf151e223c7b28b211961279e501824913ce09245018dd293cf279c7a94a3b955a2fe45e78ff30d4a340c3518a3a9ecb2fe47b28b211dd926867808d8919b615f46d08cc11fea26826e9c3cd1ba52a3e5018f011b12336c2be8a8f14063fcc3528fed214a374a547cc91151e3d4c1e68dd2938f3c046c48cdb0afa271c4e18dad14d12fbe74c876717de3b5a51dcfed18022bdc51d8c5117fa3a6a63dc95518f62b5c6508227156a29c45268a4b0d4a31bc74a8013089632ac7198d4703de21f41e78b47211638d46c04c7b956a2fe463d8821089627446454d05941e))) (q (ReplayFast.packedGroup 5 0x348476a8ca516d6439474c8af7194615340a18d411a6e344c6188f6719222eec2048de69947328c6408f011b12336c2be8cc11d3e3e345908f9f1d7a3bb4667901512aa2df48108ff714613bb67b38eed189e217c3bf8fe69e5f3c046c48cdb1e5e2c0463f8d551e02369482b8d05141e2ebc0f08687174d36966828a0f175e07846d28a0f1a0a28a45908cb11f1a078455b8c3f1e0217946d38a9b1fae3c1c7468c73180a2c2c6738f6713c6275c13182f9179632e48384da795ee341450781e11e022adc55c8d8919b615f463289d71fde369c1968be99ece32446048be91e8229fa580cf2f14f625545078d0514522ebc0f08f8d16422c046588da5156e25545268a4b1a0a438434f81b71ad6318c75a8c6716a62c446358fd71cda2f746398b0b1c3e3d9a6d2cad71fee36945128ba69e5f3cbc4aa8d05141e28a44aa8a0f1a0a3c046c48cdb0afa345c53d8cbf1aea25547c68aaf1e02362466d857d1a2e32fc6518d05141e2ebc5908cb103c236ec7818da1204a32040b090eb16fa339c62782d1180a38045dd8f67188a17bc34b8dcf18c23f5c63e89e320153cbe4d08a01941e28046828baf03c23cba6bacad70e1a3c92622cc451aea3f5c609901a941f283c68290071b1e3e344e38b2a9b1f3c046c74b2b9e022cac5248ab5179e34145d58c3f14e21a946378fed00262c846588af719122b5c6d58a1f13ae3d9c5fb87a7181241dc6288bfd1e0d29c67c68f01165629246828bab1b12336c2be8b21196229c456b8dab0706275c6b38c15049632442048cd51c0214c45db8ce699132bdc55a8021191217946d84a7195ee29c455a8bcf0c9612340108c890bca32545ec8bdf1b7e3c2473281b716452cae6828f8d138e29247808d8919b615f468b8d05197e2cac4aa8c5d15ae32847d78ca3168e38d47c68bab21d6313c62e8ad70b52089c55a8b2119623bb4602846f1e96358421a8bdd143e3d9c0358cb8938f00740b88ce6949334145248d05138e00740b88ce71f19271e4e38955170a3e347808d8919b615f468b85a9197e2b646518b59149a292c6828bab164232c47768acb155a1a941a68d031d2a1ecc4f083e91766339c57d8f95140636846408eb31826238474f8fd317ee415486b8a2a9d6725545be8f011b12336c2be8d1707d23acc7588cbd1a7216a465f8d05175630fc60e8e7b183614c43a88aa119223f046568beb070e38a44d589091e713e567598d391a0a2eac61f8f011b12336c2be8f951e52306c2988c131922425c5f583871cc12ab6556895520c63e0456b802117a929264d08a49003a05c46738f8c94573d9c50f8ad69767271c5d98d0521d6) (q (ReplayFast.packedGroup 3 0x2adc55c8f2f18822b5c7808a7b141e34140f08ce51b12336c63f8d5514522adc55c8f2f188215f463289d716423fbc6588f9f065a2bdc5f44ad795ae32847268b2113ae3d9c6588bf314b22c346048bd115ee314434b5057a0ae34145078baf03c21a1c5d34a7b94f63c046c48cdb0afa25546728d17197e2adc7978c4120ea2c6c4e08d6b18ce438458689c915ad33966728a011ec23cba500ca01134133966728a011b413d864aa8a0f1a0a3c046c48cdb0afa3d846208a169ec32b5c3868f611e49285e4aa8d05141e2ebc7808d8919b615f450b81e11b7636845578cc11a2e0fa40b08cbf1e063c740068697130e) (ReplayFast.packedGroup 0 0xa0f15323c0482b8ce514f63c046c48cdb18fe35545078d051452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080001000000000010480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080001000000000010480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,112,156,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
