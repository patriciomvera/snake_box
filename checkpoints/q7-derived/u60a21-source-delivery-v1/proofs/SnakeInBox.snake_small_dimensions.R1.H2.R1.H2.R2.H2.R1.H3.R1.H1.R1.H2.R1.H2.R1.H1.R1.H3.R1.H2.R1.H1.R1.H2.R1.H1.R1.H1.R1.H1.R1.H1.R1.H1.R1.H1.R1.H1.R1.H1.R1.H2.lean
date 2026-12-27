import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 460154348287)) (leaf 4424161)) (.fork (.fork (leaf 31339772813353) (leaf 137997098901595)) (leaf 56351433))) (.fork (.fork (.fork (leaf 467537224469) (leaf 67626072694811)) (leaf 436126442177)) (.fork (leaf 25840603750407) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 55974555)) (leaf 4440531)) (.fork (leaf 55528894341157) (leaf 475322802985))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 56875785)) (leaf 56138415)) (.fork (leaf 583) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4309289)) (leaf 99517413531813)) (.fork (.fork (leaf 453979579121) (leaf 931005867666333557036501762104)) (leaf 55024167))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 62126769446957)) (leaf 99513654485013)) (.fork (leaf 437334549187) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 109411541508227)) (leaf 35737953542169)) (.fork (leaf 53008689) (leaf 53401953))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 46173003905)) (leaf 792339655980340863884071403552)) (.fork (leaf 48933703852101) (leaf 4211027))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 455858856691)) (leaf 35736342732817)) (.fork (.fork (leaf 7194383321030331514884) (leaf 99517815234611)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4538837) (leaf 72019286745091)) (leaf 4399639)) (.fork (leaf 464449839883) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4473337)) (leaf 56171187)) (.fork (leaf 1247920940039705221736103870584) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 69825364418639)) (leaf 53582199)) (.fork (leaf 4243835) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4391297)) (leaf 57645927)) (.fork (.fork (leaf 106115691372719) (leaf 585)) (leaf 53002939))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 15971647750865510403)) (leaf 61029942616163)) (.fork (leaf 931005867408065628105368862776) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140204444672215)) (leaf 4588001)) (.fork (leaf 443643552467) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 53762445)) (leaf 41877512257)) (.fork (leaf 35737953558581) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 475188568873)) (leaf 55401045)) (.fork (.fork (leaf 107211712913411) (leaf 455321920243)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 14844950634499)) (leaf 461765157637)) (.fork (leaf 132503030833297) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 70926084202577)) (leaf 52822711)) (.fork (leaf 70926084202605) (leaf 55777923))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 97318389293101)) (leaf 34637770743823)) (.fork (leaf 46734143692805) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 100615985504407)) (leaf 4456887)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 106115288703129)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 54696447) (leaf 140200686117047)) (leaf 55056939)) (.fork (leaf 128107132035209) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 70926621089889)) (leaf 955748349207967563039883952259)) (.fork (leaf 35737416622125) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 97318524280879)) (leaf 4309293)) (.fork (leaf 56628003266567) (leaf 688339999733882083300511727622))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 132504104607917)) (leaf 139100905971885)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4260113)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 625)) (leaf 53332287299617)) (.fork (leaf 1158785629363652716749034520660) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 65427989127267)) (leaf 4587989)) (.fork (leaf 61029808365639) (leaf 4374825))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 141304358904033)) (leaf 1129071441495734758279361364040)) (.fork (leaf 70926084153425) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 931005867666333557035696324664)) (leaf 46732801122309)) (.fork (.fork (leaf 4391295) (leaf 95115071037483)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 139104664461493)) (leaf 112713566560333)) (.fork (leaf 136901614297269) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 55630449)) (leaf 121510330736837)) (.fork (leaf 4489725) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 120406926254107)) (leaf 57269049)) (.fork (leaf 80823433846787) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1143923699357457876775989264462)) (leaf 72019286728707)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1158785629363652716749034913876)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4243741)) (leaf 123709622509769)) (.fork (leaf 439213826761) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 441898509007)) (leaf 55253571)) (.fork (leaf 575) (leaf 4235779))) (.fork (.fork (.fork (leaf 54352341) (leaf 1049843277800703140339202981928)) (leaf 54122937)) (.fork (leaf 56908557) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4555259)) (leaf 4325759)) (.fork (.fork (leaf 53205321) (leaf 1262776220732490710621275799678)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 56679153) (leaf 16084304263614980227)) (leaf 56892171)) (.fork (leaf 141303956250817) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440477)) (leaf 4530727)) (.fork (leaf 57105189) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 49796268086) (leaf 123710025113807)) (leaf 4301323)) (.fork (leaf 101716973658265) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 66524816023605)) (leaf 35737416605737)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 62129856897071)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 455724622579) (leaf 43435608825863)) (leaf 85214231765019)) (.fork (leaf 4358441) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 95110776004621)) (leaf 443509318355)) (.fork (leaf 95115071037453) (leaf 56711925))) (.fork (.fork (.fork (leaf 4440523) (leaf 53025075)) (leaf 4358451)) (.fork (leaf 101716973494325) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140200686117023)) (leaf 52229017165851)) (.fork (.fork (leaf 4489679) (leaf 112705378295877)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 42145980485) (leaf 649)) (leaf 4391261)) (.fork (leaf 70927023611969) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 61027123585067)) (leaf 130304007577645)) (.fork (leaf 58022805) (leaf 4522487))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 99509896421429)) (leaf 35736342700049)) (.fork (leaf 106114751783085) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 945862961526514563876414799934)) (leaf 615)) (.fork (.fork (leaf 130307497500845) (leaf 66528305913909)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4227369)) (leaf 114912858317001)) (.fork (leaf 4432411) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 47830836387863)) (leaf 57088803)) (.fork (leaf 48051224604) (leaf 4424141))) (.fork (.fork (.fork (leaf 55941783) (leaf 65427854876743)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53332555735117)) (leaf 29140078370853)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 53975463)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 58219437)) (leaf 841863303177095435342177665044)) (.fork (leaf 53331750035473) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 35738356146207)) (leaf 464315605771)) (.fork (leaf 4325729) (leaf 56498907))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 119311441272983)) (leaf 4506085)) (.fork (leaf 52883652708) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 29139004497941)) (leaf 54303183)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 1188490447982663666200514658400)) (leaf 56859399))) (.fork (.fork (.fork (leaf 470893077275) (leaf 53328528744465)) (leaf 56628003282983)) (.fork (leaf 118208171548823) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 53332690001999)) (leaf 1005271996146377638875499642902)) (.fork (leaf 1079557465668652625655670014100) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4342099) (leaf 1010224360840251973481320742936)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 70927023743041)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4522423) (leaf 58384767)) (leaf 681))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4563499)) (leaf 4210991)) (.fork (leaf 4211023) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 970595771292620742025836265480)) (leaf 454248047345)) (.fork (leaf 127007083520135) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 4374849)) (leaf 119311441764553)) (.fork (leaf 56531679) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 34638307647519)) (leaf 114912858284177)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 58384705)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 119311307448473)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 43891023967)) (leaf 124808194449539)) (.fork (leaf 136905641205941) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 56367819) (leaf 55040553)) (leaf 871577492225609516479488393296)) (.fork (leaf 83022322917507) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 137997233135739)) (leaf 4301323)) (.fork (.fork (leaf 4571573) (leaf 127005338427527)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4292893) (leaf 4292891)) (leaf 4489675)) (.fork (leaf 4407711) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 35736342749209)) (leaf 439079592649)) (.fork (leaf 911196409186092210184164016208) (leaf 4456863))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 113810124972175)) (leaf 54680061)) (.fork (leaf 101715094462601) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1084492905179650891422031331382)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4489697) (leaf 51129505521691)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4342039)) (leaf 96214716899343)) (.fork (leaf 4325697) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 26)) (leaf 69823350956063)) (.fork (leaf 44) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 121510330736797)) (leaf 106114751766697)) (.fork (leaf 4506001) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4522393)) (leaf 99509627953173)) (.fork (.fork (leaf 113811198697607) (leaf 109410601984131)) (leaf 4227441))) (.fork (.fork (.fork (leaf 55450203) (leaf 44535522664463)) (leaf 4555235)) (.fork (leaf 100617059360903) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 76424849481731)) (leaf 114912724066449)) (.fork (leaf 136905775308983) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 57629541)) (leaf 110510650499207)) (.fork (leaf 68727329169461) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4465183)) (leaf 4522421)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 110512261243017)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 46574649350)) (leaf 1188499817268446144018875940960)) (.fork (leaf 99509359501333) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 140203773255855)) (leaf 911196408632676376074215096368)) (.fork (leaf 464852542219) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 48934106112023)) (leaf 57731273269289)) (.fork (leaf 935920755438411884356153589818) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 92919001391241)) (leaf 4505993)) (.fork (.fork (leaf 62125695672361) (leaf 657)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 445120127705)) (leaf 58384743)) (.fork (leaf 4538777) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 56154801)) (leaf 4292939)) (.fork (leaf 68727060930605) (leaf 4276553))) (.fork (.fork (.fork (leaf 40132468775) (leaf 693292363247137775041065943048)) (leaf 4211047)) (.fork (leaf 4424149) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4342045)) (leaf 5014110)) (.fork (.fork (leaf 4243837) (leaf 1105924)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 53598585) (leaf 92919001325703)) (leaf 111610833232003)) (.fork (leaf 52212482138) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 85222151577731)) (leaf 693292364427837485998026178568)) (.fork (leaf 51132995575877) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 86322064891931)) (leaf 44535523156043)) (.fork (leaf 57039645) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 478275953455)) (leaf 132505178546321)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 841863304062557166928214392852)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 57285435) (leaf 577)) (leaf 4424093)) (.fork (leaf 112711552868493) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 66524279136309)) (leaf 47833655336967)) (.fork (leaf 4211071) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4587973) (leaf 29139004465157)) (leaf 851768033450220264447797690392)) (.fork (leaf 132507057627309) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 62127843434569)) (leaf 4210967)) (.fork (.fork (leaf 67626206978075) (leaf 62129454243913)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4227425) (leaf 4211019)) (leaf 4358509)) (.fork (leaf 69827109511271) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 762606125262424593148619816980)) (leaf 139103322218701)) (.fork (leaf 34636696870935) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 72018481422339)) (leaf 74225826193411)) (.fork (leaf 4424129) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4391293)) (leaf 54494462076)) (.fork (.fork (leaf 4358513) (leaf 136904835899561)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4227393) (leaf 461630923525)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4243717)) (leaf 53332555767885)) (.fork (leaf 66526426865689) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4506083) (leaf 58039191)) (leaf 72018749874179)) (.fork (leaf 665) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 1138976170883411369896697168012)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276601) (leaf 87421711769627)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 53332690051105) (leaf 454113813233)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 688339999733990172990103502854)) (leaf 58006419)) (.fork (leaf 70926889607261) (leaf 47245819920))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4260209)) (leaf 89620063739907)) (.fork (leaf 4276533) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57728186064937)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 58203051) (leaf 4489665)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 30239724216359)) (leaf 123709890928845)) (.fork (leaf 16079734143533146123) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 53286355050)) (leaf 1158785629363639204299945443412)) (.fork (leaf 97318524477487) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 44964896879) (leaf 18144022454287)) (leaf 822053845287149898848545570828)) (.fork (leaf 4243763) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 118210990497927)) (leaf 4571527)) (.fork (.fork (leaf 56548065) (leaf 4489631)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4424189) (leaf 4325753)) (leaf 62128917192777)) (.fork (leaf 4456905) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 451026428647)) (leaf 123710025179351)) (.fork (leaf 137997233119323) (leaf 4555265))) (.fork (.fork (.fork (leaf 43756789853) (leaf 117110136348821)) (leaf 31339772813337)) (.fork (leaf 130) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 141303956250849)) (leaf 66528440279095)) (.fork (.fork (leaf 461496689413) (leaf 473711993635)) (leaf 5021748))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 96211495673871)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1188499817268455153417153937504) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1143928535577249675704961974350)) (leaf 46843117578)) (.fork (leaf 69823216672815) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 57056031) (leaf 66524279119897)) (leaf 55433817)) (.fork (leaf 455456154355) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 127008962797667)) (leaf 70926621122649)) (.fork (.fork (leaf 47834058006599) (leaf 732911281978543932467369508872)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 106115691323567)) (leaf 473443525411)) (.fork (leaf 631) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4374837)) (leaf 53332690018385)) (.fork (leaf 139103322218653) (leaf 42414448713))) (.fork (.fork (.fork (leaf 58384741) (leaf 106115557138605)) (leaf 125909315919971)) (.fork (leaf 85214231748619) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 16084238292916330507)) (leaf 98)) (.fork (leaf 4571529) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4325659) (leaf 70926084202601)) (leaf 85218258313243)) (.fork (leaf 99517816021045) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 1138976170440675999679115264076)) (leaf 4210999)) (.fork (leaf 1005271995260933923337441165334) (leaf 442032743119))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 54843921)) (leaf 4243821)) (.fork (leaf 80814775779332) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 679)) (leaf 54532587)) (.fork (.fork (leaf 140202833862871) (leaf 836910939368709853920291733522)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4276485) (leaf 4374835)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 101717107974297)) (leaf 70926889607285)) (.fork (leaf 4587981) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 4456857) (leaf 46734412161093)) (leaf 136901614280857)) (.fork (leaf 101716972740661) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 132506252353741)) (leaf 58186665)) (.fork (.fork (leaf 42334217707533) (leaf 4555255)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 52642485)) (leaf 140202833862815)) (.fork (leaf 53330676293663) (leaf 4243789))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 69823216607263)) (leaf 4522465)) (.fork (leaf 136905372803273) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 43433863553039)) (leaf 4309361)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 89619258433539)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4358445)) (leaf 66526426882133)) (.fork (leaf 29138736029701) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 58384753)) (leaf 45501833335)) (.fork (leaf 58384725) (leaf 4440451))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 5021876)) (leaf 470758843163)) (.fork (leaf 55530505150469) (leaf 4260153))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4374811)) (leaf 68725718556749)) (.fork (.fork (leaf 70927023349823) (leaf 138003542139035)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4588005) (leaf 457335431929)) (leaf 802244386511814691661852196868)) (.fork (leaf 62127843385361) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 57990033)) (leaf 4276521)) (.fork (leaf 44535523123217) (leaf 54483429))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 4440525)) (leaf 767577834835439091427274276886)) (.fork (leaf 437603017411) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 846815668756404478836625522758)) (leaf 24740152582149)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 633)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 54139323) (leaf 127008827564131)) (leaf 673482905652376172523805573128)) (.fork (leaf 53332555767837) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 51132727140421)) (leaf 35736342749201)) (.fork (leaf 4440475) (leaf 43085619283))) (.fork (.fork (.fork (leaf 476933612333) (leaf 68727732084829)) (leaf 4473301)) (.fork (leaf 55073325) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 42280214599)) (leaf 645)) (.fork (.fork (leaf 141304224751841) (leaf 871577492225609516479219892256)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4260137) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4456953)) (.fork (leaf 69826572574823) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 128107132035271) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4342109) (leaf 4555261)) (leaf 4268551)) (.fork (leaf 473846227747) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123709622395033)) (leaf 124801482793059)) (.fork (.fork (leaf 4292909) (leaf 140200551833759)) (leaf 4538755))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 767577834835439091427274276902)) (leaf 653)) (.fork (leaf 4391271) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 50064736314)) (leaf 69827243532351)) (.fork (leaf 50601672770) (leaf 58384695))) (.fork (.fork (.fork (leaf 48453926946) (leaf 62125695688749)) (leaf 69826438291503)) (.fork (leaf 121506572230797) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 53331750363153)) (leaf 54876693)) (.fork (.fork (leaf 4276505) (leaf 140204577906811)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 861672762837914890463374573596)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 87421577519247)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 1084509830141125496230477217846)) (leaf 51944013910)) (.fork (leaf 96214716899371) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440533) (leaf 464584073995)) (leaf 39033669476355)) (.fork (leaf 69826572574767) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 70926621139033)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 132503030849709) (leaf 70927023824991)) (leaf 54335955))) (.fork (.fork (.fork (leaf 460020114175) (leaf 61029808201775)) (leaf 4342043)) (.fork (leaf 123709890896077) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 39058595863)) (leaf 40669405231)) (.fork (leaf 4530727) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4587983) (leaf 58384737)) (leaf 473980461859)) (.fork (leaf 30238247673863) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1158785629216065251710269030484)) (leaf 62129453998121)) (.fork (.fork (leaf 53330676293661) (leaf 85218258296859)) (leaf 4538835))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4424089)) (leaf 30238650343447)) (.fork (leaf 123709622509721) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 57072417)) (leaf 106114751766673)) (.fork (leaf 4374789) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 53331750412305)) (leaf 58384669)) (.fork (leaf 871577492225609516479488393248) (leaf 95115071168557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 53614971)) (leaf 68726792233005)) (.fork (.fork (leaf 123709085573265) (leaf 132507057823917)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4555237)) (leaf 136905372803301)) (.fork (leaf 123709085556881) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4358523)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4522451) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4538779) (leaf 35736342732825)) (leaf 136903762026697)) (.fork (leaf 4325725) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1188499817268455151218130681952)) (leaf 4587977)) (.fork (.fork (leaf 44535388905489) (leaf 56924943)) (leaf 4456919))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4374841)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4522453)) (leaf 4522491)) (.fork (leaf 4235779) (leaf 478410187567))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4465183)) (leaf 4391281)) (.fork (leaf 1267728283084202655529647472768) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 693292364427837482149534138376)) (leaf 139103053652125)) (.fork (.fork (leaf 120407060602907) (leaf 4292941)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 475054334761) (leaf 123709085556937)) (leaf 931005867666333555936184696888)) (.fork (leaf 4374813) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 881482221023039860632889884708)) (leaf 4309253)) (.fork (leaf 127008828317795) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4243781)) (leaf 1084509830362490931463398277174)) (.fork (leaf 58384761) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1025081454921766890906921844766)) (leaf 4506061)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 30239724199943)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4374829) (leaf 4366867)) (leaf 95115071070253)) (.fork (leaf 105015642808479) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 443375084243)) (leaf 45631544647683)) (.fork (leaf 45636067449) (leaf 4227345))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 643)) (leaf 4522389)) (.fork (leaf 100615985488007) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 4292929)) (leaf 4407759)) (.fork (.fork (leaf 51407077454) (leaf 54499815)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 822053844696854088489839919116)) (leaf 134705544077493)) (.fork (leaf 95117218521101) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 40266702889)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53332689936415) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4424185) (leaf 56302275)) (leaf 463241732871)) (.fork (leaf 70926889525345) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 85214097530899)) (leaf 58384717)) (.fork (leaf 647) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 34636696870927)) (leaf 70926889394241)) (.fork (leaf 473577759523) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 438945358537)) (leaf 629)) (.fork (leaf 53823291506) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 55614063) (leaf 125909316690019)) (leaf 4243739)) (.fork (leaf 4309265) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 54155709)) (leaf 4227449)) (.fork (.fork (leaf 53565813) (leaf 34637770743847)) (leaf 5218911))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 107212249784323)) (leaf 141304224555201)) (.fork (leaf 128106594902153) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 95118293082253)) (leaf 57731273482279)) (.fork (leaf 57662313) (leaf 4522493))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1247920940039705221737177874552)) (leaf 671)) (.fork (leaf 59928820162629) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 72019286777859)) (leaf 141304358985975)) (.fork (.fork (leaf 623) (leaf 7129)) (leaf 172))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292973)) (leaf 62129856913457)) (.fork (leaf 4227417) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 911196409186092210183895384112)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4571549) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4391269) (leaf 443777786579)) (leaf 732911280207620468745741565960)) (.fork (leaf 458812007165) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(limitC h true)⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 42951385169)) (leaf 141304358772929)) (.fork (.fork (leaf 54663675) (leaf 1129071441495734758279226654792)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 114912724066501)) (leaf 70927023743073)) (.fork (leaf 114908697059465) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 139105067032699)) (leaf 87420906365063)) (.fork (leaf 140204578660475) (leaf 4473289))) (.fork (.fork (.fork (leaf 4571523) (leaf 4505991)) (leaf 67626341195803)) (.fork (leaf 55204413) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 673482904471784551806394269704)) (leaf 4497955)) (.fork (.fork (leaf 444985893593) (leaf 62129722695761)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4571575)) (leaf 452368769771)) (.fork (leaf 58399683) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1257824460501553204927940493436)) (leaf 58384685)) (.fork (leaf 124805644050563) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 56122029) (leaf 53332555702301)) (leaf 435857973953)) (.fork (leaf 4342093) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 96210421899279)) (leaf 69825364418591)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 437468783299)) (leaf 4325657))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4538849)) (leaf 445254361817)) (.fork (leaf 136904298930329) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 466060649233)) (leaf 4522397)) (.fork (leaf 99515801968661) (leaf 53746059))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 125908377215173)) (leaf 455590388467)) (.fork (leaf 64327403610181) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 53385567)) (leaf 53778831)) (.fork (.fork (leaf 4210971) (leaf 33538661785629)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 58384681) (leaf 53331750395921)) (leaf 250)) (.fork (leaf 56482521) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 45099130993)) (leaf 120407194820635)) (.fork (leaf 56187573) (leaf 4571545))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 66528037642313)) (leaf 56630151028807)) (.fork (leaf 66527500755017) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 56695539)) (leaf 96217938911367)) (.fork (.fork (leaf 4276503) (leaf 70922862534689)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 53221707)) (leaf 53942691)) (.fork (leaf 56630687948871) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 55237185)) (leaf 62129454227497)) (.fork (leaf 99516339658901) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 450892194535) (leaf 812149115899509319876720754696)) (leaf 139104127393965)) (.fork (leaf 37934560485379) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 48934106603545)) (leaf 48934106603603)) (.fork (.fork (leaf 457201197817) (leaf 4555257)) (leaf 4342113))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 99509359386645)) (leaf 4489727)) (.fork (leaf 53959077) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 140202833862863)) (leaf 87421443301511)) (.fork (leaf 693292364427837485998026178580) (leaf 44025258081))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 47380054034)) (leaf 35737416605713)) (.fork (leaf 86322065793051) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136905775440055)) (leaf 4309317)) (.fork (.fork (leaf 123709622493337) (leaf 118207768879239)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 673) (leaf 87421577420827)) (leaf 4473241)) (.fork (leaf 57613155) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4506059)) (leaf 965653078595662189055595044870)) (.fork (leaf 1134023806189555049689116655690) (leaf 4211015))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4342101)) (leaf 846815668756404478836625424406)) (.fork (leaf 48856629288) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 56629748359175)) (leaf 457066963705)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 458677773053)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4563499) (leaf 673482905652448238364382052364)) (leaf 990414901474535384244131266576)) (.fork (leaf 18143888236565) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1163730740281207899548793618518)) (leaf 136904298930377)) (.fork (leaf 141304358969569) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 55220799) (leaf 4268551)) (leaf 4407803)) (.fork (leaf 35738356211759) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 57596769)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 58384665) (leaf 56515293)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 42817151055) (leaf 42334217674757)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 1267728283084220669928156954752)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 124807791796355)) (leaf 4440573)) (.fork (leaf 117111747322053) (leaf 4358465))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 57219891)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 123709085573325)) (leaf 464718308107)) (.fork (.fork (leaf 4334095) (leaf 4456849)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 435992208065) (leaf 827006209981051255601953849414)) (leaf 18144022437905)) (.fork (leaf 458543538941) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 807196750615330164414538596358)) (leaf 4358525)) (.fork (leaf 53332690018391) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4506057)) (leaf 122606218076311)) (.fork (leaf 123709622493385) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53689057392)) (leaf 434515632827)) (.fork (.fork (leaf 4374801) (leaf 4276569)) (leaf 55827081))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 70926084087889)) (leaf 58383297)) (.fork (leaf 120406926319643) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 51133264076869)) (leaf 70926620958785)) (.fork (leaf 4243795) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 53926305) (leaf 4440501)) (leaf 123710025162911)) (.fork (leaf 140204713140347) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 136904298930391)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4243805)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4342041)) (leaf 4596271)) (.fork (leaf 132505178595533) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 62127843434573)) (leaf 4260161)) (.fork (leaf 113809185431687) (leaf 133))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4456841)) (leaf 24740957888517)) (.fork (leaf 635) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54712833)) (leaf 53331750395977)) (.fork (.fork (leaf 4473317) (leaf 123709085573321)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4424193) (leaf 141304224686305)) (leaf 861672762837928402911926845468)) (.fork (leaf 110511187435657) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 139103322218709)) (leaf 639)) (.fork (leaf 4456839) (leaf 4522461))) (.fork (.fork (.fork (leaf 122) (leaf 4366867)) (leaf 46440415236)) (.fork (leaf 4506055) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 132506789388489)) (leaf 95111849811981)) (.fork (leaf 53795217) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4309357) (leaf 4522395)) (leaf 119309428007063)) (.fork (leaf 861672762837928402911926845516) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 97318390276241)) (leaf 110512261111943)) (.fork (leaf 55761537) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 42682916941) (leaf 132506252353737)) (leaf 4506089)) (.fork (leaf 792339658304644129070137081888) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fea626c83917f5312e36f81de98931a4429685810f0e097446a815f110224142278074988f301c09a4c4590420aca621c40b089931061cc850e97e32fc42c582fa987f1fe45fd8b0516022ff2610c37716c22d745ab8c1d0f4a27dc2d08a8518221b0461084dc9877305460785371112278405f85a1142e2fda61ec8ed0d52152461c85a308c230f45f88bc718520cd423782fb0712162c143813902ea30ea61ec2e907a60bea61dc667185930e65e385f1185d30de13d87a1176e2eec4674c35979230ce3ba8101185930c62f88bc9185f1fbc616cb0f07b130a65f68a47166e2cd413681930dd62fca615cc0f156e2ad45578c2b156a2abc60e829916f22df4614863c985727dc5bd8b81053218f437e80be98532ffc37e8249184f2784612c5a1142d308e5f588c3146a2ae455b805b07fa245426e89f70fca0f8c610c937083d307e52c8ab5155e115c312802d182d30766078377017e1e9437e85a10c7a285c5c18c1b84922ffe4d48bff14f629f448a84dd010e12425ffcbeb118603e43f28087122a2a0426e4c19982a303c60c853713c2168444480bf17ee285c124808717fe13745548b7d05312ffe34b853713c2168405f888917fd30666078c15111214dc05f8aad1566305e14c8b790c79305634b8c0f840e304e42b8249135230446098a7d1502303a609cc1305821dac42b8341049227dc0438b5909b9304e07c849111862fac53d891516a22d4c26e89f70cc20d043b54c1194fe2a0c607ca3517d62454606c7e51185302e17483d308c1302611187d4980f115c1bb81130f1628ec2e280d9130a03c44594c0588ae2e145bf8a59005a1894601c63d15520a62600c41f09b92ffe31e8bf71706285c26e8249010d2ff6125805c97f3268c5fc4bfb8cba2fe63c4843497ef2fdc5548ab105322dec4fb4bf78c7a2de45c08299155627da5fac44d16661e6a5f9c44d17be1e6a5f8c9cd17df25645f6ca4706cd2fae36f85be97d3184c2ab4be7888e155a5f2c2310aad2f8e2ab82a7037d2f862ab88a7037d2f7e2ab839f037d2f762db864697b708643234bd98e7e191a5ebc3f50c8d2f56028864697a728ac3234bd18fae1f1a5e7c7110f8d2f363e3863f08f92f2e3e3829b08f92f263e380d708f92f1e3e389fb08f92f163e3883d08f92f0e2ab81d701c12f062ab83af01c12efe2ab801301c12ef62ab8a6301c12eee3e387d307392ee63e3848507392ede3e380e907392ed63e388af07392ece4de864697630c443234baf9062191a5d6c4cb0c8d2eae09d8646975323fc3234ba78b4a191a5d2c20b0c8d2e8e396864697430fa43234b9f808e191a5cec64700620a925cdc64709d20a925ccc64702b20a925cbc39d014a1f1a5cac39d0cfe1f1a5c9c39d05ce1f1a5c8c5ef01c12e3e3b980e0971b0ecc0704b8b88da03825c4c0e113e222925c3c0e1063e22925c2c0e109ae22925c1c0e1121e22925c0c0e10b7222925bfc0e1043622925bec0e107ee22925bdc0e100a622925bcc0e1145a22925bbc0e10fb20e725bac0e101de0e725b9c0e1116a0e725b8c6fb0c8d2dbe1ba864696db221c3234b6b873a14d40704b6991820e725b3ca6507392d961c2839c96c70e740a1800096c30e74483800096bf0e742d6800096bb0e74108800096b70e7439a800096b30e741f8800096af0e74025800096ab0e74511800096a70e74367800096a30e741a68000969f12cc0df4b4d941606fa5a5c6b7037d2d2603781be968f264c0df4b458c9a06fa5a1c2ad037d2d063e781be967f120c0df4b3d837e29cc2ab4b3b837e1c642ab4b39872a06fa59bc1bf053a155a59ac1bf1402155a599c1bf108a155a598c42b05492cbe04a82a4965b19bc1524b2b85aa0a92594c7fd05492c9e039847c964b266423e4b238ca611f2590c2b108f92c7e243847c963b03ac23e4b1b916211f258cc56108f92c5e0d8847c962b18ec23e4b1388fa244c3e34b1188fa16f43e34b0f88fa10cc3e34b0d837e04f44524b0b837e24044524b09837e169c4524b07837e08344524b0594ae0a92581c17905492c064a082a495ff17dc1524afd84aa0a9257dc77b05492be621482a495ef26cc1524af58cd20a92579c2d105492bc63fb82a495df0a94036864695db0a944c8864695d719241524ae9854a0aa43234ae7854a1f2c3234ae5854a11fc3234ae3854a038c3234ae1854a22a43234adf854a156c3234add854a070c3234adb854a29c43234ad9854a1c5c3234ad788b20a9256ac97b11492b4e14688a495a311a44524acf819a2292566c9ed11492b2e35288a495931cdc4524ac7944a2292562c6d111492b0e1a788a4958322943bf80e0957f229404980e0957b22944da80e0957719b44524ab9914a1fec0704ab7914a04240704ab5914a15f40704ab3914a0ef40704ab1914a007c0704aaf914a292c0704aad914a0dac0704aab914a21ec0704aa9914a14a40704aa7914a136c0004aa5914a052c0004aa3914a24440004aa1854a0cec3234a9f82ce0a9254ec92f05492a6e2ef82a49533090c1524a978ebe0a9254ac41305492a4e000865911492a462f98000951f1ddc0004a8d876e0002545c01900012a2600088e507392a1e000858d07392a16000884707392a0e000892107392a0600085cd073929fe0008409073929f60008069073929ee000898d0739) (ReplayFast.packedGroup 6 0x37de5e383d911da0bec0808a5d0eea27943954d9583f6177424483930f7a20fc20185171a7a3654170875d0b42165c1598d35182a30826fac2b31be7165c3ae4df18732164a6f7c4c9000537b621d83b9080137ae17d88ed1bd30f4c6dd4de787e603f26f2cbe1089a0bec47686110e56378e2568a5d13c936b61fc8dac9bc31cac4764ddf9102113a6eec511100136866d080b29bb71e6c6ecc8750f29362e6798d8a9a7b34f46904dd78916181c0ff4dd587321a9a6e9c4ad17e7110c308887517e535866528d609ba333b439e4dc3932e370a6e7cd070ead345e68b82fa9b9b345c17d4dcb8f5e207a6e4c0fd103d371e17086fc9b1b363417d4dc58a2212826e1cca517f221fc6b04dc1902a1d226cfc6f31b3d36fe14589ee9b7b1cac3ba4dbb88c2168a69dcd2104ce28ec2e28d3b01b134e669c89849b7333144734d7997e218b46bc4db785c20544030860a9b6b054403089549b6727cc5174db194d636be1648d7d82ea35f45f882869b5b18046d5c129094236a6379879c9b4f115c1bb82e11b27364c3054da58de60fe46d1c60109413686440854911aa1aa43c383f9145e18044a688370942057c44b86f3006e09dc1f780749b3f09dc03a4d9d87a62fbc0584d9b8a861b5a6ccca0917f61ad26cbc7bd107d36564f08537095225546c9c061116605446c8c7db0aa211ca6c7c47302a201826c6cbe1089a302e4768bed1816168a69ecd3d04cd362e5bb8bbb178207126c4c1011301361e62082249b0b26146c1c78b01b2171451d4d818a9227ca6bfc7ef0a9135f609c88ec9af718f46b688b29ac301e45138d610eb535e62d188ec9aef341424a4d7580fa0e9c6b9c6411ae327f411386e3087234826b7ca35122935b668784a90f1628ec2e280d9130a03c43ae81fb0b2e177424487db072615443de8473107e054420180610312182c4e382e1005a1bf422b89e1026a16845fb8937180227dc50b82491a6a0aca6b5c15f00ea25342278d6991aa22026b3ccd719e2061c12f88230a0608ec43780369acb316c66f8c7f163f28f458f85c69ac7337c29c8c7f0b8d358640a831c9abf09846aec8b303921f6c44e4d5b9aa229ec48a8491183212a43c58a3b0b8a03644c280f11165356659d840a95bf231c56f82c4983b303c60e86fd13ee2e0431e4d57952a335c1b18d55830e2b3412f4d5398b6339c0388c4b18ae057a6a8cbeb118603e460c84a90f1628ec2e280d9130a03c44594d4f982a27da6a6cc9f03b5352e4f08537095235263c588b31476351e07885c5130a03626a2ca7d14f622cc078898501b2171451d878b0952306461d84910bce24546a1c6611a832d4426e4d3f8b421e9414c4d3d9476171406c8d3b930a34e607888b2982333d41578905193a0572600ca851802304269bcc8b05861fe41ff4bf786ee1b041f185a113c21e9437e8bf69a6b2d5c5ae8bfe9a6720544f14d3183b623244f58d2f8e921452696c3b9087534ae18e8d29902a07ca610cb6116ba27dc5428ab118221374610841f17ee24dc37e8d250d81349e50b89f6984f2aa4555863d13ee1bf46134d2593c21682691c11306ee303c3d285370dfa1684254863d03662ac45aa89f717fe305650b82489a43162469088db033e3052690cc3b0366092468fcb5516b62ffa617c5f1185d347622682fb17da346e17483d29a3334443cd4d1784da0ba41e984610b4623b268ac4ad0c221132689c1fb0166220446a8787145e27cc2a485f1187212641c4846f07f2180425086f30f3a04a41594d11948e1baa5f6cbed03252fbe5f780a69a1f222460a4c0f817e303a609c8fb1825343636f89529a1702844e04d098cf20b6a683c8030945341608788d69a07161c0f64d01879a00a267fca550ded33f61b9888499f714cc0ce4cf992d2188a67bc27b0f4133d622980ba99e7276c3494cf18606209a677c4bf025d33b61ef803c99d7284c35e4ce9867a214a673c4fb02d1339649885e099c7091c3b24ce18832020a66fc0f5117533762b581d499b729843804cd98702222a66bc9750c61335614487b297f314ec5fc4cd3834a2fe2668c97117f1333e3158bf8999b0a145fc4ccb8f5a2fe2664c6df0471331e36f8754998b2fe4218864699872fe404e864697672ecc5fc4cc18b062fe265fc1e917f132f61e48bf8997700945fc4cb994a22fe265bc37117f132d64418bf8996714bc5fc4cb183362fe2657c2b917f12fee5fc87dd17f532b65fc81d117f532ae5fc83a917f532a65fc86ff17f5329e5fc837d17f532965fc87930c8d328e5fc84410c8d328636f807a993f26745fc4c9d8caa2fe264dc2b717f1326636f88f8992f1b7c268839c992b0f945fd4c9380822fea648ca1917f5323e1a18bfa991b2fec01582a4960b2c145fd4c8b97f61be41524c8993ba2fea643c69517f532161828bfa990720a45fd4c8189822fea63fc13117f531f647a8bfa98f716745fd4c7984022fea63bc3e117f531d65fc870317f531ce5fc838317f531c64468bfa98df2fec2a08bf898db2fec4bb8bf898d72fec3da8bf898d32fe42328bfa98cf2fec0658bf898cb2fec4f48bf898c72fec34f8bf898c32fec18a8bf898bf2fec5108bf898bb2fec14082a498b72fec3d382a495af2b5c5fd4c5997f60a5c5fc4c5788e22fea62ac0d317f5314e4fa8bfa98a31aac5fd4c4f8646)) (q (ReplayFast.packedGroup 6 0x152419a8de51d7a28bc41d8787088a2354271888101662d8c15985970eba2d547528d3b0faa0e3c63f8b1e9d9b28bc35687871d66235409a88810166165c3ae8c06986b0bec5b182b316aa3b4c75c875d095a165c52e80b313ca220461a88d513021e1c6a3c837145d3b3e5028b6305662e845cf8aed1d9e228c5d28aed186235e4476881f0b4611845f780b10d72351c5d28c311af228a440f4d478fd22cac72f4ecf8a923b3c5b182b30d520fe430084a10de61e7409485dd17c62d6c5af8d4713ee2d545ff8249142e1684502815717422e7c57688b31d8e1f6c2a8847302a201847668955163e0e3a766c1131d993b3e0588ecf145e1e1c46a88810166165c3ae8ed09d7b2d8c1598ebd1da13b565b182b31d5204a459a879d1cbe1bcc6188eb09da32d545ad8bff04922d7c5b182b31a8e27dc50b85a117c622cc7688b6305662d547664ed3985622cc768cd8502253b3e5f1883713e6260419a8c351852279417d868114b93b36615833513e628bc3c388d5110202cc2cb8ea50eba1f5469d8ec5071d3b2e3c388d49d932b5c1144ec7990e320c1c787d5125a34ea5f7cbef07a60bea762cc8b18fe0174761c49308423a5a6cecd9d05f53b0636f82049d7f330c64d8b710fc2076a75ec75d13e6165c5178d6981661e1c6b44d4797c62aac5588ab7180222cc19a893713e61b0451785a10f0e3a5c46a811311021e2c0598d46986b30d439588ec9d7730ac45982e10c1601840a884730aa21f6c2ee812905653a7635483f90c021284379879d17c62a1c1598129036617746ad875d0b2e02cc44088d50f0e28bc4f9833518563a744594eb9966a2cdc5f94eb7896a31a43454eb5955a2acc74b81130f1628ec2e280d9130a03c44594eb3807e14040b78c0107c627da61cc5f109320e24068821d030a0b5c011861f11e220843ce82b30de630e4758c4a10a92180435483f89d5f27cc6898549125a30c46ad81b29d5b03e424888c3122a29ec5f54d179a2e3aae72f8d189d532d8c5e48c2d05660e24094879d0de6128430083f90d5211bc2a483351b1a30ba753c76f07f53a960fd892d1ab606cc5b18e8105663a8e2cb82409d432c4466f8c5b147a054c4e788cd0e1a312c637889a9d3f12b45838b0b166a2cdc6148bf30d020a8c0588c9103813a763ed82e11d3715446c7cd8f0c153a666758a2716ce16c274bc37713c21e9437e8c169a8f165c51d875d1a8d2c7e66f8ad7163d3a5629b8d0f181e305a749ccdf15ae07dc64382289d23329432880789bd30bec6f48c389d1f2cac1dd80fc9a3730a468d82fa9d1b07ec2ee4e8b96ae356c0d94e8996c630d4159898107ba0c8434886d90a5a026c2c04e87871e2bc43a5838e984b2e245c38b8516fe0ddc5fb8c27126e0a6460087a5184a27da742c06518d621c25facbe317c22fb61368bed1a222fd2741ccd702561f9c4334d8581e23612740cd73116539fe26483a49cfb2a5c331886697fb2c146728af31906127c5fe4e7b88f232b44c34e7599ca322c73a4e798f1e125273bc81b0c9e048a73ac8c519021702739ccdb024539c667a8bbb176a366451c8dc19b8207ca737ccd715ea16640c34e6d925a1f52735cd0b13623564595881e9cd309b43404e67976a2edc10a4e6584ee258c379812909420acc3008c3d07f1398e5d9842710d206ba730c189138d36961cc88a09c47293c1e38e230941311619a8db1043a061416b80230c3e23c4622879d187a369272fcbdf1817113460582fa9cbb29f46e84e5b87f639663b783249caf36fc4324e558952343c31e4d8d91da168c6c684609ca711cc6dacdb5071d38c66708e309ca31e740944e4f877202da6c6cbe31b19393664e89050ce536366c68b330f360bec6888e4b87a609b41744de5906e37944c04e49965a28a46bb4e47992a29d271fc51f1c7d390e5a88b5d1c8539165a98b611c8737d46ad4e41895a110c71fc61110ea2fd271ecced042d38ee41989b89bef2c3c6fb4e398f0e042a71bc1fb125a09046ad859716ae0aca71ac2eb00122ce2719c8cb0a9138c642888249c1b18dc1af8e0c9c5f381423085a311d9378e354846f0a920cd44658de30ee938b63288e12985b2f246be8c2c9c5733d453a4e2994ba031a713c4f90fa938365da8bb71772380470684aa9c4b19d440086f31c4718043ce83f9025230f41594e0f9a0a383a710ca4f078e12843ce860102520fe415986a91c3f30e42a44e0f8d72383a70ec5f109321c2444b86a9187236b66d682b29b571cac6f087750a92040435483d907f22f1c3008dab0565386e68387909c331804400823a9b7736ec4764e1791661f6c2a84e15816211345f686809c2733343788d609c231d846574e0f8c2a2b7a706cd2d0d3136062c983990181379661a88ed1bca2ccc7028de308c20cd42d18d809c1730c42a44de5906e260461a851f1bca345c19a8d81986236026f1cbe30f360bec47688750e56110c6f14e09895a1e6c703c8750885381628f826d05d20f4c17d4deb893237ac2f84e039a2e17c424c83890d5211bc2a48335119637943ba4e01898e2e7409b4d738ace35ca6b8c1b71ae136be6d7801697e32fc43164d2184ce34826d8cdb1052935f66be86669bff0bec40f83d30f5d37f6353839904492fce28f8bf29bb7376c4714dfb9bc237e64f28a5d05f537864658de10ee9) (ReplayFast.packedGroup 6 0x2c44e880a9145235dc67880a306c608ec03a88f7024a133c4358ded11b93b565768ed91daa2c7a60eca7d150a2a245568ab3146a3a5c5ff8c1d0b4209245bd8d26983b2ab45598c1d05313b0e6398c8718f2321405881c90f760b3c666831702321b741b286bb0542166c72781ba97ef273c3a88aea9a87306461d8ead0bce350a721c91909c60bac22282571076088c02e8acf158a2aea752c08b1cd717242714ed9806a2e7c5d28aed1aa60bcc3f44d5395ae022c22284e30a7208a2768cc7f1aca088c604c4e30b9220ea6bcce370166220446a8787145e20dc4c081dd011a23b4022830f05f60dec4598c3517422e7c5d28ba317362bb45578ab5156e2ae475c8e95095a20446fb8dfb14ba152444b89e5018e1aa4395881f07f21dd4300894d0202128440083d9036636ac3798a4f095217743ce82770f161f6c75d8a3b0aa22d445a98a350b8a11cc26e89f701b205443308985113a0184078860b12aa24b4170838f0faa3a5c63f8035191616846098a170bce1ab454a8d6502a6138c4e78445119a1d4402b883b011635e42f487bb1c8a28a46048ed1020e2b6c0588d77062e33c40c683630eb201d46a9816d1c25391651a8a951916316c5d18aed023e0f3c4ae8aeb0392061c5968cb50d7633c405183630eb208ec03a8d53024a20cc0b689b91cae08526bccc8b17422e8c576886712ba170271bc8b303f617743ed855108e60544030860b186a06cc1708d7317422e7c5d28ba315da2f8c59e8e371b2a35e43ea838f095a322c63f8e051d722fcc19a88ed1c8a2d5c51a82b30b2e1d746a280f10d5a261454a80d90b8a28ec3c584a91a763b6474a8abd18a639ac02e8ea516860ca4109895b106939167228e4303f617746d3813517ee24dc60089f71b2a0e3c63f8c8b1ab62ffc3ae82491d6600e42cb8a170d5a1a4415985a11d8614b45e3858101361b64190898118661cac3d7881f03c6017441d844509c631fc56b8035147935e645981fb0bba1f6c2a8847302a201843058be305c235e45d088b31ae638dc3ea8b9f1b2a0e3c63f8c8b17462bb45ab8a350566165c3ae8d4501e21ab44c28a9501b2171451d878b095234ec73585c11d4a138c222805712ba219a6bccd5b18561d7419a80390b2e1a44159852d0b02026c36c83211bee2602752caed163d39ae54a8ad7173e2e8c576883b064a111413784e307f6171c3cb88669db331fc6458ba115da3b6451a8a9518fe2e8c5768ad510ce015c22284e3163d3b662e0883b088a138c58f4c0799c2178a69dc49308423a5276acaeb02a6174c3a84ed1952a2e843ea8c7f18b633fc5d18aed167a2c4c6b280351232054c27182eb139e11142ea875100ae20ec57585c118122cb400a82910bd2342c0838759030e1eec0588cd5062e02a43418d670f2e208c11d88f71b9f21ac20083190876006c46e8a4919d2373a61acba1173e2e945d18aed17c62cf44768c3516b62e7c7688ed5116603c44c280d90b8a28ec3c58d3b02260e3c5fb8c07126e3002603cb5516b62ffc1248b5f13ee285c2d089e11daa301c2628ba10e9e055c7688ed90faa30b41c48be31da60cd423783f90c0212845d18eb30d5a39ac4768b97172a2e9457688b31d4a03c405989851ae2220452780d911aa17143c38a3b145e1e2c75781131af2168c37e881f08c22c7c5f78c73190e31e464280b103921eec36e8119062e12ec05b8451063227ac4a5857503760a4c1508bfb1d9e309c31e8b8b1d7e1d6454c818d1aa930d661a8ecd05f6381419a8de5145e1e1c46a888101662d547408ea508221f54744872b13ca1ebc52e881f095a078c5f94ecf90a210ba76ccb9f15da34ec1c78c7f163d3b565aa81571daa17745d08b9f15da2f8c49687d511661f6c2a8847302a2018476c8b6305661d742cb80b3110223543c38a2f17423b5449687d5174a27cc2a48c311af2207c76b81e3174a2d8c159875d0b2e02cc44088d50f0e28bc4f98549186235e440f8ed7165630b41c4846f07f218044008aed173e2e845028ba316be2d6c5aa8bff19fe3b4475986ad1d9e3b542ee8b6305661d742cb80b3110223543c38a2f11661f6c2a8847302a20184305880714b224b43ea8c8b17c6115c60f862506ee00b419a81131d7a25541c78c7f00ba124c2108c169d9f3b542ee88b30fb61544239815100c224b43ea8c8b0e3e228c0ab8e6b04922e5c5ca8ecf1a123b6c63f8b1e9db70e3c69089551476044c2e28bf701b224dc44e8c0113ee285c2d084c51d860ffc02e8ce318d631cc6408c771ab21eec0e48cfb062e046425d80b7063210040dd8e7b1a0215cc67880a300be23dc11d4ed9866a30ac0898955071e31fc58f4ed79cbe30c2768c13508ae0ddc0898ed50bba2e845cf88b3180e1f6c49685510faa11cc0a8806112aa0e3c63f8aed02ae2c7a75eced513e6301c2a4892d18621f546bc881f03c6397a735c8ed1daa17745b182b316aa2d6c5ff8b5f17422e7c5d18aed17c6342c1678ecd140a1c7c76786ad11663acc3ed81350aa2115c603847306ee1d7449681510226165c3ea80610166322c30589551102201c1c788d514b2307c0168c7f0f0e189419a805d181228bc56789f30c7a15245bc8c31053235e42d18ac708c22fbc0588e5f191e39aa766cb6305662d545ad8bff16be30d46f28ecd17c63af47178c309d7b))) (q (q (ReplayFast.packedGroup 6 0xd8c0c3825f0f2e149450688a302ae3a1c56f8955146e01843ea815109f2364260fcc4b103e1c3c3d78dab183d39967328aaf156a30d451a81b3173e2e844598b57056630a417482fb07a638dc0ab8aed0f5e37842a486a907f2180425086f30f3a04a460f4e65903e359c0948e651c461e7403a8c1d0de6246c250860107f21aa42a48dfb0fde1a0458783d90ca23b0c3ed84f90faa320464187bb016205b44198e129d871e2c51d85c501b2154444e84731d8636d26b3c78b1476171406c898501e2177449687db0faa1544617cc7f1ca538760b2865707261ef441f84030c16145c030838f02a231fc23987d50aa213e43ed4e2596ae28d415988b3155e2ad474a8c35036612a43c58a3b0b8a03644c280f10eba165c059888111aa1e1c517883713022cd472f8c3902ca195c1c987bd107e100c55c8b5109ba198455b8b5313ee17c424c838901a208740c282d7004630a417482fb07a623b471b8555140a139c0ab874f00ce2e845cf8ba517462bb45f18b0f183e04a47328e231c4a38746d5879d13ca1ebc3798a5d103e1284300851107f21aa42a48c2f0d02359c61482fb146a2d5c15988b3155e2ad474a8c35036612a43c58a3b0b8a03644c280f10eba165c059888111aa1e1c5178837130223b471b8b0f15da2e7c5d08157183e36ac4f28a5d0d023ae459a8e5f1c6e2abc55a8ab9116623b461482e905f60f4c51a8ab716a627dc5a884dd0cc230d40d98b5705662c3c5768b9f1742055c60f81290f3a1bcc250860107f21aa42a48c2f0be212641c480d1043a14445d28e9509521e2c51d85c501b22614078875d0b2e02cc44088d50f0e28bc41b89811b561ebc40f818517c6389416b8e230046399461c8a0509ce055c3a7806718453ae659a8e5f1c6e2abc55a8ab9116623b461482e905f60f4c51a8ab716a627dc5a884dd0cc230d40d98b5705662c3c5768ba3173e2e840ab8c1f02521e7437984a10c020fe43548549185e2e9474a84a90f1628ec2e280d9130a03c43ae85970166220446a8787145e20dc4c08dab0f5e207c50284e70e9e019c5cd8be30162133c75c8b5705663a54254878b1476171406c898501e21d742cb80b3110230e40b2865707261ef441f84030be212641c480d1043a061416b802317422e7c5d18035071e145c4aa82e100c23a5c0a885a1182611cc50b85510e2a179c3ed86ad0bba13e40948e651c4638943ea879d0de61284300851107f21aa42a48c2f19162e845768e45191628d454a8c5b17462bb41d88707030e205c5754e45844601742f48e450f753ae675c86f1199a3a426b3c075141a3ae458f838f0a2e255417080611d2e05442d08c1308e6285c2a885e70fb61ab427c8a9506c61f540c3825f19aa17a43dd80a90d0628a46b38797104608ec6d088f7162633fc59e82cf062e373a6d0cc2301613aee5868b07165a15342824c2382ca195c1c987bd107e100c74a84a917422e7c5d18aed163e0e3c28b895505c2018474b81510b42304c2398a170aa21c542f387db0d5a13e43ea8c8b020e088c02e85e91c8a1eea60fce9509521e2c51d85c501b2261407885dd125a1f6c3ea855108e6054403089551aca0e3a710ca170bcd3ae661c81650cae0e4c3de883f08062abc55a8e950952055c75c878b1476171406c898501e217c424c838901a208740c282d708f6055c54a8c1d1c42177449687db0faa15446b28e529d731ab42f38a170b423a5c1708517071e14e47644e9192363a443ad88150ca20c7474c4c1d961a2c1c3ac8d79831a2cb41274e37986a33fc5d08b9f174a2e8c5cd8b9915da22cc71b80b3110223543c38a2f106e26040ee808d05f623b46bc8e2f008a317461c81b302ca195c1c987bd107e100c0c489c7183a2abc55a8ab715723ae460f8e95095a04d42548df71bf629743c582b30a92031c51d86a91d3a207c2e283f918462ca406c8601129a261425080f10de6293c3ce827702523aec2ee892d16a22d4c3ed87d509ba27dc2a88c8b0cc211cc0a880610c162554170838f1d2e12dc63f85a1142e179c3568a951d4228f467383a30e1e072c0a984e30eb201d46d0815f139e111448d856d0ea220ec3928aeb023e278c11189eb1a1634ba60ece370166220446a8787145e35e45888e2f17c60cd44f98c2f0a91344e44d8c69038e312c29082ca9af322cc61a8be31c5e35e419a8d130bba1f6c2a881b308e60544030860b05c230744598b3d1c5e2f8c6bc83351a2617743ed855108e605440308ba51c0a38dc059888111aa1e1c51789f30a9237843d7881f1bf612b45f98b2b191a147c13682e91bd60e246f183f90c0212843798277186a06cc2f887ef07b21a044008cff17422e7c5d18aed1d5e06cc5d2881f165632345cf8ba315da078c6a18ba5103e2e7c5768ed915c22a5451a8ead183228a42548955071e31fc01a85390fd23a941144ed9974a207c5cf8aed1db2316c5d08b9f17462bb46a98ba1173e2e8c576811f102e3b441c78955095234ec1ff832504de0fec4334d5395d61d444e78a3102a6137c6b2838f12aa12a469d83ff12ba219a76cca351d5a30642548955071e2b5c63f8ed915d61d444e78153163d350e3568d43095225541c78c7f006a354c51487e89d5f1f544968eaf1a7a352c6a880f1071e304c62d8d451ae200d43568a951d86354c76a8d0b0dde) (ReplayFast.packedGroup 6 0x2d7417d88b307a61ebc40f8b01036635b431e84a51a6d36563cd8d110c22113417d88b307a61ebc40f8b2b160206cc6ac8d6d18d618f4161805c9c7f38fc2214c4399ca33ec6618b330f360bec68883d30c221ebc40f8b2b188602c465d893d035d3a1e5bf88ed178e2d8c745875d00721a44296858101361b6470e833506422604619872b1bee12b45f682e91bd215244f98a2f0f0e235444080b303f624b444b8037183e17742218d3504922d845ae8e8716c63a2c05981fb125a177469a824916c22d7428f8a0511661f6c2a8847302a206cc0308da71b2a182c09a82e11d66308450b8ec50b413a1e308844d16661e6c45988750fb628142a8847302a206cc0308da71b2a182c09a82e11d66308450b85a11d8b2bb45d58bb1175e0e3c3568ec50fa9307e60f8e870af637fa743c44d0c2234443cd83691bfd307e5f682e9183d37fe5d787d49bc32d8c745875d00721a44296858101361b645bf8e1d066a0c844768bed05d237a444b8037130237dc2568bc718661cac6f08c1f1bc22d8c745875d00721a44296858101361b645bf8e1d066a0c844768bed05d237a444b80370a9227cc517878711aa220405981fb125a26046ff8b631d1607ec4968df7095a3444308844d0af62ebc3ea4dff8f360da45d787d4983f307c2938dfe983f1e6c6888611089a0eec6ff4de196c63a2c3ae80390d2214b42c0809b0db22dfc70e8335064223b45f682e91bd2225c01b854913e628bc3c388d5110202cc1b7825d130237dc2568be5109225e40d585cf06320f5434c85751bc2307c7438e2316c607ec2ee8df7095a330c5bf8b79157a34d41248b6116ba2ccc22688b30c221f6c28f8551131611cc0a881b300c2369c6b6860b026a18f41708eb30cb630846c88a170d5a13145b681db1bce309c6a68b8a9bcf326c0af87bb01f604141e54e238f3634447118611166211326f0cb631d161d7401c86910a5a160404d86d916fe387419a832111da2fb41748de9112e00dc2a489f3145e1e1c46a888101660dbc12e89811bee12b45e38c330e562f942e7831907aa1a642ba8bb9176a37845b18e8b0eba00e43488b7f1c3a0cd44768bed05d237a42a489f3145e1e1c46a836f17ca173c18c869917722ed4743875916e22e6c1044de19d861e6c5998de1089a1d64700861116e233c41048aef1bcd3b0e6888e230c2211345958dfe9bf72dfc5f285cf063204fc6858ba517421cba6f3c51f1a22228c3cd82fb07a61ebc6f34c1d97762ed40af8c9f199e13b26f3c81f15ee379a711c44317762ed468888750c221c7c2268c8d1ab231d464a815f193e13b26f0c1fb0bba37dc25688ed178e30cc3958cc316f22af469a824916c62d845ae8b33089a0bec459861107a61f6c28f87af0aa2262c40f84730c1e05440d980611b4e35b430581350c7a0b84759865b184236442c28027142e1ab405784c516da076c64d87ba9b231f9c4ab80269d0f2d8c745875d00721a44296858101361b645bf8e1d066a0c844768bed05d237a444b80370a9227cc517878711aa220405981fb0bba09744c08df7095a2f942e7831907aa15d46618b79157a34d45dd8bb516c22d7434d8859099a11340af86111b32327c28f8d1119f2262c3cd88b30366369c6b681350c7a3acc32d8a530fce076c5b686ac983f2ee45da875916e22f5c1044e1d96f22d8c59a844d1d161d7401c86910a5a160404d86d9166e22cc3cd8e1d1a22260430884ad1bed38765bf8b7d16f620dc1908a2f066a1e1c55a81b311aa18f444080b31ad936ae67a8bbb176a0504667884a9c4b195c1c94d17966e2cd468b4dcd9a161df2607cc0f0531300e66d825a9a272c4462d8c6b1a25343e645811115e6088a691cd090a362c6c3724c1b82260ddc22b81351712306c5aa81b317122e1c5c28b7f0952348c6878c029837309460d4ed787e61252758caf3191621e41f987e90446396672c84229d532d8c1598ea902522cd459b879d1d6230c476b879b1a223732758ceb10de535c60788d709d2b34246378c69148130a655e82129cf3283473c4c43991a2cec3778c8f188532ae3c28cab1371399673288b3166a397c61c81650cae0e4c3de883f080630d45d28b9f18520ba417d83d31d2a30ac7128517071e182c030815108e615443ed85dd03f602cc44088d50f0e28bc41b898111da36ac3d7881f006a22cc59a8e5f1872059432b83930f7a20fc2018c3515da2e7c71b815717423a546158e251c3a145c1c78ad7147939964598b351cbe30e40b2865707261ef441f8403186a2bb45d28b9f1c6e055c61482e905f60f4c5d08e951856389470e8517071e182c030815108e615443ed85dd03f602cc44088d50f0e28bc41b898115ae23b45888c330e561ebc40f84b71479389617081b29d2b2cd472f85f109320e24068821d030a0b5c0118c2905d20bec1e988ed11662abc55a8e9515722adc71b847b186a2e845cf8ba517462e6c5f18b5116a62d5c51a84dd13ee19840d98c39056612a43c58a3b0b8a03644c280f10eba165c0598e251c3a0b8474b85a11826285c2f386ad152a39945d18aaf156a2e7c5d08c391c3a0b8474b85a1142e179c3568a9518d23a54254878b1476171406c898501e21d742cb80b3110223543c38a2f106e260462d815700ce2e945768c1f1872316c3a78ba1173e2e945d18aed152a)) (q (ReplayFast.packedGroup 6 0x3c5e67a80049e2b33fc1ae4f1399de12aa788ccef10113c3e67788dc9e1b336c4ea4f0b99ae153a784cd010ce13c1e63980bc9e0b33e42fa4f0399f20942780ccf902ed3bfe55f885a9dfb335c4334ce199c223ca77dcce10b353be666d881a9def342428d4ef599ea13b2779ccc303b53bc668487c29ddf33d44254eed99ea0572775ccf506613ba667f86e09dcf33fc4354ee599b610ba771ccdb01313b8667f85149dbf33fc51c4edd99ee233a76dcceb144d305e67582149d7b33ac0264e8999b619ca6f2cceb0b612a1e543848e9d9b34245204b1396261d5a75fcce102d52fbe68486429a4f342406e4ed599b6048a6a2ccdb05ed354667f81ea9a9733fc2c24d3d99ea070269dcd0906c13b4667580969aa733ac2164ea599d626da76ccceb04b1350e677845e9d5f341407e4de39a0a15ca5f9cd0b07d534be67f86f49b9f33fc0134da199ae097a722cceb0f05308e68287e89d732c4444d4db599ae253a6a6ccd70a25309e66b86029bcf335c0c34d91967a2062711ccef018937fe67786289d8b33bc4b74d7b99de1eaa652cca500f1310e6758738971b2cf45244c2599163092687cce51a1d3b1e7548ec69bf72bec58f4c29960a30a274fccf51d3d3b2666f8ec89ccf33ac7334e0f86a6383a6b2cafb1ac930fe6728c3e9b3333d46cc4e7b9a1239ea743ccdb195532865b98ca09897316c6254d59991a3562742cd091d093ade66d8eb695bf341456f4d579606355a749caf10a723a4a6f4cde907f9359e67a8b0716160e4462b855898432b5c6428a3c9863057c4a688d49b6f13243064c2599ca017413185c09b5732746d54e97980216845b18e9705c206ca602cce110492fae67084ba986736143ae88b303f6165c2ee8c3317d630143ed8249026a154461284731b6e06ca74dcbd711f930164598c050fb63a6c4034c2d985a0e24354846f0a920cd46c68c309d670e643cf4d6d878e09da60ec8d915e639d26e4c7e11c013ab612982cf1bc135be27988d50e821e1a540ccef0229350633082c1092235045408a7d1add35066a08eac9cc31ef441f84031cc13b0e0118c2b85ae2fd60c28deb843a36c66d880d1071237ac1748bf5093230ac2f84d739ae622ca60fc38908dd36164598d85183537ce6f986c711d937ce4d78df29a231b64544c09b1aeb1604622c52d1d031a446adcd5b08223a0261cc165187730ec61c8d17188930ae68b83349877363461c4df3876a18e46f981490db2026c2c0852d0d2230ec5aa8d5b0822073c4c280d90b8a28ec3c58113185537ce0a486d90136160429686911ab610440e7898501b2171451d878b18360cd40a486d901361604296869100721d746f98d7505fe06640f389bb09b20d5a6baca111ae930ee0d98d5b0822073c4c280d90b8a28ec3c584a9187609245f588b31ae60f742084d5b80721d741ee8df2982b30543ae859716c20aca60acc1516a6356a60acb5f036537ce74582b297d734d41594b5d96ba37cc5f54b5d96ba0aca5f5cbeb16a2356a5f5cb5b036530366068bea9d6b369c75a85a09b4f369c60a8a8914fa30626d3ca851bd227da60cca3517fd30ce5b182b29d172d8c7454de99bd230cc0708949073930ce61988a510fa0382619c00112c20e726f4cde91866000430c839c986722941b680e09bd303840c0839c97db338416e89329c7f2bc466f8ad712da31e42e34df79a020c5c41987fe9c3b34241504c019a6a09245b08b5d0d82285c49b8c0113ed37865d08de116c63a2c3ae80390d2214b42c0809b0db22dfc70e8335064226046fb84ad1c7e1c7c1cd88a3140a23b45f682e91bd215244f98a2f0f0e235444080b303f624b42ee844f06de042c12e8681178e30cc3958be50b9e0c641ea869912962de45ab8ead183234d41248b6116ba1f546458da716c63a2c0fd892d0faa37dc25688ed178e30cc3958ba51a22184422682fb07a61ebc6458bbb176a207c0f18b2b1602307c7618b471b92118c0af8c1d1b3202c467c83ef1906146c4eb80749b93207c5dc8bb50eb23804678886f1b921cec11d4da78f360bec45983d30fb61ebc2a8847302a206cc03084a91b4e35b430581350c7a0b8475984a51842285c2628d6716c63a2c49687d510f22e9440f4d679a1e31cc6b38c8119061eec0588e8719360c5c40f8673160221541ff84930d5936565ab8ead18322d8c25481b29d0f2eac6b34c1f99f603dc6ac8c9502bd37865b18e8b0eba00e4348852d0b02026c36c8b7f1c3a0cd419089811bee12b471f871f140a23b45f682e91bd215244f98a2f0f0e235444080b303f624b444b8bc718661cac5bc8b6116ba00dc6f08cfb183e3a1c6ca8b7f11da2d8c745875d00721a44296858101361b6470e8335064226046fb84ad17da0ba46f4854913e628bc3c388d5110202cc0fd8e3f0bba34d45b08b5d1bf63acc09a8da7036537ee7438b7f17ca173c18c838d11da2f1c5b18e8b0eba00e4348852d0b02026c36c8e1d066a0c844c08c330e5637dc2568bed0d020ba46f4854913e628bc3c388d5110202cc0fd892d112e00dc6fd8de1183e2e341b7869916f22d845ae898b0e3e310c22686111a221e6c17d83d30f5e207c0d98d7b0cb63b143f38bad0d593b1667d8bb9176a009c678860f0eb22e6c47e4d958faa322c6ca8b631d1607ec49687d511da2f1c619872b16c2) (ReplayFast.packedGroup 6 0x2c445e98dc29c1b016c26e891513ee0f8c706505b80b6137448a86ad007e3032767ccdb196a3b3a82ccc8b19ca0f3c2e04e799a0a2cb473c4c5f98be172439886ca9b732cec0a789d31b71415e62f80d512061b2a82acc5f137e16a43654ef3957a157c1638ef2a0a7317c34480490d95414662f85d307da1b2a827cb3b102a12bc6dc4eb9957a20544648ef298bb31740de8eb8a09b2cec08e8db8a0972cec1788db8a0932cec0558db8a08f2cec3438db8a08b2af43f68ef2a0872af407f8ef2a0832af424b8ef29957336c3b484f719553aee3c78a9d1d75398e6728e629ac72b5c57c8d62a07f2dd466c82fca07b2dd466c8126a077341c0c7503999d22edc13a503795ae337c3a5503595ae337c51e4d379602339469b503399d223ba818cce701d940be67385629ba32c346e84e3d961a38f2816cb0719f614fa815cb0719f625ca814cb0719f60dfa813ccd9154622b2812ccd915461f42811cc8b19ca1d1a810cc8b19ca017280fcc8b19ca0ffa80ecad719be28f280dcad719be171a80ccc8b19ca088a80bcc8b19ca170280acb7519b212e2679ccf3178215725d9cce5176606ba651cca319be2622809cbbd19f61d9a676cbb919da2f0c3dc5011977233b45e1828e954f33cc5538a02a01f016c26e89150d823832650cc590bb63282663cce7176a331a664cce7176a332272ecb0d1cb94036577876f02fe1e02805caef137e14343c0500995de174c2fe8780a00f2bbc4a38780994b2c440a7892b1949401658884c90bb23292801cb11073208fc6525001962220543ad8ca49fff2c440b18ca4987322cc0e48c390cae1c526b8c8b31ae20722712c8b3187238926cbc38f1b2e100c28b4d21871e348406c85c49b8f06cc6e3863c9cab39540d94e619cc206ca7fec1b305c20dda7fdc1b3095214da6b9c2990f7618942624c1385321eec3d28c129be70a6431281349bb30bec22680b10f3637646f9811b0a7937ce4178df29c530bec714881e9c97392c17d4e5185f60dec1874d7d87b200dc3f78896983f0f6419a8d7d183d31161ec80371afa1c226bfcd7f07b136266c483d895130cd42798a8913e601526d7c335006e36bc2374deb866a126460f4db39b660cd2688cd1106420cd26eec15f047637ac6ee4d759aea09740af4dc582be37ac6e24bf597ea19d411d4e39847638e46224c2b85661d6461583c71ca13b0e15980751d86258c0944ea385661f547518d729b530acc6d481289ff318f408986fc9fef00b431e4ff5889a02c430888109bb7376c2264e0781621e6c70388109cd339a40584db19b6216ec2794ff38e8213ca6b6c75900ea30ac6b64ff18eb2293c0594e819d020dbc3ac4ddf80ea377c6ad4bf191da207c5f885a29b7b36f44764fef91da01140464fed806e12643844e27806e232c44b4c3b9876389a575c76f0ba22baa625c76f0936312a7f5c76f081d3fa63b784229fcf1dbc4204c718b920eb46384fe58b92040c6254fe38b9208b27f0c5c9143d3f7e2e486d49fbb172403b4fdb8b9209ca7ecc5c9046d2f960a7884917c92f3e0a78565179d38460a78e109faf053c34e4fd5829e29da7e9c14f14853f460a786209f9f13240e68bce950f13244d38a86992f13243db8c969f9b13242ff4fcb8992223a7e4c4c9077d3f1e26480329f8b132422a4fc38992116a657c39900fe32ba7e0c3990f993efe06a896b1e0d3ef606a88bd18e13eee06a815b15d52aee06a8863157530a606a831b18513ee606a82cb18953ede06a89f89f6b03543584fb381aa087a59cc9bf11562ce27d8c9bf12462baa6acc9bf09de35627d7c9bf04993eb64df86ae9f5726fc1944fa98abe09146574fa78abe1ca477f4fa58abe10745434fa38abe069c64b4fa18abe09f27cfc55f12cd2e361dc801b17193e761dc85cf17c93e6e1dc83451dfd3e661dc87e3150d3e5e1dc80e49b231a2417a8d9096271a242ea8b129f2b1a2412b8aba9f271a241bc4f918d1224327c7c6890d1d3e36344840c9f171a243e04f898d1213f27c3c6890af13e162e983a116713e0e2e9801118e13e062e985fb15753dfe2e982351ab13df62e9890918513dee2e988cd18953de62e98a5e9eef174c3e44f758ba60a7a7b9c5d30d853dc62e981469edf174c4cd4f6d8f7609fc1844f6b8f76115c2624f698f7627846094d4193ee1ab41f1816e9c4327dc3568e211a813d9e40a899f195d2e2e40a829317153d9640a86a3192d3d8e40a84809ec320540d44f5f84e236427aec4491b213d6e53c8d909eb321346ac4f578e3e35627aac0e716713d4e1998b129ea315545894f4f865a31c27a6c23315d53d2e2738aea9e9305146144f4789a630a27a2c83518513d0e2d78c289e83172c6144f3f928a2aea79ec17d15753cee2858aba9e731fc46254f3780ce312a79ac57717193cce1978be49e6313ac5f24f2f882a32ba796ca1d1dfd3cae0218efe9e5325fc5c54f27857e2a1a792c633192d3c8e0ee89809e4322040594f1f916e154278ec11306ed391e22b81349a4328ec6904c0d8a023032706c937181b107c6064ea199ae1a9c233800f0a9d344e6898ea09843337c6104e7199fe39c271dccdb1c7538b66758b1117b638b273bccdb1ced39f666b8e7c9aab335c6aa4e8f9a0a3a3a726ccdb1c9933be6778e0c99eb33d47234f1b99ee204a78cccf70b1d)))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c421882ca2572d8469a8b572253350453f8a83150a416a893c00d21793f1648d8fc4a24b2f1c85a512385761cec6a14fc59b7e3f145db8bb516ae399c64ccde5060e3262890cc3d07f23a2c6ba8c312147428c6d9511f95ea04ac613511d95ea446e0958db49afb17c488c8bc71af944667458d471a223b2c85151178a9a3cda84fcbc7213d44565878d7ea2273c347ed883aa2232f6c0389004a21f2e0c5c08f64a21b397c2f8510b9a2e17c2884cafd1602419472951078e9e2bd47a588171bcd441677990e2a20737d469c4ebf94b63afa880cb7d16f6325a82fcf6b20be304a87fcaaf156a371c60750fd98e632e465a906518722bcc87dc3cf2031419661d8e169f3b2e147ce50f99e3a43e45ac8d251ed63fe44d59064a1f33fec72a8f6916f226ac60750f78d522c3c60f8d7f1b1a17c287acf8b174a2fc27c5c87903c63aaa553cddf1d961aa46d983f91866368c6cf4f03952a29a46aa4f179c563c5c7818477068e3e2c5534f039c563c5c23b8f02a1e7310482150dd9b8e303a5f4c56d12360abc60b8d99103a362a6b5cffb1caa2de46074d5b9ab600342a68d6a989331246ad50e596ba37d475a8ea321ca432c60a8d4f18322d645f48d391b052fa654a8df51ff62e7c5f48a9509262364095901f21ba0c925f4ce5516f2303c2108d391a4231fc81083251fce2fa2878c35b180941ce7fe9072a1d73f6c76a8c71072e43aa877cc7f203543b66fc8dbca1d70f048184be99d4e406c3cb8efca1bb3a9c77e50b3992a42ca874c833041e437e6188ddea0e3320476a50e59866305469290e5140a0c947028fe71d4e34e46c190711ff641bc6dd8e0b1b66437c54b8e11173e42fa86fcd251a72360c8378f1d1a7e2de47fc90df140a053426f83251fce3a9c7d6867721d2320c69c8d831a4a3c7469f8b791ff22ac46238ffb16aa3ad454a8e0d21ce2e7c85f50df864a3a9c0958efca1cb43946928d391b0641bc8108c6718d2437c6c1906f20e23c745bc8d3f152e322c08f811112ba3bf43a18a311f623df45a48f84a1bf23647fc50e5a03e41bc69c8d829ecf16647064e119dfa1e5c657cc7f203543a669c8d831a4a3c7469f8b791ff23fec8388d1120de43a46928d391b063fec8388d11214e38146fc851f1cd23c7469f8b791ff2330c7658b97172641bc6358c7318ee31fc6408d71217e3dac64d8caf1a2a2ccc70481191c223dfc7b38cfb1936118c74090e521bd3d9e6ba8ccf02823d9c86e845117d242e2874d0a71c0a04ac77e8ab116aa311c7c38eb515b22a5470688d907a2078458c8a291d92372c5d590bea1cf068480d50e596e23ae2708cb2b174a372a657cc9b214e38146dd8df90a3e39a46618b9717262f7c59d8ccb1c1232bc5d58dcb1936429c6fc8b971726384485486e70cb6373c67d90431542368278fcd251e3e363c8718b791b8d438e7fe8d3ea1c30c5c5198119059e42e4727894b03763b3c5fd8e1ca1bf114436e90b8a1bb3d9c2a98e1c9c23330c7348d15057a094c6658e11195e412c5ce9044a0df3c746928493084241ba86dcefd12ba407a86cc4930842434a86bcda31e423fc486a90bd186143566d18f211fe2003461850d39fee34fa867cffd219d434672a8ffb1552303a867cc13218e3da2866ce4714b23fdc5548df2a19729fc54190c9946a403a863caa91b8d34466a38d111d9643167908c32a18728a435c8c22a18318bc6ac50bf9a72348285eca9d18ae3cda616c6a9185a345c70550bb971a100477350b9972e2e5408c8bea9c83147c72050b7979242d65878c44a1673c5c67a8477154d42be848909b215e394a858cdbb1a72381469090af82ae38fa856cf1d215734e46c14b5996aa369c5ac8a7f1506403a854cbc90be235f65878d7ca14f2f2484f50a596aa351c6888ecb1da6428e790908ea13f36f484f506d99362de4601906d211542865e4909d213f2c3c6c4509d9b7a426e8318df8a12f3fc45148e78a13341ec52c8ab7156a2abc84c909716b142667fe8ab5155e41ca84bcf6b1ae62de47fb509597f201c42b68eeca1272c34583906b1fe141ce7b48c1316f2371a848cab7156a41c48488aaf16f2303c5c08ab71ff641c4839509196b23952847c1fb1bea1774846cd9320d1422e64d8e88a113372c725907fa0fe3472843caaf181e41ec55b8ab51fee34fc6008b591b52371c2ee8d92a10b41ec55a8ff71ed23dac6e38c0120ef363c6d49076a1072cdc59a90819cd2385483fcbdf1a312d665af907296a730ec70b8d8f156a2abc69290711b0634e47368ea920cf419c6e34e219c422d4c35686c102dd2d4e5a98b5917fd41f67fb8c12a0f738944038e611b1e41e675490778bba385a83acab7155e3aa468f85dd1a82385c6f98d8f100e2962839cd4f1a3d41c66928ab5155e3c74837d0651ff141b64ec903ca0d705cc574893aa0d32ad45578e96a0cf3ff4832cb791a7d343655c8ab71bd21d141108d0ca0c72cdc59a851f1ba541868308ab7156a2abc7fe8dc717062e045bc8c191a7e353a830cab7155e3494607905f96fa2dec6a78c18a0bb201c55a8ff71c8e2adc7108d411a4a347c6e34d31957a330c6984c0d80b6137448a89f70d5a09fc4158721181935865888ceb1ac1343651a805b1a1939d62f48cd715fe39d472d88669d232f6c5888e909c2733ac5888e129b87) (ReplayFast.packedGroup 6 0x392c7c5902118fe2e7c6cb4b41862e3672755caf51e42387c6c68c3d07f2368c6dd8e0511461d3c678891b10de367c70c88230e7636d45748a0d1aed2d3657b8e1f1b76381445187c51b1a30f41fc8e4b19e221bc70c80b50e76175c5068d431aee2b7c5a68b411d5544be1b1912ea3d3387c6c68c3d07f2368c70b85dd03f63fc43f08b7117722ed464d90411f862e6c10451e7884e141c8b251e599123b528f1d01723c3257477e4fc59f8a170c77051c39602470a8efc6150dde3aaa8e8ce1f1b7638144518eaf1632378a7d0cb2d1c3e36ec70288a31d5e2c646f151dd9b7e305a8d3c5251d5d447e7028cfb057a03dc68e8c31166245b28e7d125239a387c6dd8e4b174a2fc47c58ba120c9475e80b8c671e9544b65b887e1225a3f0c82051cd9c3e363461e83f91b4636ec7028a050e9e30046928e8b16c62ee45da8d8f1ffa438c7238b792256371c8e691d722aa2bd409591cf19b6447c8d38cf119f22e945f8836323ba1f847008fa11b3e2e848e851dd9d163fc40fd8ba11cd9473e5b18d8f1ffa391c8958e1f239a475c57a8dbb1c0a28146008d2521c62de46e3915511461d3c6c68c3d07f22ee45da8f6b19362e945f891cf16e21f8488282831b920824678891b10de2bbc8978ddf1a9a38628edc4270a0e37828ebcd8f16c630048eb90e2984324fc4d88de0a39b363c5b18c011a4a438c5bc8dc71ffa391c8958e1f1b7638140ab874f1b2a473488f8ba517e20ec46108b9f1ca547366c78b631802438c7fe8e472256387c6dd8e4b17722ed47b58c9b239a2e945f88f8b239e2dc43f0910505062e6c1045191a3223b828ecce3f1ca5475e6c78b63180234945bc8dc71b7638143a78a9923ab2bd48e9c12b1df947460fd8e6ca39f363461e83f91b463a2c7f881fb174239b28e6ce1f153230045b18d8f1a4a438c5bc8dc71b7638143a78af502563bf28a7cc0116c6438c7fe8f6b19362dc43f091050506453a8e5ce170bba07ec7908ecb1b662f845f19150a393385c2ee81fb1e423b2c6d98be117c646fa8e3c0c916563d5a8e2c52707763aaa8e1cc812309431671c8e192189454e5578e170bba07ec7908ecb1b662f848a951c18c5e397a8dfc52707764542844d119213e0da43fc857b2111454e5f19152a147459c8cd4e398d520fe47458e391c32428a8dec197199636728ddcaf319024082677c74f15ea2a5c77e8dbb1c96281457a8ecb1d0225944ae8e39203e33bc8dccf8b17e133be54b8aad155633542cc8cef044233ec6298f40a34f2acc558874f045e469c77e51b7a25604ac3a78c26a36b31543d88f40a367166473e51af96fe46ba8b1ce8b180230ec7368b5303f63c847658db316fe458a8c1d1832332385a8d8d18114b22d8c7238df31ffa2dfc5bc8d8f1fee46be55a919aa35b0fbc61851ab989e2a7488b51a9a23e3a5a8d3ceb7152a06b411051a5a0ca363a8d1cc5120e146867658e1f1b763814502822f1b1a30f41fc8e4b23022964267850907de36747f98c311906467c57f912b1c8e3db47fb889918a235128cfcc83184a408468c801d1cbd46765c2919b9b66385c8cccecb0bba3c840fd519799f615b47a08c551ae944d65b18e471c2e44d28c7cd95176e2ed460b8de5142a34048c75169940a2bfc54b91692041465667d856d1e8231546184fa1976e2ed45ab8fa09a6b36ec7028a051c962aac6008b611a6a391c7b58d41189a320457f8a971e8240846128b431d55464e34c8d2d1e21464669987489b0336046cc4fa185063e840604c9983c645427d0cfa11baa326460b518f9ca631fc80e518d8e9e2bfc54c812b1df9462e6348f36a2df2ee45da916ea3133eb45578c4d19023df48108c2516862ce28c3d119213e37e46c7917b140a461c5769020a30f31fc5cf8d96a30b3e2c81051839a2e36346d9518196c63894730517f9b663b2a8bec527077623448404d4d8e763aba613cc2715ba35328bdd119213e381484d8dbb1c2e387c2ee81fb1e423b2c6d9917997c22f8c7205177952e36828bacb2d1aed45ce088901ea2e318bc8b5516f9c023fc28b6cc951ead45ae6268a9f1e8145a66348f40a2cf2f8c5f08e4b22cb457c68e508d980234945b19160a2c7458c5c2908d1b65458e6008d2516c6385c6c791619b8e2aa48714e159c2a39a48afcb331a31457652c8d731ed6456e5548ff698432bc46105159953e279c7a0515781923d045748f56a2ab2bcc46c901ea2a715ec1b491519a3234528a7cbb9176a2f5c416514d82ae39ac89f883b2041452e59691498e7635da8a3cd2b182d45160958c26a287385c2ee81fb1e423b2c6d98b09160e373a8a0d119213e426c898513f8a3e15ec1b48dd2a27b36ec7028a050e9e345c57f8c011a4a2d8c89e8dc71b1e385c2ee81fb1e423b2c6d99137203e2574613513d8e9e2bfc0958c26a27734746ce87791996079489cd04f0aa6349a89bce1f1b7615ec1b48eab1c9544c65bf8e051b76385c70f8d698bba36cc6b481faa0f7446484f8c0116c62ad483d8b53210a426c7fb8c810e9e2814723912b15fe405c4ae8c26a26744c489951359b1e3ff2899cb6316f230046928dc71c2e363a898caff2232427c6008b631c2e363c7fe8f6b1902447c3a786db0e8638147d68c25204238d40f18ba51b9544be5598ab116c22d5c6ab8e0d03fa309a896cbb9176a)) (q (ReplayFast.packedGroup 6 0x326c18b8d3096832de45b18c011a4a346c8f690a31b1e371c7fe8e05140a307457988d91ed6405c64d8c83168234c289bcaf918fe30928c3c7e116e234c26f0c7790fea37828bbcc0116c63ff48718e4722ed46566f9912aa3db2e8c5d091ec9d1b3a346c751eda3da465470f8dbb1c4a392c5b18ba517e24714373912b1c8e44d47fe9187187547b65d18e1f174a2fc48f6913722762e8461d51ed95ee465470f8dbb1c0a228c72591ed0222065468c8e8f1cbd44de89b8ba1227934b6620908aa27b2af470f8dbb1c0a1d3c5b190651b1e3ff472391a9225544ee70f8dbb1c0a1d3c6008b63226a385c89d8d8f21c544de5bc91951c3e36ec7028a051b1a460489b91551fee391c89e912aa327363c74b4eab9de612c28dcce1f1b7638144518e4b0c1e471457b8b2d14523aba8e6c8231b6947b68ca8e1f1b7638145029137203d47ce15d8d42a32b2e8c8ca8e1f1b7644948f991e71d1647b473681fb1e42473461d913520ca363c8f78bf1237244ac7559192a3eb47d472551959c3e36ec89291f323ce3a2c8f68e6d03f63c848f78bf1237247346c68c3d07f238145dd8bb5153e46d48d391951a5a30c46ce8d99059e094c5f28120a25f323c89751f3974647cc67c8e1f174a2fc48e691251b763814117874f16c647948748e1f174a2fc457b91b9239a44946dd8e05140a38947258c6d2326363c5cf8ba11b2e419463f9184a3cb3c840fd85dd226a385c895913b1b1e0d8c7fe8ddf099e20cc8f28d9ca3272af46dd8e050e9e363461e83f916c62edc5dc8bb51ffa4234723912b22762a5c05191951c3238040998609232543a68f98e1f174a2fc48e68dbb1c9638148da90e923822eb469651a79c3e36ec72591df234d47ce5d191f2a3832a7c57b8a051f16408480f8c6902223d048e08d18a3e7387c5d28bf1237247348928dbb1c0a1d3c7258e8b23e647ec8f98e1f174a2fc48dc91cd224a363461e83f91b76392c7028b6318da464467d91950ada12345748a97186234748958c951c8e3d5c7fe8f8b1b1e2e8483251fb9e4207ec2ee9135225644ec54b8cf1232233ec2468f411a3a31bc5958f571f162e847365177a2562c0c0c69176a3232ee45da91911c0131b670f8ba517e246e48e691251b1a30f41fc8da31b763814451874f1c962d8c678891b10de44ec70c8e47226a1cec7fe85dd1b1e07ec6cf8a0d15be3e2c5d09064a3e7387c5d28bf115ee46e48e691251b1a30f41fc8da31b763814451874f23e644d42ee81fb1e4231b448d886f1b3e386439d8e78a1d3387c6dd8e05239a46d48dc91250e9e363461e83f918022d8c8748cf9239a449470f8d8d187a0fe46d18dbb1c0a08bc3a7918114b22d8c399820f07de36748f28ffd1b1e385c2ee81fb1b3e47e47b68c4d19123b52874cc311e4207ec2ee91351c2e44ec8fc8d8f03b243a47fe916b1ed547e6895826b227547966008f6b189a47928fbcaf3233d31b66dd8e05236a2a7c6c68c3d07f22eec5da919518da30c28dcd1251c3e363461e83f91b4636ec7258e8b2372342c8f391ed1cda07ec7f891ef17e2469c8fa8d9ca3732e8c8dc51f5859e094c8b251efa3de392a696ccf9239a449470f8d8d187a0fe46dd8e05045e3a2c6008b6320ca39b46c781fb1ffa3c846188733041e36747b58c89189a3b52746ce8d1c2d31b67708dc11b3147668ec8d5ca373473455e91251c3e363461e83f91b4636ec702874f1d162d8c5db8bb9237231b47f88e8103f6177489a8e17225644ec6c78af51ffa42345d28bf10146386409986091e2234b42008ee723ea2e8473651f5a39a449470f8dbb1c0a2814725919f168234d2636d1cd1c3e36ec702874f18da2e945f891f3226a2e8461d51f3a256063489d50f59bda3b9a636ce1f1b7638148e68a051c962bcc6368e5f1a32044487a901ea373473467891b91c3e36ec702874f227644d45d08c3aa36b2a7c8da513ba2562bd48f851b9a39a387c6c68c3d07f2368c6dd8e050e9e2bcc8f891350bba07ec7f88b631c8e3ff470f8dbb1c0a28147258af3233e36748e691251c4a460452c8a9f18da397c68c8111184a407c6398c6918fe32047a08d971eda33ec18b91b91a3a2f5489d4c6d953e2bcc5828a050c5e2cc47a08c6d18d23d2c08f9016a3e345dc89551cd974647328f7c93f136245928f6cd0b1c3e36ec7028a051c962bcc8cf901f1b3a04441678d18a34331fc8edccaf015a405a8d3cb2d1c3e36ec70288a315ee430a8e1c9c3082e3d6a8e7cc91165a118c897c6ef1ead33d64c18cf4a12f387c5f88af71b1a30f41fc8da31b7638144519096a3d73e2c8aa51cda24a460452c91cd23d6460452c912f239e44948e68e1f1b763814451874f23862a645d28af517e2063459691a71b69470e70f8dbb16f2381450291812256391c7fb915517424192897cdf322562a6470f8dbb1c0a1d3c5d28bf1160606346d051eba3d644bc70f8dbb1c0a28147258ba517e2470c5d09064a25f47a45bc8e1f1b763814502918118023dac7fb912f1a16476c8aa9064a25f460452c91e91eda44ac57a8b7918023dac7fb8e1f1b1a30f41fc8da31c2e17740fd8ff10fc23c846dd8e050e9e2e945f8912f1b3e246c7e28cf923422e8483251eb9be644ac6008b6321c62bd470f8ba517e247ac5d09064a3cf479c72551eb9c3e36ec7028a051c4a) (ReplayFast.packedGroup 6 0x309482c91530af642046c78ffd211a3dac5c28cc11b6644847658dab02823c8425881fb1b36177477288511ab941a68f68c212232427c8c6918114b230045b190e31be6363c8518dcb20d2255c5d1912aa0d347b48c6918114b237cc8b18af30e9e41a45d8912aa0d32a646d04c21a232427c6fc8b63184241a4702917b1b1e3ff47238ba51b9606345d1912aa0d347b46109069031a458c5808b2d140a446484f8df922ee363c8988aaf23d6408480f90c10222472a898d18d230229646f98ba3225545de8f68c2120d21e3c63688df22c62c043a78cf1231a30045b18ffd21c642348bb8b85226238e44e291c1236a47b45c2912102ae30045db8bb902660fbc7888e7104d233ec6ea916b231e3daa8e0cd7d1b7647047254b4198d240828fcd18d23da458c35483f91b4646048438ff723d64552834d119213e47b48348d8f21462e946e55069a3da458c5798a0502ae1d3c6108cf1231a30045b190691ffa438c8468e47236a2e1489891211b662e8c89591f9022e31b471c8b411afa36ec69a8e4b189247dc8c78d9d063a34a46d54b41970a47b48da912102ae30041f781331ce233ec8b4916b1a163dac7738dfd231d308688c909f1bf246348f6916318022d8c6108b4122f6363c8718a9f2232427c6fc8dd316022cb46a291fb064a3fa45148eaea3f72a7c6e9851f1602477c80f8c6902223d14704862f17be3452860c62f153e31ac63490c11e8935166e98b0119163eb47d791df203e3abc63388e91f61479664090169683308488c909f1bf247b45a08b85231a44d48f28ba3225547968f6874f22c62c0454c8da0a2632e148984b41914628148f6916316022cb48c68c8b0d520fe46d191811802421c8468d8f23d6455480f90211d5e3fdc63388e91a7e2a7c7a551eb83c621e48e54c21a232427c6108e05174a372a6e4c7b118aa3df2898d069233530865d191ed22c62bcc8c68c21170a44d43a7912b153236828a1c8651d0d37864d8893f22a144ce5db8bb52265428e68d90a29ad32adc8cd5135a30229646f99135155e35a2610d119213e46348f686a907f2368c843908d1b1e428c5d28dcaa3e344ac57f91f0a32f2ef46d99196a31b47b48b1918d18422af48d88de122861b9c5d1912aa28730843fc8ba32285378688c909f1bf247b48b1918d18422dfc8bf8b7116f230046928b6317722ed46f08cf1226233c461091ed16fe45fc5b88b79230230045dc8bb5045e28146e48b7116f247b46008d2516c6346c72590a31b1e371c8f591551afa342c5a04dc99b7635f43f08dc905063bcc62c8c9b23ca363c8d78ff71ed646ec685919119f241c2898c51f1c0a426c8988dd31b76363c6be8ffd1b8e1f846e49155050634cc41d8ef30e923f6c7f18c59193e326c8908f6b190235147568e6919220b346914d45a3da45fc8c88f1519f212748fd8d449bc3446484f8df923da458c8c68c2116fe45fc5b88af316f230046928b631bc2342c8db8d0b2232427c6fc8abd16fe281459c8e971b763ab46be51b78a3e381484d91311b76363c6be8ffd1b8e3ab43f091551cd20c9441d8fe91fb644f41418ef318b2327c64d912121d23daa6f0d119213e37e48f69163231a30845bf917f16e22bcc5bc8c011a4a2d8c6f091ed22c646346108b7f22fe2dc45798b792302300411788a3167236ec6be87e1236e46bc7fb913d05063bcc62c8c9b20f63dac195919323213786702909b226236ec6c78d7d1ffa371c3f08dd322aa0c9441d8fe91fb644f41418ef318b2326c83d8f6b065632048c88cf91ced46a615d873b016a35ea8fdc8991511374e28f81e310f2374a8c9ccf920e144f65bf917f0fc22dc45dc8bb51b92082448d886f15de31b471c873b141a35da8dbd1ed157a46c45bc8c011a4a2d8c6c78dc7174646da59ccb79157a2e8c59c4c21957a446484f8c21227a381450291ed1a36397c8c9513d974a372a610caf3184244f467891ed16fe45fc5b891fb174a2fc45a08d7c9d2f2bcc8f6915520423a5c6418d8f2106466a5a0c7e11681450e5bc8b631802349488c909f16fe2af48a1909b2262363c6e39155064a3a9c8f691b1235244aa8a1d1ed140a262c8aa8e972286363a8c9d1552146464a89ed1ed15e62de455e8c011a4a36545b191fb1c0a346c59c8a052146363c6e388d9227a405a610cc211afa36ec6f08e051c9628148cf51fba232427c5d28dca96731d3c8f691b122562bcc6008d2516c6346c8518d8f228a371a8bfc6a907f2368c7458ff11d02423c8bf4de19b762fc46f08d9c9843342c88c909f1d5a30846e58e051b3a28146419020a31b47b48b18b392319477e28f8b01204230940f18dd2a30b078c43c8e34a0f747b455e91b122562de45bf91630d520fe46d1907aa26720cc60b4b39a3da2af48d88b39174644aa8cccb01140a228c80f81951d5d2ce65808b2d16f2446484f8c011a4a2d8c54c818d23ae426c8988d8f1b8e44743a18fad22aa078c43c8b38a3af322c3a78a051b6a257440b91d6a0f741ec6d991992265463688c909f231a2e946e54c6d8d520fe46d18e8b1b3e423c55350e9859a41c28f2cc011a4a2d8c7fe8dc7183a3daa89ecc7f1752394a8c6d1ed22c647b468d8b7916c6300469290a31b1e371c7028a05157a46c46ca8af311b2405c63f8e53231a2ea48954e5f9c960da42bd907ea277))) (q (q (ReplayFast.packedGroup 6 0x40b48a984931742458a816cdc71b1e428c6fc918322f611ec8168d8f2232427c6fc917b0e9e2bd46788063218a208c6f3502d9b962cb48f891c91b1e446484f8df922f61d3c57a8cf1147e43144118de6978f45747b58ffd1fee46bc6c751c9a39235f2733caf5153233c488c909f180234945b18ba51b5736ac57a8a9922a6446484f8aa915661f9c6aa874f0db61d0c5188e051f223ebc7b98f791b9628345968e671aee2f1c8164dab9b8e363c8518df91b9645ec5968a0d0e9e228c6bb8e8d8a4a379a84bce1f1b7638143a790971d1a36aa5ddcbbb176a03dc1078d989b5730046928b631ffa371c723912b15322bd46aa4bfd86263d028b4cd9b1c99466e5bf8ab9233547268e48b2d11462bdc5148eae98432bc42ca8ec8a3db2bc4689c68d1a25309e5dc8bb508362f744164f099d5e2c646f1519d990a2bf4225901ca2b72d8c72391b122b63ff4557919d1b1d2a260478ed49db33b6411e8a889ccf1d0c7d78a291d5d379629383bb1c69431635483f921892f1e39d8dd09797149c1f98eae9ad32dfc6b44bb7976e2f2c5da8bc71b7e3f346f28e67060e3c228c6c48d2099422675c831ca2ef1bbc68e502d849e17b45a182b52059454e5d09152a2b74604723915b236147c65838b0d049d41a66338c651e95454e5d191531b1e2d8c7fe8e4720d2446484f912b23e21b9c8bb91f119e22d8c8a98d8f1ffa391c8959089231a42345c29069184e446484f8df923da30848bf916315e630045dc8bb5140a45a48dd901f17fa33ec06483131ed604448408e01224236ac06051779c0a2e946e54dab9be236aa8f8cc2716c6454c6c78ffd1c8e44ac54b908920d22abc8f6916315e647c48bb86db0e8603247d691731c69422683491ed22c62e948445153a0d2309c5579119213e37e48f6916315e645ec8a98a052042407c6358c690222455c8e55069984e2abc8f6916318422bcc8c68d9520d22e148ce91351b66466467791ed231a41a45c291351e2a47ac6789199184e47b48348b852232427c6fc8c2122fe2edc5dc8bb5152e465c28f8e05174a372c0518e3902661824788878d1a66380467d856d091a448468a8c55192a2cac6148f589e2b2e8c8954cef9afa36ec702874f140a408463f8e53175244ac67791f0a32f2a5c8f6916315e61d3c502901f12ba3bf28f5cba3233247b48c69069170a44d46138aaf22c62bcc645912b23e22a5c36d874314622d047d690212322407a8b6ce0522da34728c8cc670222047c5fb8b491c6946668f6918d20d22e1489a8c27155e446484f8df9184245fc8b18d0b174644ac8cc8a9719e246445d1919919e2309c8f6918d20d22e1489a912b152e2abc6d98c2122c638148f58e4b1c0a342c6138aaf23da30848bf916317722ed48cb8e010d321ea469987491e2a130c7ce8d1917ba46f46dc51eb99de35f28c8cdbb1afa2e946e58dd306c6041c0f18879232e31b484084cf232146668f6918d20d22e1489a8c272232427c6fc916323e21d3c7028dd3174a372a834cc2715522abc88c909f1bf247b48b18af3231a322c8c0908d1fee363c723917b140a41a48958a97233247b48b18c272232427c6fc918d211a363c55790a323d62e946e55199a042407c8b48c670222047c7a58b49239541a688c909f1bf2363c8bd8a0523da38948b18af320d247b48518c27155e446484f8df922c647ac5d28dcaa0d3408463f8ba91b2d309e88c909f1bf247b48c6918114b230045b190e31be6363c8c190a3184e35f45d1912b20d21b9c5d28dcaa0d3363c8bd88a3140a1d3c5d291ed22c62bcc88c909f1b96422480f819512ba41a28fccc7f204141a67578ae91b69309e8c6918114b237cc6138e25180246345b190e31b1e45ec50291ed22c62bcc8348d0b23f22e148cc8cf1180246345b190e31b1e47b48b19119213e2edc5dc919d174a372c1b180a3020e31b471c90830266182478884cf21e941a68108c7f173e365a613cba3225547e6600918d16c6438c6c7917b140a34fc88c909f23f22e946e5517f8d520fe46d18ff1186645fa8ccd18d230229646f99199180246345b190e323da363c8bd8a050e9e458c5798c271a1647b46108c01231a2d8c8718d3f230229648348b8522fe363c8bd87c5045e458c88c909f176e2ee48ce8b09161a2e946e58107210635ec71c81330c1221bc7888db70b863c54773856d19f20c5c89091a31ae5309e80f895d184d46665d1912a9af7208c39d8d7aa0d3363c8bd8a052232427c8fc8ba51b9530de2618f9a984346348f691632232427c6008b631bf2308461b8c2123da458c8348b2d0ff2183c8cc4c378a3e426c8bd913f1b1e438c84689e7170a30dc678843f18da2a7c5b18d8f1ffa446484f8df923da30045dd8bb515e63d0c19284df1f6e3f9c7be8c6f18b23154626915922423dac68a8cd3120a463c6958eee986f279c5b19119213e37e48bd8d8f1ffa44fc84d851f1e862e144f38a9f23da30045dd8bb509be3eb47db8f7d0cee31bc62c8c55189a373c69791211ed633f41778cf915120ce48ac8c371a2a19ac6698d291ddd45de8f8912b15fe2d027a1ca9f15e6408480f8c6b18d204446148f431c6a45665988f5896831d0c5188fad16823df2834ca051842446484f8df9231a47b48b18d951b0630045b18af320d22abc8ac91b517fa31646348c4d2042) (ReplayFast.packedGroup 6 0x36ac5e38d8f22a646045519153118a2e848324aa39fee391c89585e9174241926d5cdab22a646046008aa322a64604600908d1b56454c8c08c011a4a2d8c8a0915316c6449477c8dab22a6309c8c08a5916c6391c7b68ffd23d2363a613d12b0926309c5d08e1f17e21f845b88d8d187a0fe46d18e8b18022d8c8328e6d1b1e07ec7fe8f211ed6326c75690411b3e3f0c5a6916ea24b44943f382c32256391c7fe8d8f174241928a0cff71b8e391c7b58d8f225647a4892850317424192846d08d1b1e45048a9918114b22aa46f9912b092646c28a0cff71c8e34fc895842123612a8e8ad912b1546454c8c08c011a4a2d8c8a0915309262e848b151419fee371c7b58d8f2282460c85188a31afa326c8bf8b7115ea446484f87e1225a41047568dcb1f8631b41b1913c9afb35f42818ba122c52a8e551915309262e848b14aa39fee34fc2108ba122c5469e1718de6a3632e848324ef9a2a6387c6c68c3d07f2368c6d58e8b16c63fc40fd85dd1c2e363c7fe8e472256124c5d08e6c9b57454c6d58ef9157a46c46d58bc71b1e387c70b85dd03f63c846c68c3d07f2368c6dd9119213e37e48bd874f19b6469c8a991811546363c70f9153118a2b2c07d90651f164492551cff71c8e44ac49c85e91532449483291e70fc23e2c5d78aa317e22c0c0c6919d1bce367c5498a8f123608847e29127235946c68d8912b0bd22e848b14ef9a2a646046008ef922a6460452c8aa90ade465277ccff71c8e34fc331912a9f17363c6dd91e7175e2fc43f08e170bba07ec7908d8d187a0fe46d19119213e37e48bd822f1f16336c48d8fc519f20fbc2678c311b3a31446448ef89f17367c8cecd8f1c4a446484f8df922f6055c8ce8ba71b2d36ae8a98c011a4a2d8c6d5915b22563e2c6d5915b2256469c8a99181180234945b191c5176e469c6d5915b2256471454c9119213e466c8ad912b22a6124c8b18aa9156a2a646008b6317722ed45ab8b7f235e2dc43f08d8f1ffa3dac65c8c9b220a3ae414184b113be060c5dd912115da2e6c5d3882d19e2246c4378c6d1d8243146aa89832116015c67c834b1fbe3b628cdd08d1b1e428c6fc8dcb22f62c0c0c6874f1aa92ede7fb8dc71ed6363c5db9119213e37e48bd80df0e9e428c6e5818d16062a645bf919b1ad22dc43f08c9b208637c45dd91211d5a31b44c18a0d1bce42f47228a9104412ede69f84211742458a7c5cf8b1532454c3f38d7d1b7638143a78bb717e22c0c0c68d549f17371c6c791831afa140c5d09162a3a3003485e4bb7a2a6124c5d791629d5b1f845b88c9b2082246c419914f1d5a2eda8e2d153230230048e2915309262ebc8b151c59fee3dac8968d3f08422ebc8b14daba2a630046928b631c3e36ec7258e05114636ac8e28dab1c3e469c6008d2516c6309c5f88b2d031a47446d58e1f234e309c5f8818d16062a646dd8e050e9e35528e8cdc71c3e363c5818dbb1c9647447c58ba120c9471689283590a061f9c6e38d8f20ca2ebc5f88b2d160647147578b191bc5453e67f8833193634c2613d153230230046928b63175e309c42191531552124c8d2914e984f3fdc6e38f6b1b1e41942108d3f225b326c8964daba2a6460452c8b632256391c7b68ffd1fee363c6d58e1f16c644ac7238ffd1b1e385c2ee81fb1e42469c8c08a591fee2aa46f98b711936363461e83f91b76381467f912d0fc22fc48218ef31be20a0c5dd8c31184e387c5b1912b1c8e3ff46c78e170bba07ec7908d8d187a0fe48c08a591fee2aa46f98c9b234e2dc48a987e1208637c45dd8c31225a2fc45668ad115662ac4678891b10de387c6c68c3d07f2368c5b1912b1c8e3ff46c78e170bba07ec6cf89831e4238646dd8e050f8a037c8c08a5916c22d5c85e8c0d1252350c722854712fa3e82613cc271a3a473c6ce91f5227536ae89282c3174241928d3d1a7178e363c8a98dab0bd22e848324daba34e2f1c6c79153230244ac7238ff7118a2e848324e6795ea33c43a6911e978f454c6008d2516c63ff46e38e470ade44aa8d3d18118022d8c8d38bc7234e456c8958a991cce460488c909f180234945b18dab18da2e948b990a31bf2460c6e5917b165a06343a7847b23e2472457a8d54a3933fdc6e391c9239620cc8a98c01084240b469f8cbd142a422c72b9132a3972e848b15173a2a630046928b631b1e371c2498ba122c540b688c909f1bf245ec7128d9702ae358a6d5d1a722b644ac57a8a992232427c6008d2516c609ac5d28daaa34f469c57a8a991c3e36ec702874f1c9630046928b63174a2fc4596818d1aaa371c6c7902d17424192816c8a3140a3e2c75782f3032a41a480c511f9c3246e64118de6a34f387c6c68c3d07f236ec7258e67230229645b1912b1c8e3db47fe8ff71b1e2aa470b8df30bba326c0fd8f21174a2fc48d391b91b3a44948fa8317174241947c5911f173234c284bce0502ae34041e1901d190e3672733ce67174a33c484b8e1f1b762fc48dc912515ee363461e83f91b4638143a78c011a4a2d8c8168a991aaa371c6c78e170bba07ec7908d9f147e38644118de6a05b33c484b8e1f1b762fc48dc912515ee2cb46c68c3d07f2368c70288a31c962d8c8958e471ffa363c70b85dd03f63c846cf8ba1147e419470c8f8b1a99399e8ad912b153233c488c909f180234945b18e6718da)) (q (ReplayFast.packedGroup 6 0x385c6d485dc96c32e8c5b04ff59a4a40245578aa91c2e36cc6c78b851b8d381e28f8b37166a381c5ef8ff4a01340cc6d98ab51c2e363c833503396fe364c87151dba10637e27d0cf8f21fe2e0c5c08fa09f1f2df45bd8fa1a1962ffa5b0c6a907f2368c6d485dd16c2385c61e8f211d962abc6d98c1b14fa2aa46c78b851b8e34947108ec1173e394a5b0c6a907f2368c6d485dd189e316c53e8a7b187a3c847658bbb174239b46458c8115e62d8453e8b7f170a303c70b8d8f21c6371c7108a951ce92d866d98ab5166a385c6c790671c4217a454a8b611daa3c344ca8fa11b423bf44ae85250f2e205c8f28823029a0c9426f883b1f1a3e3c7f58c4b15d6476c8139033162e40248758a670cbe2c4a7d0caf30db61d0c7c68fad20b2409a606caf323c71d3c50291e296c32bcc4af86171f5a3a9c8f14d5190e636846a88fb3013d359e1c88d671f7201aa76cccf110de447a833d0671a4935a60518d7aa22707e42cf8f9aa3b72a546d083c11ef52a466f68f0ea17b32145788157163d2eee8c08db31a92306a838cfdb20e1448e33e9122a20b2bd454a812b0ade3bf28e9caf5152a474a61ecc3d220a2eec5aa8df5188e34e45ab8aad1556305485e910517423a8c61e8df51a722a4454d8af3135632046268c0923b6444c6b48ed920e12a465cf8d20a17b383485e912117462a8a85ecb9f1a4135a64d5918912bd3b664d58a9b14f62bcc5548995204e4624492511395e632048898f0d015a257c7d5901aa36731ec1c58f0ca24344847d5874315e246ca7efc74f045e3cdc6d083c11da92eee6fa8d391b063fec6928aad182a432c5dd8ba31c41431608f8bf6a3b72bc40a984df23b547a652291e8977737d45ae8c191a723b045cf8d209d832bd43318a9b18b631345828c851d8238fc0a98fab1ede3df47bd874312be3bf46368ed5102e227c5dd8bf69d83321457a8663153629ec6268aa9235e3bf43cb901b12323eac7c6895f20b52eee58b9030a35f313455486db00ae3e347ed905aa20b37d48828b791df22f1c6c15105a20a46bc61e90e517463ad45aa8c1516b234948cd8e0d1a72360c7fc8b5d17fe35045dd8b9f1a4144865788c8521cd3afe63d838b1d7d2eee57a8c8521ce39ac41d8c1d17423a8a882d10516f23be45e38d82a20b46bc61e90e5220943c65cb8b9521e144165ac8a7f1a4a2d745aa8bff182a34e46c18ff9220a2a5473a8ba11d4544165d18d40a35f46bc5bc8c0f1ff62f1c6c151af9d6a30f460a8b5d235a432c60c8ba31c4246bc5d08ea297d30fbc5f4505b9daa3c344ca9026a35f2a5473a8e551a72360a73ac12b11b239d26a9c3911aa53ae65b88c9f134a3ae2889cc812226405a61ed195187a30545ae90e51bea3ad48d78b5517fe2e8c82d51af9bea3ad48d68ba31c41302663f8af11c7e302482c4b5795522a3c69c8b591b063fe46924bb59a2a0074734519b9562466a82dcd4114fe2a0c82d4bb9920a0abc74c518397b619446524fdd8afe2da475e51959bea3f167e28b59215a3daa7e2cfc51ed130f661e9195151e37d45548b591a4a3fe469c8d82a32b30f45d09194a00f2c5c5a483130dce40c47ee9006a1b71084502874f152e2ab457a918321b5449e5b28ee498db2a5c57a8efd1b42205c4398c5318b62c147bc8f7d18da2fdc663cb4920512a3e5548df5151d468629c8035206d45fe6738e00a38b04941328a86a3631aec8d84aa798ae31b2872ce471bea42b28cad1951bea3a8c57a8e8121ca46045538d111a163ad457a8c1516ba471451a8a9516aa2e7c5498e110926395469c8d82a38b2ffc86591ad176e453c8e2917f02ae28145cf91a1217d453e5b887e11236453a7e3c12504ca3e62855d0ab1df1465674091951d4637d47e38a35152a2d547088493151d3f1e5cf8a92a32b37d47698d11182a3ad45ae8bff219633ac7518af51866439468591ad179246545db8c9b16e21f8482090451f863f1c7e58b9b186a2f946dc8cd3198e1c94104886f19d94656692917f0e9e47148ca8ba5224d466e69c8d831ff12ede6a48ef8a38b3524837519595ea45147fc8d391b05449e439836317e242a28d6cd251f8b42ac7fd4a8f9a923952549cd391a4144b662b919d87223cda61ed08d187a46745d0912ca33b2de477c8bc71b053e2e51a8e0ca27b32741078e8898db0e447bd51a79046469a896ca9715563a8c2108af51bea3ad460a912d1a722e7c690512d9c2228d4706859903423bf48968cae9c232bd4708895d015a3bf4877912d9cd6015a88cc35b1c613d9e0cb8e08a3072a5c5558af50e9e460c7b38efca2ff429c7028dbb215244fc6fc4d7d98ee41628c1cc5318b62a5c5828af50e9e3d0479b8efd1b422d0c1c8870f102e21cc1b190291e9640341d551b186ca3012718cb97172a38c28b7c1571e6e40746738d011db5384654a8c7f15ea405c1928fe71d4e38425a6cbdb20013ab6773830b1dd13a2e171823d1bfd30f68468ba3154547a617c8f98984f35cc5ac90729df3303c78e8ffb1a7e2d62892c723203145067148feea197432c6a7508d9bea311a551cc1516ba37d475a8e21154634945558d391a82360c5ff8b551ff52a8e6fa8eb51c422de469f8f1d178e360a710d0cb1c4146066a490909d031aa41fc8da31d023fc47658c331b6642446c18df51a712f1e6fa8d389b57) (ReplayFast.packedGroup 6 0x2a745978d1298232dc464d89a51d56304274fca9d001a315c7bd4e079cb6395469c8d82a39305b47e3894b180546e657a81172371395e72b8c169bb320cc8b951cb8926474a816caf511b2476e24990169cb731fc57a88d90926405c72d91d29e3737d48d64ef59dda3bd42fc8d8a9e9b2bd46d08efd070e1e5c7a68e6b203535466fa91ac9f1b1d3c54f8f8c96171d3c6298a9f0cc62bd479b8f8d9e82224c6d04c07953209ac6aa5025996a409256acefd15aa405a812c6bb180547b6249911c96c3313c54e86631e6e1fac7a04c3d987a2d845aa8b5b16be3aa45ff85dd23da2dfc5c28e171b1e201c8669025173e3aa42ee91ed1c2e306c7298ea90bba3c8476591ed1c2e363c4038be11a8e429c6fc8be31c8228140ab8b8516fe2d645dd8c0715ea31fc7c68cae980f2e847365025974644a26e6c8731b9a36848a28a9721a53a3657a8de315be2ba47465149a29238626e6c7e70eda434a67bce4111461b9c8df8a2915bd466663c91989f1b02b486c9016a3db3c847658ea90bba2eec6d98e171b1e47b47c68ea9174239b47908ecb1a8e428475485dd1c2e42446778b9f1ca53e366868b9f1f1947b65d1905c9f1b2bd47908ecb1a8e42840ab8ea90bba385c8488e5321ce31fc5d08e6c9af733c40aa85191b9635ec70c4de1966e2cd46f051879936461a745caf51d96351c6788ed91b42140c8544cef82ae35928ccc96d1d912d865d18b61187a3c847658b7f170a1aa41fc8da31b5217747fa8e171b1e44ec53e8bbb1c422e84736913314fa388454a8e17183638445cf8e52a3d73ebc5068adea267124c21090dc9acf1f9c3b68f80a34f2bd48d3511f95ea33c428c911ea32f1d0c7d590758a72165481b4f4f97862efc66a88231c3204947d2818b1e2141563f3876d21b92d8661e8f211d961aa41fc8da31b662d84875502781f602248694cd995e632046458c4f140a08bc8488d83156a316c53f8a7b1daa3c3478a91e5237635f467c8cd91fe6409c6718d0b1aba24946598c0520aa393c7a781bb18ea10f484182e51c3941765af905d16f241d278aced5132a3c3282ccc85163d3a065f18be11c82351c7138df91b792d8661e8f211d961aa41fc8da31b5217747fa8b6117763a046d98a7d20b229f41fc8da31b52177470b8d8f1f4242645838b091e423b2c57a8a951e2a465c1fc8da31b52177470b8d8f2132424467c8ba11cda359c281913323d60fe470b8d8f213233e48998a9515ea42446c18b37166a2ad453d8ecb1a8e24d45b28e53233230c464e8cef213a389c2b68e8b1dca32b465a8d5d079e38fc48c81531f563ed47358f891f1a1d0c430883b1db240646858ee10e923d8c69490951dd63bb46c48d8b19ce47b45948cf71ef637348128c611016301a6b3c3f91b4636a42ee8a95174239b470b90911c222e7c7295197a32e359c618817b1fe62c2c6a88503174239b2585cda31b52177470b8d8f21322a546b38c310282083c5858b091d96351c713909d0c8a058478d8dbd0186476a8cbca9515ea2c1c58483f91b4636a42ee8ba11cda465c54a8af51c2e363c8488d831d96351c1fc893516ca394c63f8e11233233bc2818c31213a32747138e8b0ada3b9465a8d5d079e38fc7d58e6b0e8620ec76c90191a163b843a48d29212a2c3c6c45197a32e424470b8c7f173e394a8cbd1970a0635428cbc3f91b4636a42ee8ba11cda385c6c791eb21213c5653e83f91b4636a42ee8e171b1e3e8484c8f211d96351c6cf8f15232e42441fc8da31b52177470b8ba11cda140c8168cf902da2bd41fc8da31b52177470b8d8f2122360c59b8b351d96351c8e58cbd198232d47298d5d079e38fc0ab8e6b213a20ec71390191236342c8a790ff09ee3a1c43281831b3636fc7b18d2909c22fa47708ee7186212342cf84c3239237628e5cd8f23963b2c6a38f231fde33e40b683f9213a389c728891b22e643fc21b84f71c7621940c1894b1b7e3d8c69491e917d23f3c61886511c5a305c703881d2391465e5d08e6d0a06465c41989050d42389c6188c571d3e43b28cbc16d15ea368c6d485dd1c2e363c8488d83166e2cd45838b0b1d96351c8999197197a330465a8e531aba0f3c71f815702a639ac84e8f771076389c80c891b1a16453c87f84f71d0e21940c18d9b1b7e3d8c69484e117d23b847738c31091a130c62b91351a79465e0b68af51b1e42447658d471e46472c84e8e27123645cc87f843709ee2e7c71d8e5310ca060c4a58dbf1ec634a48f48be91862315c5838b0b1fde3f3c7288e2d163e381c0a98c911eee34f278acda31b52177470b8a9521222e847368e11173e394a82ccba31c4144961e7912520b1359e62b8d66a3d747ac54a8af51d96351c1fc8da3233233bc618909d193a389c7458e890ada3a1c6568a0f09ee421c5b890431f8237c478a51eb973e394a78acd8b1dd53a2e0c18d9b1a523ae427090ff15ea2c345848ecb1a8e0fe4713856d212a3624346901d12323eac7358f930e8620ec76c8ee11dbe342c099859f203238647f9895d1d1533be0ab8b1ea3332a9c0a98b1ea26b32446ec5133a122385c816cc7f173e394a8e5d09102ae2e7c6b18e52a393148c7f9517396e21f84696cc9b1a5a410a89dc6a907f2368c8758db3170e2e2460c90cb1fea36a42ee51cf9b521772865d0cb150a353a875d0611b1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c272ecaf118fe3a0646c9016a26b303c6c98dc6a3631aa41fc8da31b5217748d88ff514fa388457a8bbb1bea30f454e913508f61d3c6eb8e81187a1aa41fc8da31b5217748d88ff514fa388472e8f23177637d489a8b9f1bae3c8454e81570e9e1aa41fc8da31c722a740ab874f0d520fe45bf8c9b1b66424470b8d831ca638fc8dc8d5d1c52386271cd0871b66306c6c18e171ca638fc8dc90d71aba386464e8e289d03367c135854d180e424c79b8db318a62dfc6078e171b1e371a714ccb50d760d948e451e19aba360a72ed1b1226a2e8c80d4d4d965a2bdc6a6501b977637d479086a907f2368c6d485dd1fea29f43a78e21203639745dd86a907f2368c6d48c3d153a2dfc6d9908515ea28143a78ba11cda17a48f091e49cbb303c70b8d8f219e44146e34fe582ae358a8d8cecb1e4237d489a815717423a8c6b18b9f1525473657a811723993fbe8658c18a1eb2bdc8d04fd99cd63f6c7ec8a7b190a43d284ad0951b83370476f4ea59d4a38fa6f2c9191f6a37942f58eae9f632cc47d84f238d520fe46d18f8f210e36cc5c38b891a27432c5ff5169965a183c75750f3993646bc3f090f2a26b2e8c89a9169226a2abc6898f211d9636cc5f08e41155a3c8476586a907f2368c6d485dd1fea388480d8af5155e3c847658d111e463fbc35483f91b4636a42ee8e171b1e2eec6298c3d153e2af48d8826b0a9a3dec7f28a31143613548d38da11cba44cc56385051cda2cb45d78e28a3632bd45578f211d9636cc5c48b8715521aa41fc8da31b5217747fa90cb17fe385c6c78bc317822efc5de8bbb1caa314c61e8a9f157a367c0b691b122661db47368e81197238e44198ca5146246e46f38e1919aa049451f8f111bda3b7a8d8c6a907f2368c6d485dd1c2e360c61e91b115ea1aa41fc8da31b3e05b47908ecb17762abc6d985dd153e302435483f915ea2abc7908ecb1b662f045de8a9f1c7236843a18a311f563a7c71f8ca91ab930267368c7f1812357435d83651d56368477e8cf11e9d46c65cf8e529a272a3c89a5169951e3c8489d8eca994b3a7c6528c3122d212c28d1c1251e21329674f8f7b1862339c4828d989d57314c54f8aaf14623aac3178f7ca03730f45568aa91d961aa41fc8da31b5217747fa8e211c2e363c55e90cf1caa406c5cf8e52a35f05b44198e86a0372bd46298c5b153e2c143318c852036321453d8743235e3eac71f501b9dfa1e5c40b901b1e9b3d34752cf7b02a544d689a8f211d9644ec89a8f211d961aa41fc8da314fa36a42ee8ff51c423a9435483f91b46421c55a8f211b52177470b8d8f1b8e32947b49091213a2cdc59a8b0d160e30f48d18d13173e394a8d1cab51e423b2c35483f91b4636a42ee8e171b1e371c8438ca51ed229f47fa8f8f21222eec61e91a323620fe46d18d9f02da2bd464d8f211d96351c8488d83213a418c59b8b35161a2c1c2ee8a9d237238640928ba11cda31648c78c9b1e423b2c6a38f2319ce0e8c86a8d89120a2fe47f78e511bb602145ec8eed11d604846df90051fae36e460b887f0de228fc5f9518fa37a30c4482914107ce3eac71f90ef1aba33748c751b1973e394a752d1351e423b2c35483f91b4636a42ee8c3d1b662dfc6078e171b1e371c7528f211d9636cc5f08e411e423b2c6a38f231fde29f435483f91b4636a42ee8ff51c4230f454e8bbb15ea46c453e8f211d961aa41fc8da31b5217747fa8e2115ea36cc6a38f231fde385c6c78b89170e432c5ff8c1b1b062f045de8b7f187a2eec36d87431f5a34ac5188e9f0e863eac02b8af50bba2a7472d8e3f1cda3574654854d1abe2c7a695ce53174e39b489988d9203e46145d58e28a363472c6aa8e6d031a46c2752cf211d9636cc5bf8c0f0bba385c6c78dc7219e29f47908ecb0bba3fd47108a9d177639d45d08e6c9a2715341358af519363b2c6a38a9d1e46344c6c48fef0a72165472890371bb6054c7d58cd11ee62a9c027893b18623a945b88071083633e477984b11dd9463e65a86bb23914506791877112762cb45978cf11b12370c8a04be5953a3dec0a98d6298b32a748dc8e19024a05b464d8b71223e46f46188905055e269460b8ef308d546f674f81531ac5468e7908ecb0d520fe46d18da90bba385c8488bbb173a2e7c7294b9d8e863eac5d08d631cd932966278f210d520fe46d18da90bba385c84e906321222cdc59a8ac1187a2a7457a8ca5173a1aa41fc8c3d1d96368c6d48bbb234646f462c8ecb1a8e24e47138af5189e2a745f28f7b02a634f262cc5e91cd946f654e8af51b4206348de51a39ca6468c2f48ba71cd9468e61e8a9d15ea36840c691bc973b367c135854d1fca286c6eb909297cb3b2c6a38ce7001a0e8c6188d89193e0fbc07b8bf91dda12c40908ef317ca2e742838db8a1eb38fc82d51bd9d96351c7918fef174a38a2652cc4f153a3c847658d471e46368c3a18a311f563a7c7bd8c3119ce15341d18c9f1b3e36245fc8d3d1fde394c72880211bb602145ec8ca50c96048477a4f9d86d215ec71a4e399a8e3c8c7f7818d23632ebc7144d5f98d23f92654c6bb19723c846188c9d1b46367c0b689051dc6060c1aa8d291fa23bac6548d5f236134f66428b1ea26b2d7460a8f1b219630646fa8a7d1c422e847518e07173e2a4a876c9571b693aae36d87431f5a309471a4d138a9a) (ReplayFast.packedGroup 6 0x17a477e8cd90b32343282ccaf502ae41626a2cb791e8e2a6475a8abf1a22429c3a786db0e8638147d58f9521ce37e421090bf1756372c596818d1a8946ce6418c252042007471a4e319972429c3028e311c9e0e345d98baf1b962fc48f390a89963402474e8eab170a36cc7658f211bea3ad45bc8f470e8a30f45ad8b5517fe2d7c846912915322afc5ac9135196230f474e8d1120123aac5c28db31d963c846fa8b5b16aa2ffc5af908d225246cc5ac8b79226a3ad47a3874515ea166473e8ef9178e360a658cea315fe17a46588eb50db61d0c51891891f2932c62cc8efc9e8f2aac5db51b396b22de489a8a991d6a429c3a78a3100ae3a9c28f8e2f1fb634e46fc8d831df22aac3318c4d0e8a37248d98f471aea35c467d89e70c5e32c430290a91a2a141c6698bb30e162e6c8274eab9d56363c40390091d3a2d6c5aa8bff16b23aa45af8c3d21ca45e4866874f22522a6480d8bbb1bea3c845ab8ecb1b66459c54c90851cdd2d5e7368aff21b2166477e4bbba1ca2eec7658f2116ad421668890a7031a2ebc6e5501b96b2466c7fb8d3f15562ab43a2519b95622acc3a250e5a0123a745ac8d2516b62d545ff8b5f187a2dfc6d98ecb1e4237d48728eb5233644a43a2901b17423a8c54c874f15fe2d642cc8efd20de34e46c150e795fe31fc873501b987a3a745ad8b5517fe2d7c5bf8db31d963c848729129153240246fa8eb516b234948cd87451a72360c7fc81fd20362d646928d391b063fe468890a71c0a2a6457a908515ea34443a18fab1c0a429c5d38baf21d642fa842cd55031a2ebc6e5501b9d462bfc8378efd0db61d0c7d68b591a72360c8378d251ff234448538e051cba455485f91851756372a875cdcb034200d481b4eab9d3a3aa42ee8e16a2f33a7468890a71bf245e46d98ecb1e4237d45abcb57176d3d3664f8ccf1e5d402674e8d11214e3aa42ee8b5b16aa2ffc5ac8b5f187a40247908ecb177636cc5bf8b8517c22f8c6fc8e411c2e1d3c6c78807219a44a45d08e6d1f1a34fc8e58ff6a0133a746fa900916b62d545ff8b5f211a44a461e8ba11d46322c57a8b7916b234e46c18ef920de314c7a68b791a72360c77c8eab18fe2e7c85f4f4d9e9a2e7c85f4f8d95fe2a7462984211f1944d67b58d491e39402674e8b5b16aa2ffc5af90091d3a37d45d08ea316b2349469c8d831ff2396c5cf90be95ab2bfc2498ad49f1b3e3479b5009a1ca44a2877cb6f09ca3c2a74ece9d21de1aa41fc8da317c636cc5578da90bba402455c91351746388289ad13521de2f8c74e8db315721aa41fc8da321d62abc6d485dd2012385c6c78fa1177637d461e90911a8e406c5d08e6d210a2bd455a8da31fb231fc84c909309ee3c848de8c3100b210dc57a8a9d1b4605b45f28905151a3a1c654894b186e37b2842cb9f1ca5406e6eb8c3ca24b31dc8925135974630f48778e9d0d520fe46d18be31b6643ac6d48bbb1bea177455a8aaf226a402455c8e212036421484e8e171b1e3e848488d47173a2e7c7294b9d9bae2bd47908da318fe424c8de8c3115ea2a745868b09173a37fc48291b9184e38646f688f7147e225413280f715223b7a84ecbbb174239b280dc6a907f2368c8778be31d3a36cc8758cdb155e36a42ee90091572388470b8c3d1a8e424480d909d1d3e2e7c7294e9f95ea2ad474f8e651c4d3a768778e9d1d963c845ae8c151e362afc89d8c19219637d451a8eb51e3e2aac6238e0ca2773b2c7908d5114fa44ec5d18e20a2772bd47658f211bea30f45d08ea3191644ec62984211a7238a47a68b9f236144ee7658f211e362de477c8bc71b05381e6208f2ca36334e46904cd599aa3da278dcecb1e423c6c6a88a7d23622e8c7104e138d42384a859c463216546c67658f211bea46c478d8ecb1e4237d47038ba11d4546c65cf8a92a1df43bc8d88f2122763b2a8d8d1b117022e0c8778c19219637d48d64d879d0e361c76f4dff99d204946ff8e189c9b05b454e874f23a246e488f8c311c3224141578e4d024a395a877c6a907f2368c6d485dd21de3c847658ff514fa3f945d18e209fcb2bd48d890ef1e423b2c35483f91b4636a42ee8e251cc229647fa8fe4a0c733448004c2792ae140c6d04fe597062e048658bff0d520fe46d18da90bba2e147908ecb1b66385c6c79091177630f45d08e6d1fca375c5578abf16f2368c63f8fd9184e424c27b8f21237a30c46eb8ecb1a8e05b44828be5151a33bc6758b0d160e2a74831909d228235947358a1a9fcb2e7c7294dff822e208c8dc8dff1f261b6a849cd9f04d6153484983e71f562c7a654c9570a06424c6d08fb30e4d37b66f6909b02ae358a5f2d1bd186224140b68c8b1d96351c54e8be519ce32a48dc8f4d1c32140c0928e871fca219451f91dc99531d0c7d58d649fcb37b47f2909a9fb3322c62785e91e9a3f6402b4e9f989e2a7449c89571fb2015c6d050ef974643ba604c6f11a4d37b66de8e2699ab35247fd4ca5989e3cda877d1b1211a2a8c57a8df5187a43bc5828c531a722e8475184211c523d345cf8d20a1df46c46fa8b791df234e46c14f4d953a2bd477e88170f2e316c63f8f4d21dd38a67558c7f173e348271ccffb1df2198c7b451b1a3623c6e89d8ecb1e422d7460a8c191e36432a791caf31af930465038ec89d733ae40c1816d182232b472651b19746)) (q (ReplayFast.packedGroup 6 0x409e71091811b1e365c70b85dd1b52368c76585951d8616ac35086cd1b8a45746d88c57204e3c52765cecb17122e1c51a912da25230625a9ce170d423b0c2ee4e77971246045418b871a9e306460d8e771b86055c6fd4e779ca6385c82a85dc996338945d18ecb17122e1c6588e2517463a746c68e0b0be22e145bf8e771c2e17745a98c871912365c86791811c4244b462e8fec96a7389473b8e170bba2d4c6e181571d252d4e6cb9054996328d460c90cb225246046cb8afb1a8b321c6e18157163d41565d191811c4233e474e8dc3045e363470585f1170a2dfc62e8fed225a433c62790551da944b654a8da91b8620cc1078ec3225a371282acdc30e9e36347058b8516fe198c88290dc98bb36348c08ba31c42459c7058b8516fe317482a8a8b95ea2a546e1874f1b4131766a386e7174a372a5fec76d17f939de5d18dc302ae306c6c78e532302321c6fd8e2098cb2bc463250a5971246045418b871a9e306467c8dc3045e363470585f1170a2dfc26786a11fda433c6278c851daa39dc8524c6598b6055c80e903718d631940f88c5d15163d2a7a3cbe117c646fc57b8c5b1b86228c54e860f22d22f2c1798d191e96323468a4eb58c2a0c34742508d958214ac87b4db395fa00d46114eab8bca38b266cc61507e6308a82cc6b91b86228c5f18be114522bdc7198c231a2a3b4e30a8d18a14f2ea472950a195fa4072852c08921b92a162958cc11a4d403e0b891baa11f2cac68a4c999b8628145f18be118fe32628c0cd251b1a382c5c28b7f22c1370e6a38be317c239046fc4fcf9a8e0e6c4518ceb1b1a382c6198f2117c62f845e08bbd1b32451c475812505f220746df8fcf1d32370c68086f122ce37e470a8dcb11a2460470c8db10dda030c74251818cfa34463698ade9a9b237c6a6514797822ef48a38d989b7b3aa42ee8b5918ee32046ae8f6b1b063c72719caf70dde430a6f8cccd0e66444438e8d269f833f046f88d8b1b3138866d38e20a13f34948908d831ff542ae6f58dbb0be12a3e5478df52155351e6a3909f1d3a36f47194ecb970a41e45bf90cc9cc3296483cc8071b1e41e47128e609a8f351c7658f211a22423c8c0515ba2b63a72541ca8314fe28d4542900e9a6736ec705cb631c163a727b0cbdb16e22df47b08d330e4a082431a8cec99732d7460a8feea0172d2480550879f2a1b6a82ed029201340c47f583aa952740042a94ebf9d7e368c6d48ba11cda2e7c54951d3a00603026bdc6db1f261d3c70285191af60aec70c4ebf9b463afc6d191d31b062e848904ebf9b5233545d08e6ca28b45144398d9e95672ab45599077a0ee419a890cd391b5239b28e7d1cf1b8e385c6c74ec19d82448486451d39ff639546928aa91566388477c856f1f1e28d48e987431f562f1a7b3ca9f18a6445a870ccb521c1434e161824b21a53a765d18e9c976b147c5da8e6917be3d9a630cc61189e3afc8cd4d7d95e635f46b84f2d89863cb264ccb01184a32648104c3d96b230f469250fb98ee43ea61ecff915523be274ece9d1d52177461e86a907f2402470b8d8f20ba421c65c8ea90bba385c6c7909920ba2a6456090a521421d3c8538df916aa3b4c8478f211d9642445ac8b97172a2bd482c8e5319b2424475485dd1c2e2b0485290a11b1e417484c9059174e394a804ce9d16b62d545ff8b5f187a40247558b8516f236cc7658f211bea423475a91291e8e1d146a28cb120123a747558b851b663b2c7908df51d6a2de47a3874516b62d545ff8b5f211a44a45a98eab1d3a2d6c5aa8bff16be2e146d98ecb1e4242348948af51d563a745bc8b851b663b2c7908df51e8e3ad480487451d3a2e146d98ecb1e4237d43a78d390e863eac7028d11214e2e9c5d790eb1a412d4e74e8b851b663b2c7908df5187a2a646888e6f12ae06345a981571c6235c471f8ba7217d2d4e8538e05175e372a6a2cea315fe2a645ac85991a8a3bf48378d391b0532e654c8ac1214a42843a790a716aa3b4c8478f211a362d6465c8b53156e439c5aa8ed3211e3c8454c8ac1214a42843a791b91c32345c57a8c27215204cc23d90a71bf2346c5868b0716b6083c6f0820f193a32f454c91b91c3204cc5e68b551d1615b476f85c309c21d247e48db71b363d8c6948ee5227a0ce45c78a151b1640e46cc85711e2137863048d791b961d3431b8de11dce170c7e58db71501439e61891d11a1a39bc0c68bab1b952ade56090a521422d6465c8b531d52177470b815721222ae455b8e5321ce33bc3a24a81a0222a026bcca991af132e656090a52142228c8538d1b1d5217745cb8b95174e32e457a8e172122360c8578d5d10a218146028e4f071a2ecc5d78d0b1b962cb40c68f08a10f0fe46d190871d52177470b8d8f20ba2a6456090a52142055c3a790a71a3642445ac83f9231243945d38ac1214a428475485dd1c2e055c85390911a36394c73e8baf1b9543965a990e51582429468b8a9921421d3c57a8c2721522d54769908f08f6429c68d90911b4647c456090a519de42828f8ce5323e22eac6e550e59a1a39bc873818d1ca62eac6e551899d52177470b8d8f20ba2bd454c8ac1214a42843a790a71bf22d54769908f1e423b2c8488b59172e2e5484c90591ca62e9c66c4bc795f634f28f8ccbd15322cb40c68ebb23e2367c50a8dd89cfb2bd48d04cd996a6) (ReplayFast.packedGroup 6 0x2cb482c4a8b971246045418b871a9e306462b8a951b8636347058b8516fe2ff46078a8b0fce371a56ace251d3a36342f88b0f1afe306c6a28e531c2e177456a8ec3175e3fb45e18b891b2e46045418b871a9e30645d18e21152a2ffc6d48cb11b8608bc7058b8516fe3cdc6738fcf171246045418b871a9e306454a8dc30e9e36347058b8516fe2ff46078af5204d3f3e6e28fcf02da433c644893915112f0e7128b891a8a365c8c08a83170e353c60c8bff1b1a306c7298e170bba36a46588dc31c162e145bf8c4f18ae433c6e2816d132e3f3a5d7ce251b1a306c6a28e531c2e177456a8ec31d3a17c45878d7f1b52365c6588baf17862e248c08a83170e353c60c8bff1b1a382c5df8bbd170a2dfc6278c57219e37140b68997228e2da46c34bc39c4a2e246a28d9723022a0c5c38d4f18322e8c7108a951b863cdc6738e25171235146cb918115062e1c6a78c191836394c70b85dd1b5232c46e18bc317822ef42e187491f8634a46cc8dc523a238046154baf977e2ef476f4ad59c4a351c6c68b891a8a365c8c08a83170e353c60c8ba31c422a5460d8e5322ce370c3a78e0b170a2dfc6c08f3718a6303c6e38d5715aa372a6c0ce25171235146cb918115062e1c6a78c191836394c70b85dd1b5232c45e18bc1177a339c2a68391185637146c08e0095ab2e248c08a83170e353c60c8a951b8628143a78d8d1c162e145bf8f3718d2314c6078dc715aa2ebc8324d459a8e37e45f18be11a8a351c6588d8d1d3a459c6e181571c1617c460d8d831b0a2e245c38b8516fe3b2c82a918b19ce2c5c6bf8ccd234a2c7c69e8c7918fe14e481b8d01006a16546e5834917a6419461d8e6d1ffe363c6ae8ec31b363e8c86786bb02da3a1a765d07919622e8c6e1815717122e1c5c28b7f18323b2c865915d20f22e1c5c48c19219646046c78e170bba36347058a351eca1d245d18ecb15f63a746e181570e9e17c45df8bbd170a2dfc6e68b871712306486591811b1e28d46608e9d17463b2c60490d31cee30e46e181571c7d373676185951b9a40747f68c7f20ca1b24774515d978e45726a2ce1515e23512632cac110fe43da8d2cd471746459c57e8afb15f2372c7108349234a460258bcb15162e31928c5cd47174636348b38dc302ae382c8c58add152a2a6c71090332342358c6e58baf1875462e6a390551746459c6e1918b1c4246046c78e491b8631a479b4e499c922bf457c8dcb06924192724cdc302ae2c7a8c5c157231637ea8cccaf123313d1e5e99004a1b3370c6c685f1199e33346e28d7f18ae072c79b5055a0aa2e8c7108afb1d3a370c0ab90d91a8e2a546c691671b8617c468080351b963d1c6398c691e6e339c58a91bf1afd3d1e57d8dc302ae2c7a86cc539206d46fe6668bd315272a4c6935055a302363c70b85dd20aa41e46a391811b1e385c2ee8da91b460fe48b38dc302ae2e145bf91bf15e243628dfd15d19822bc45d28dcb006a46fc7a38e4919822b0473b816d1c5a43da724cc3918f240727a3cd471c2e17746608d8d15e23a748b38ba51b9600d48df8df91b86055c2f88bbf177a30ac8cc8b2d1e8e30e47f68e770d7605b46c35055a0aa3b0a8dfcd471b1a36a474e8df91b86228c2f88be317c233c48df8cf1199a1bc469385531c92249c5a64e499b86228c7248c2aa37f35fc5948de31aee46fc7f68a3f0e762fd286ccc851b86055c58f50d39a8e41e48c08d8f15f636348b38dc3140a17c45c28b7f1a16434c6a390792302363c6c68df90be22e145bf803519ee3fb4364906521b23262869cdcb069221748328fed21a6408267bcd471bf22f8c5f08cf69813351c5c38b891832432c8c08d8f17463b2c51a8d8d1d3a37e48b385f117c62f8463c8c7f187241946048d4717122e1c6c68e0b1eca154c79291671a0200d478a8dca981330246c68b871712306486591811b1e385c2ee8da91b460fe47058a351eca154c792908d1e2930266e58e770d9233dc7f64e7797122e1c6c68e0b1eca154c7928e77179e33346044e77901e186c73d4f158692349c73d8ccd101e2f3a658cd4720f237e45f18be117122e1c5c28b7f1962385478a8c691cee321462e859510da2d4c5d18e9d1b861d3c6c68e0b0be230cc5c28b7f214a41e45d18e9d1b861d3c6c685f1170a2dfc6d48ec3099e16ac3508fed1b8a45747108a9517fa3a0c83e50a58bba385c6c79181214a433c7108d9f062e050454a8fed1b8a2ff48138c0e96a73064865918122ba2d4c6c74c5da0f22e145bf8c8518ba363c70b85dd21d6457435090551d8543ae5d18dc302ae388457d8539206d31765d18dc302ae46047108afb0a7240da73bcd471c4a3c546348be317c237e46588e151836394c6cb8e170bba2e248c08a83170e353c60c8ba31c422a546c68da91d3a370c2f88f371cee2e248c08a83170e353c60c8e9d1b1a17c41c88c5d1d86133c7f64e779b8a1ccc62e8feca04f3a0c6e350559b86055c57890749e2b3c5482a8dc302ae2bc480e50559c4a306c5c48b871ca6365c70b91810bba2a0c6a7905518313c567128ba31e2a351c5f18be11b1a3a746fc8cb11c2a17c48138fed099e2e8c2ca8ec30bba385c6c791811cee388278acd97230239dc71050279a8e389483c8be317c237e46588e151746370c1178b8516fe409c73b8e251b86055c6cb8afb163d))) (q (q (ReplayFast.packedGroup 6 0x39ac41d8fe71232317c5418cf302ae381484d891920f246145d28dcaa0f3317c541815720f231fc57c8ad7213639ac41d81531916408487d8ac320a23e0c5a28b8499e73cf481688d91c4240648c28bb11b953fbe5c18b811fdd317e0ab907918fe2be4735883b1b66317c0ab8e05213624648c28ba51b95317e8108ac3155639ac41d90fb18fe2b5c0ab909b02a6322c8288f83168a2e126d9ce9d1802055c7028d33213642ac1fc8da31b52177470b8d8f1ffa2c3c6dd8d7f1c5628d463f8af91bf239ac41d891920ce34fc60e88d92202417c80c871d1a1646145da8dcb150b0c5c5424ae5a0ce2a0a715c1571c0a38ac5d28dca9c57055c7158e430a3e37e468a8a7f14fa31fc57c8ad71cd6022c41d909b02a6322c6728dd3165640645728bf711d236ca7d0cdbb2229390e5ef8e091bf138ae63f8e6b1076055c70289192136343c8c28ba51b953a0e7418e20a2a32cd459b91509deb23ac1558ef4a107367484190aa98ab1ec462a8e2a970b2bcc6728b8495cb2b9456e8e429fbf2a547ef4eb199ca341475850b3966a42ca8c3ccff230d401e4398893200d3b5e57b8d051dad384654a8e1097fb2a5c5fe512595e644927c5cde91f152ae655c8b591f412a965528c5ea0a72a948294b7796ee3004679501196d64042676cb6b19d92fc65f885f09b7736ec2f84ff39fe635d276ccaf51db1478e57991e29a6333fc6984fdd878a3f728ebcaff23ad2a166668a849d5713947554c61900a3182879cb7121e546a633e91a897972bdc5e55123816a448a861caf721853a0e57a8e8297fb31545fe4ec1955a3b0275ac6b91d69306e5818c1aa30317a48c0507595e241d28dcca992371473654c91cca3432bdc8d05119996a4462860cb312181308629c8c20a38f0eec8e350d1990a2c7a85cccb7217143ee57990fa994b2a546524dc9953e372282fce1f20bd32be57c8cae987b30f48684e1f9c3e2a0a864cda721913e3e6d38f8e9fef391c7fb8df29c17382c8588d70a027300416783171982130c5bc8b8117062f7c43282ab11d61afc2e1871d1d5a3b9c7749013193a44f46678ee516ca349c19c83511b163bbc5e88cc903ea30d47d14e618eda3d02717ce0b1c5e0e6c6915161a2c23492605cdeb181617c283cc51f1a2a37e2653d0a31df2385c72950a39552385c7298e549c672cac719516387f230c274ece9d18032e7c600517b9906065c687515b8586092c0b88cdd99ba3daa70fcf6b15562ac466ecd731fef2de47fb4cf588c633d2895c59f06963b9a6cac2d91a95452657b8cf1045645228a9cc83203136ae18b8ee696c706346f14eb3996a3aca600cc0116c62e8c6d58b7922a636548958ba319b944ae7298e251ffa438c723912b08422e848324cdd9b56337470f8df922b644ac8bd803522c62de48a98c0116c610848718d8f21462e946e551639742458a8bdcb7922a630045b18ba122c610848718d8f22f6055c8b34eb39d6631044288ca699bb337401a8ba517e1337671781571a8d329e7728ca719ba30128b2ce4b0fea1de48b24d4795e214e481b4cdd99ba40da5c2ce6b1076054c6458e43218a4062855cb85215535ee6bd8d46a19b41e48664daf970a1aa46d7910b1fd9307e5c28c1e9b97372c6a3509ba136351a7b6ce611ed93ca65c28f289fef41e47fb4e259c4a365a798cb851e613cce5c28f329be739846f94b8b970a2e2a6f5cb851bd535ce7308d729bf337e46a35117953a445a8b3cc7f15f240725c2cb8522ce2e8c6d55181952a32046065167973e459a6a2c651200144465fc9110a3e702d48f94c1b952a0d8c6d051679c4a351c5d18e9d22ce306c6a28e531b2e385c8c085dd1c4236a45d28dcb1606360487b8d471c4a36046788ba31a8a365c8c08e211b1a3a748b38ba51b962c0c5c48a83170e353c60c8a951836394c70b85dd1b52370c3a78e0b0be22e145bf8d571b42371c6078f670eda30ac7f691a710de2fd287bcec319e22e248c08a83170e353c60c8a951b861d3c6c68e0b0be22e145bf8de71b4235546e38c0f0eda3fb451f8ac190462fd26c0ce251a8e36348b38ba51b962e246a28d9723022a0c5c38d4f18322e8c7108a951836394c70b85dd1b861d3c7058b8516fe36047128c1b1a8a394c70b85dd1b52368c1fc8b891b2e46045418b871a9e30645d18e21152a370c56090f717c6339c4cb8f3718ae37125f1ce251a8e2f8c5f08e9d1bf22b5470a8c1b1a8a394c70b85dd1b52368c1fc8ac11962365c5d191811c4243dc3788b8915062e1c6a78c19152a43645ff8dc317822ef474c831d019e34a48c18d9920b230aa6c0cec31b02355c79b8dc718a6303a82cd1d11b892b567128d451b2e46045d18e2115ea38946a38d8d1d3a459c6fc8d451b2e2e8c8c08e2115aa33c460d8e531c2e177482c8ec31516372c5c48a83170e353c60c8a951b861d3c70585f1170a2dfc6d08d551b8e303c7b3876d1856210c7f64a8b971246045418b871a9e306454a8dc311461d3c6c68e0b17c62f845c28b7f1aae2c0c7078dc71b4234646078d15158e44be595912ea0b338946a38ad519e23a746c685f1161e35fc60d8d451ca6385c2ee8da91b460fe45d18d9723023884658916717822ef482c8fed151637145fc89971b3223ac6328dcb0d7233da632cc651e8d41666a38df922ce246c4ff8c2b1b96) (ReplayFast.packedGroup 6 0x3d245cf8ada9e9331346b14b419c0a34cc7fd8c3d1a4a3e3a814ce0500423e827bccc5308422a5c6fc8f79154e31b47be9191168644fc814519194621b6c5798c8b2136408480f91911681319e60083251d4e137c54b8e051a663cf41fc8da31b52177470b8d8f1ffa391c6d38c6d1dfa16647c551299c0a37e46e98ba51b95364e6008e051a663cf41fc8da31b52177470b8d8f1ffa391c71091611b262e0c8948bfe9a270c947f48df91ba62bcc5958a2918453056161915496bb30047028d3316ba30546a88d129f3b28a456f4fa398022e0c5c08fa2a18b2dc420d8db90f521c9269bc817200e3d2a79ece05213642aa56dce531ff6349456d8f8f1df1431e6008da301b620cc5b68bad22423a8c6c18f21187a38646988fef82663b9a82fcffd1ed63da482f8fef218d304e6098f6b1f1d36b687f8ca7215636b42ee4d318b861d2473f90cc96db2db415e8d311dc22fec3a48b9b209d4336600910f0bca129c5cc8f0a9da72f7c7d08e4b1da6367260fcbdf0de23e847258d19169621e45d18c1ea16b42d474e4c1f98021bc47d08d1b07f2368c70288a311a634045d08da920ed346e68d8b0f183d45867109161219a347a8d9c2bd19963b843a48b9b209d41de6008b2d224239b46908c4715fa35dc0c68e21213e347e5aa8b5f2252347a8efcdcb17e2346c6f54d9397022dec6c991609e271c140c590111e252a8e6008df5235a32e27d0cfa11d392cf659e8e411bf12cbe74e8b2d165e2fc46bf4adb9ca6428c7fd8b83170234946894ac5a0ce3e3c6078dc720472e0c5c08d12a2733a745998d33216e34746ce848d23ea0c5c5ee8ccb2271437651a90671fde3e3c86e51159d3a2f245f89114989b055c7028df9189a374c5d28dca9c57363c7fe8f6b17623882626ce9d1802055c28f8e051bf23134735883b22f639a40888af3213642ac1fc8da31b52177470b8e2b1b7634cc0458d0f203e31cc640902318023a745798c4d022239ac41d901f1a1e320463981571c0a37e459e8e410a3e45ec7348ccb213642ac1fc8da31b52177470b8e2b1b7634cc04589191f0e3ed45548abf05862b4456684931fda094c56283f31ebe341c8538d0118462b6c59381e0958b2e946e55023a04610845628d0115ba372c1f98c23165235fc5268e531ff634945d18e20958b300474e81571c0a37e46268b3d1c8236ec811824b1fda094c2108ac5199634cc84d90ab07f2368c6d485dd1c2e363c7fe8e2b224e2a8c7b590f91c422ea47294aa398022e045c181571c0a34cc84d90ab07f2368c6d485dd1c2e363c7fe8e4702a60c5c693871d000e325c6cd8a3509ee32ac8d78ee51546367c64e8f2115a72a9c6185127957a428c8b08ba91c41429e6c78ffd17de1c740038d9b214e0c5c8808d3f194e2ea471051019802326c88091272115429e6c78ffd1ed63da471090a71ff531360ab8e05189a055c84d89191c6a2b4c5a48b4315e637e4735883b02a6322c8ef8c011d3a39ac41d81571c0a426c48c8e3515a62d0c87d8b491a6638ac83b90ab07f2368c6d485dd1c2e46cc79e8af31bf238246c78ffd1b76022c55488d922aa34dc2498fed218a30041678cfb1b52177469983171f3a34045148c22a18b3dac5d18e20a3bf408c5638ac9203e477c63390c4989b2e946e54f9d9f3a38845a38ef91f1e2db43b48d2c968f385c5d48e529f3b300470b8d8f1a4a438c7fd8d831ca6357408c8e7b0e3a001c8808d9b126a422a569ce9d15a6408c0ab8e051bf238246dd8f9d058638dc7f64f9d95a6408c74e81571c0a36ec48c909b1cd620ec8aa8f9d1fda37e471b8e089eb33fec6928e2095a7055c702909b123238d45698e9d02ae38146dd824b1eb23fb2569cad302ae37e4735883b1f6a374c5958b4723bd2b4e5d28dca95bb3a747028dbb0a562c3c6bf51e1a3c23fea571cffb1ed13d660ab8df91c6e382259fcc6b167e40628d9caf302ae426c48c8e351bf239ac41d851f1f6a054c6458bb51cd243ec6418c8f2366414c80c8acf20462b0c5638f8315c63d62811cc0102ae381484d90ab07f2368c6d485dd1c2e363c6d3891915ca3e525a3cc6b1eb13cf66608cbf1ed2394c7fd50779802055c702909b123238d46d390ab07f2368c7f386171cd620ec7d58c8120ee3cf46378b3f168e40848118add1e8a36a42ee8e171b1e2b947ca8ad31e193cf60ab909b123238d479e8c4d190239ac41d81531232322c79191bb20a62d0c7c18ae11e913cf660081571b4e381484d90ab07f2368c6998e6b10763f9c60e8f3c95cb38146998ae4a0ef30040ab8da71c0a426c85583f91b4634cc7f388c513563cf679e907715052b965588ae49c57055c7158da79802381484d90ab07f2368c6998ab31b4d38ae74e8c0102ae3814699909b21560fe46d18da90bba385c6c78ffd161e36ec6bf8e2b146a31fc57c8df91cd620ec28f8919229a3fb462f8e4322f630946878e691a1646146e58db3157a10844d5913322c23dac8878553150944ce5d88e209b67300474e81571c0a246484d8e6b107631fc6dd914d1fda317c7218d0f230a372c57c8c251a6642ac1fc8da31b52177470b8d8f1c5628d46d98f8f1fde44cc5d88e20a29b30040ab8e05213642ac1fc8da31b52177470b8d8f18fe2be46fc8d331fce4534161824b20ce2a0c79e4c5f82ae381484d8c7f15f2)) (q (ReplayFast.packedGroup 6 0x358c01a8b9f1ca539665148c011bf2374c5798f3d07f2368c6d485dd1c2e2e7c7298c7f006a39627d6ce9d1c0a36ec6fc851f15de2cac5948d1523a635fa708cdf91ba6320c35c8e59a0323964611508798fe3b228e9c65119a2474c3924cd396e2327c1578cd315663bd28cbcd25232e300455e908716f23d2451a8e051e7a0fe46d18da90bba385c6998a950a0638445cf8ba51ca6372c7d68e54a32f2e8c7104fad8dce447275fce0515e63cf41fc8da316f234cc6cf8ebf157a421c7028af31a662e7c58a8ffb1a4a3eb45d18e209d7f39545cf8b149f5b3d2451a8a95025621cc6f34e8590763f8c0a6909b19063a1477b8c8f061a38d258acc011e7a0fe46d18da90bba385c7298b1522cd421e6fc913f1e9228d453f8da721361d0c8438fad182939d673a8f49146a3cf41fc8da31d7e367c7028d33235a2e8c7108b791a72360c72a8af5232e355c5d28dca9ceb2e7c8d84ebf97463a7479e83f91b463fc475f865117b62dc45bc8e051b7634cc73a8cd519363c9c7028d3316f234e46c18e55235a38847a48a35152a3a0c7028d33235a388469c8d831e922de479e83f91b463fc473a8cd502da3afc3288bdb1caa3c846fc8da70a3e1b6c3a18f911f5638f46bd8e131cd23a4c5cf91b09e4f3fb43f08ab320813afe7028fa09ceb30047a48a351c0a34cc8d68e21152a34e46c18e551e7a0fe466d8e751d7d2b866008f49146a38146998f3d07f2368c6d48ae1157e3c9c5708b9f1ef93c9e75191211cda427c7908ff11b0635ac5828a9b18a63c9c5d18e2120a62f5c55f8e051a66360c6b58fe720622bd47a48a3518a62a6c79e83f9232e41d40a98f7b154e339c6188bf918d940c65cf8d2097af367c5cf8d2117ae3e82829ce051746388455f8d331b0635ac66a8ec1173e34825ebcf4902da2bd451a8c5b1e7a0fe46fc851f16222f6c328853917ae40dc48c81531cd6414c7b78f7b00ae40c488f8e131cd232446438f829e4f3a747a48a35157e38146998d831ad6314c54d8f3d07f2368c7f88f211b763c9c6cf8ed9173e34845788595232e4664752815319ce1c3c1c88d7f18622fe46368ba31c413b667028d3319aa2afc7028d331b0635ac5cf8d211d822e8c7104c6d9d3a32747a48a35153629fc79e83f91c0a36ec6d3909b234e31b470c8d671fda3b64099820f0ada37047764fe79c0a3e82793cabf1c0a34cc6c18d6b1e4e33547f38b9f1a413f9e7608ba31c413c9e7028f271a0240a46909199123239ac7f3808b123a3ed47d04f2785da38147d08f4909ee05b421b8f3d07f23c9c017865117b63d2427b816d086e3cf41fc8df90a3e418c6a290011a2a39a463a8cad17f62fe463e845d1862300c7a4816d1e7a0fe47028f991f8e33a440e8e191ade242c2918d3b1e9205b42038b1317ae2e7c6904d3b9a4634ec3778bd71b962eac6904c039296300a793cf2719d2049440e8e191ade242c0d18f79005e3d240b68e3f17ae3d4a7bccb9f1a413ed66808e051bf2426c28f86f110fe39a46e58f891c66185471a4f539f6a3d4a633c997200147868f08f68a0c72f7432890629ac72bcc6458f49146a047c0ca8c2320b7316c53f8da7213619944d68f9515362fda7becc011efa416c6b18e051e7a0fe46d18d9f141a2e946e54d639bea358c8d8505b98022bcc7028f3d07f2368c6d485dd1c2e34cc82d8d251ff6459c729505b98023df45798f49157e28d453f8e051e7a0fe46d18da90bba385c699905b1bea367c8b38e531ad62a6c5d18e210842319c7bc8a311dfa2574894901ea0b72bcc62691b118fe407258acc011e7a0fe46d18da90bba385c6c18e531a7216546cf8df4a2cf313463f901c9efb3df48b34fdb89ee46ba8b3cc01189a2afc7028f3d07f2368c6d485dd1c2e34cc8b38e531a423fec6b58d391a4a37d47f88fdb2252381458a8d2520b63a748c88f49146a2a6c6758af31916316c7028dbb1bf2147c6d08efd0dce205c4ae8fed203e0c946898aeb1a2a2ca46bf8feb19a239a43788a7aa0b72e8c7104b15974a372a7edc4211746388253dc4cf1d2146467a48a35153646427becc01157e3d2451a8e051e7a0fe46d18da90bba385c6fc8d331ac6394c6908ffb1ad634e46928a9b1bea3c847f88f7d02aa13946e58e211ba610848c8911e9efb2afc7a48e051bf2147c7be8e9d1e9228d46298a9b1a0229ec7028dbb190226ac7ed8d7f162a3dec26f87990ea63c8c82d4f7d9ed205b47d08bdb0ca2384c73486b9174a372a8c8c7431f5a46427f5cc8318a62a6c5799021064a137c41d8feb18963df47f190310e36227c6914fdb99d63d2458886511fb6351418e912923763a6441d8cf920e13f6e7a48a351bf2147c7348bb523760c9441d8feb18963f6c874903097af3a7470280351b9605545eb8dbb1bf2147c58781f71afe39a43288e129ac731346b14ae19802381479e83f91b4636a42ee8d33187a360c8908af3173e329c5708035174a372a570cc4d18fe40727a4cc011e7a0fe46d18e051a663d245708ba12242427c6c18c5fa04630f28a6cc8515e240725f6ce6b0116308a6a2cbdb199a3512631ce05149a3e827c4cf8918fa426c017845d1d9a318c6478bed1c692ace7e58fc304121c9431a8cec95c330047028d331e7a0fe46d18f491f1e2e8484f4f499802381479e83f91b4636a42ee8e171a66) (ReplayFast.packedGroup 6 0x36a42ee8e171b1e34cc6c18e531a7235746318df502323c9c8d98ba922c13c9e7908e051e7a0fe46d18da90bba385c6c78d331e922fbc73d8ccf062e133c618905f1ac2367a8d9ca3317022e0c38e8007192e3e7c0c891b29ac30e4485951b387b63bea5aecfd5122d3d6628f8e051bf2320c7348c731a663fec87c8d25062e38848118d27195638ae6cd800695bb094c6658e051e7a0fe46d18da90bba385c6c78d3315ba449c5c18b811c560c5c693871d000e325c6cd8b9f1956394c7ac50c195e637e47a4851f2042407c86081111c8634527a1cf492136279c1258f4295c337e47a4878f141a374c7ce4d118dde344274ed1871879336657b8cd896833cf41fc8da31c0a34cc890909f16812c566758e051e7a0fe46d18da91a663da466a8ffb162a39b2541cf490f1e2a0c7d98a991cde43242a68e9c9d63369c84d80fb1d613ce67a48b2d1c0a3cf41fc8da31b52177470b8d3315b6394c6908a351ff634e454e8f691bea313c6cf878f0a9a3b5c7d78f38a2073cf41fc8da3197632fc8908d209d6302247ca4d959e922cb479e83f91c0a36ec67c84cf0b561b347f68c311ade149c3078bcb099a03cc7f48d949cb3381472c4e759cea390c7a48b2d1d623cf41fc8da3174244845cf8d209aff381479e83f91b4636a42ee8e171ca6348469c8df51a663fec6928adb146a29fc7a48b2d1b3e1e3c76b86650bd63a745d68e209d3b3ecc7a48a9d1b4e426c6038c1b1f2a2b0c7dc4eb182223ac280eccc11996381479e83f91b4636a42ee8e171a66339c80e8e9d1802339c6608ccb1e923cf41fc8da31c0a36ec1d1854d1afe2f646ad8a9318c61bc46908d9f2205407651a8aa315b63c84631901d19ce33046658f491e7a0fe47028dbb036a260c8638c3117b22b8280ecd9f0d422e6c5498fa095c305045494a8f98022a3a84fcc01213d448660091209aa330046a8519598024652887cc01221d31166228e9c985730046154fed9fda3a7285bd0b71d3936a66008da8979f30045e750c79afe3a7264bcc01192d3b0e6008ec29beb30046fa4ea398023a8a6adcf491e7a0fe435081411ab539d674e8e051bf2390c66f83f31e922cb46dd8e75218e3a7428f8e051bf2390c5708e6907e63d245968dbb2136094c7f6860f1bca14e476450c7a18e0fcc7a48b2d2136183c6f2901ca18f3fb4863808b1cd64072863cd771846237c3c78dd31742431a73ace9d0a3e38146fc8e4315c239a41f98f49165a36ec73a8d770c1e3fb41298e9d180238146dd8f49165a390c1f98e751aee183c7f68df91846374c3c7818d19e2147c5708e691e7a0fe46d18d3316ba3a747028dbb1e922cb472183f31cea35dc3078fed184637e43c7818d19e2147c5708e6919be3cf41fc8a35153a40740a991b3189e3dec6b084cf0e66356a6b0ce9d180238146dd8a351e920e8c6bf8bd919ce37e46e98ccb1e7a0fe46d18da917423a8c83b8d9f0bca307c6b051b3980238146998f3d07f2368c6d485dd1c2e363c7fe8f6b174638825aecb5d1b3e133c8d99121213e2d02863cc011e923cf41fc8da31b5238146998ea320ee431c6cf4b419b06408c5a051b3a3662eb46c94e75811639ac80e4ae187e63d2459686151846022c735901c9e932e846008f49146a38146998ae116f239d46fa8ea31a72360c72a8f271cb62e7c8d84f27980239d47028d331aa22e8c71051678b2a459a73acc011d3a2b8479e83f91b4636a47028dbb1e423fc473a8e6d1e4e30045798f3d07f2368c7f88f2116f238146d485dd1c2e37e46998da7227e3afc8cb8ffb239e0b0c8aa814d064a3e447c98fe91c7a2e946e591a91c3238d45958a29184600d45cf8e529c6b30046fc913f058645547db814d11b22bcc6268b711e7a0fe46d18da90bba385c84d851f1a2a38d420d865b07e63d7c8e98d012052394c63f8b271d91474e5ee85191c0a474c7d04f279fda3c9c74e8e051b763fb47d58e591d3a38146dd8fed1f563eb46e590291a021f84600851f1c0a37e47348c83176a2bcc6268b791e7a0fe46d18da90bba385c699909b1f422f6c5148e931ca6395446c90191c22053441d8b2b1fc6345471a8cd3061a30c46488ecc9e4f367c7028f27174a372a793cc011e4e1f845798b7116f22af47a48a3514fe381479e83f91b4636a42ee8e171bf234cc6d3909b0a3e28346e98a2922ce358c7938a291bf2374c5068bdb15e63d2451a8f3d07f2426c28f814d064a137c7f48c231f3a2ba45958cf11a2a38d466890c510763f8c1928df91ba62834742830d07823a5462550c59cd2094c8628071154e30c26b1d0fb1ac631cc6408c831cd233346968ccd17b61f845798b711c0a34cc12990491de62e7c64d8ae29a5b390468a82cf1656308c3328f951a5a45542498ffb1b062c546ae8c630232429a6b1cdf91ba62bcc28f90191a1e2364721908f1ac52b8e58a8ae29e4f38147d04d2d91b234945799019183a45546398f6909260c5c69687691c4139663788fa09f5b381443f8fa09f5738147d5891b0fc22bcc5b88b791e9228d47028df91a66147c6e98fad1cb23fec72a8d2511b228a47088e69099e3c9c1928ea722e63da48828e211d563e827d5cba51b9545ce267816d198245ca793c8d915e6307480c8f6918e605b48b94e5992363eb472c8c011bf2374c79e83f91b4636a42ee8e1711b2)))) (q (q (q (ReplayFast.packedGroup 6 0x369c4e1865b1b9e3d745668b27164a350c0f08dd11bae2b641274d5b9ab63d243078b2d15ee3dfc5148eaf0bd631bc5698c9320d63d2454e854d1f7141ae51a8ba11681324e7a4860f165a2bdc7bf8c9314523abc7f482d901163f843328c95191e3dc46d3906b1a5e3e4c57291f305760cdc6e78eb11e0941ae6e88dd720d5356e57b8f49165a3dfc6358c932136183c5148de51ab63d243078b2d15ee3dfc6498a291d5e3fa416c86651f263ebc7028dbb218e147c6fc8c8f1cd2325463a8c6f167639047b88ad315ca3cf41fc8da72136340401a8a0d163a440c7a28f81224637448358bdb1a5e33e4778871d0aa635148024d5b9d923abc7f482d91f5e17ac28f8df9191e39a464a8c7518de2cec5698ae51e7a0fe46d18da71f02352c6ad8da715ca426c7c08f49153e15347dc4d5b9e8a39646318d9f1a4237d469c4d4b9c0a3cf41fc8da31b52177470b8d33146a2d045d38ada9d9314e47644d2f9a5e2b446a5506b9ee63dbc127906b153a40ba7a2d1031c0a36ec8638df91c823dcc7b88ae51e7a0fe47a48da721362a7c7a280891ace356c6e88ddf07f233e46a588b91fe61b344a190de9bbf3bc438e8ddf1e9244442128ce7173640126efcc311e4237d45cf91b09ab738146dd90c71ee63dbc6998f3d07f2368c6d485dd1c2e363c7fe8f49049e14145ed8ce7205e401438e8ef11ab633547b58e6d175a38827f9cff31ade16ac6ef4ef19a4e2f9c7784ad39c0a37e47a48af315a644fc8a98325174a3fa46e58a2922d1454e6fc8ad3227e454c5728da7213630547a18f809a8b351403890de95a738146dd8fed15a637e46e98c4c95a72e946e54fa39b363c8479e83f91b4638146998fa309ee3f6c7728d9f193a2b4a7bacf751eee3cf41fc8df91e92147c6678ccb186234540068c5721652b9679e83f91b4636a42ee8e171b1e2aac5724c4d95e631347028d331e7a0fe46d18da90bba385c5cf91e1173e2b842f58fb71e922cb48a98af31916381479e83f91b4636a42ee8e171a66316c54e8db517ee43045798c4d18fe00d46089018a183394c7fd8d25174638828f0ca3523c22b6a6dacaf322a6316c7a48b2d19162a745fb8a7f1b4e426c0c68db50842124c7c04db59f6e3ecc5798db50b22407a570cae11e9235345968af31c0a3cf41fc8da31b52177470b8df91a66147c8608b3d02220fcc7088c231d5e39a401a8cf1031a2ed45cf8e531a423fec69c8d251bea38847908d9f1c32133c5b68c3d1fde30047128d311b5943066fc8e0915c23d246a68b2d15e6147c8608d01006a1ae47348a291d5e33c40c68b9f1bf9478663f8035206937f65da8e051e7a0fe46d18da90bba385c6998e531a422b6c7fd8d391a4a37d47108f211b3e179470c84cf024a23dc75e8dfd1dcd43067a48b2d15e628a4611515395e638146dd8df91e9226b48a98ba51b962cb46e990c11e9226b47028df9174a372c6e98af3145245a2860cfed176a43046808a291845430626f8e051bf22e946e58dd321f6454c5798d331e7a0fe46d18da90bba385c6c78ffd1b76430455f8c1d11b230548aa849323c240647f68c7f1e76381469983171f621c740038d9b2202381479e83f91b4636a42ee8e171b1e34cc6538ba922c13cee7b48f6b1ff638845d48e52a18338145d28dcb1e7a0fe46d190c11a6635ac6d485dd1c2e363c7a48df91ba6137c86e8a9d18b6369c572909b1e762aec5798f55173e30bc80c4bb59bf20b3c1298e409f630c5c7028d27199a3e828a9ce051e7a0fe46d18da90bba385c6c790c115ca137c5798d331e92369c84d915311b2437455d8f3b18b62a747aa51e19e7a0fe46d18da90bba38146998cc1196e47827aacaf319163d2484d8111023e3ec47aa51539bf2147c7348bb522a543068608e051bf2374c5d28dcaa1832af44d684df15e631347028f3d07f2368c6d485dd1c2e363c6dd8df91a66147c87d8f431fda43042108f272032343c6718e431c1234548518f2715862b1c2108abd15562bcc6458e051e7a0fe46d18da90bba385c6fc8d331e92147c7038e69191e456482b8fbd18b62b5c51a8d9317522b6a851cc3d22c2428c79e83f91b4636a42ee8cdf168d428e58f90a29c0f130c5618ac7084226ac5548f3d07f2368c6d485dd1c0e360c69c8d5d1bea3bfc65b8c631e4204641678f491662381479e83f91b4636a42ee8e171b1e34cc8d98bef1cf631d46678317099e3564618905f1b3e06e44c78d609c0f38146998ffb21f2349418b8e21204613dc7034eff859e130c21089ab157a2aa46728e051a663cf41fc8da31b52177470b8d8f1ffa046477f8d831ca634e46fa8b151e7a0fe46d18e051a660c5c428910f1b26459c6cf8e591fb638ac73d4b15962a3dac6cf8e21099e036c6988ee69dff38146998ffb21f2349418b88511c42381c811510f9c0e3e8c88784e103063bfc77383271d0d3bfe3628efe9c0f129c7038caa9e4f2b0c563842113562af47028df91a663d2428f8c6b18e6320c63f8e691e4e147c7028df9190639a463f8c73084226ac5548af31e7a0fe46d18da90bba385c6c78d331e92390c665825315ba372c5968d4d15c20fcc6118eaf1a0233c48938f591b0634e46fa8f211b3e38646ca81331a4e2d747734f279c8234545988d590372263c7938ffb1a4a2e8c7104f27859e381479e83f91b46) (ReplayFast.packedGroup 6 0x3d245028c1ca21b37ac701910d1c1e34628eccd831e92055c70b91d896873d245028af3190226ac7a08b4320412b4e7a4815715e2434273ccb831702325a79eca2915ee3cf44518e78a107420c6fc4e799d8639e46154e6999a21234827512d946a2e0c5c0912c9c87094c167915e9a3714742938adea2bf37e48a890ab1816457c7254fa19a363e8268ac6f11a363e82704ce171e92055c6c18e5323323572791cf49140a3c8a8edcc7703de476a7a4ce051e922e946e54f499bf23d2428f8b2d1c1226b468a8e431cd2381468a8e4307e638244d6815315ee3d245968ad31e7a0fe46d18dbb167a3ce476b8c230c1e1e3c7f68b411b3e369c8a69199183d369e5698ba11b4d2d067a48d151c862cb470489ad1e723b5c0c68ad3168139a673486b919b13ce65698ba11e71345670489ad15ee3d247028dbb1bf2147c68a909f0dde1ae484d509f9cd2427c7028df91c823824518815315ee2b4c6998aa31eea38244d68af71e922cb45698f3d07f2368c7908d9f174e33c451f8e190e7635dc5d08f38974f3cf41fc8f211c1226b457b8f49165a2b4c5d38f3d07f2368c7ba8d9f1cb2133c5da8e051c12054c57b8ad322062e8479c5103a20637e472088f7099e2ed47ea89171dcd440e7d08ccd1a4e31cc7649102974f386446f873b1aee2e8479c4aa39bea3a8c65d8aa3001629b46208ba7006a45348cc8cd51ae20c5c4a88eb322022a3a551ce051bea34e46c18f491a662a8c54e8d511cc62eb472a8e21031a355284fcfed0c1e28a47474f759e9238244d68af7165a1e3c5068a291aed2d067028d331d4635445d68e20a13738244d68af71e922cb45148c22974f37d45d34e09974238225d3cba723613826704909b15ee3d245968ad31e7a0fe46d18df90a3e2d048908a3518b62a747ba8e690d72427c735851f1bf23dd473486b91e922b4c5a08a35153a316c79e83f91b4636a47368e0915ee2cb47bf8c73196639d46b88d15191a2fdc631866501163f8c7c44f7f95a63a8c79e83f91b46427c6cf851f1c0a37e47ba8e690d7234cc8908d831ff63d245a08a35153a316c7908da91cda38246dd909b1fda2bdc5968f7f205213fc7028d33191231f466a8d710d7606446518def10ca38ea7bfce751a2a32345fb8c630cca022c7f18f3d07f23d246478f7f19f6118c3178c31181e327c81484ff1c0a3e844cb8bf91f123bd46b88def1f3939ae6908c871cea34546468c8f17ee3dfc2318c63011639ac7f08fe3229a3b3477b86851e01318e57b8b2d05e6308a541cc9b18793e760c88ca2a13f147c7028df91eea39a435c8d3315a63cf41fc8da3213e382457b8f490f1e3e7433285eb15062e8c7104f7595a63a8c7908b41146a3cf41fc8da31b5239b470291211c1236ec84d8fed1bf23d245da8f7518c62b4c79c8e4307e63d247048af7165a308c0458e6b1c6d318e7208c631c0a2b4c79e83f91b4644846c18b41146a3a8c6d48e6d1c1236ec84d8fed1a661c740038dbf1e723e8c5698f391e7a0fe46d18e051a66427c8908af71e921e3c7ce8665011617ac5418e6b1c42351c5d48d209f47367c2678e591b4e3e8c7a48a35153a382457b8b2d229a313c7358f7b0116339c6f18cf11d313e8e66a8cc11b363d2454e8e051a663e8a631cc631c0a36ec84d8fed1c122bdc7a48b2d15a634cc2678e591de233048818cd5006a45345148bec98c7367c3c78a0d1f3a022c7358d47220634846318bef1a4e238467c8d6f141a058451491eb009e3b4279cc0351b4d3e8e7d1910118792cf657b8ad318e6440c01a8e749c132b4c79e83f91b46382401a8ba122422e7c6904e098a3e37e470486151cd22d2c6858af71e922cb459e8ceb0f1e35dc0458e6b1c6e2e7c87a8f38967b382459e8af71cea147c7028df90c2a39a46dd909b1fda2b4c63c8ba11b4d3ce659e8af71e7240746bf4e3795a63cf41fc8da3224243d45cf8d2098f331cc79e83f91b4631e46428c1f1b3e2e847514c1f9996342c79e83f91b4636a47028d331e92307c2678d27000e366c5d08b411cda35c466a86bb02da3a1a704ce051bf238246dd909b1c6e3fb26d3cf3d07f2368c8908b9f1a41437e267873321bd426e84d8da70a4e0eec7c24da795ee3d243078da715ca426c6ad89e71f022cb434d8f85179617ac7d983f30cca3e1c56c8ae51b4e426c6b3911a95b32b4c7028d331e7a0fe46d18ba31c422e8484f4f879f0e270c5728e051a663cf41fc8da31b52177470b8d8f1ffa391c7a48da715b22a7451a8f8b060207840d08b9f15b5356e7a4860f165a426c6ad8f8517963fa416c85eb0a3e37e468a8f731ee23dbc57b8ae51b4e2c3c5938f81153e37247a48da715ca426c5938f81153e2c143078b2d1ab63e145e585eb15ee2b4c82d8da715ca426c5938f811e922a7c3078b2d1ab63e145e5866507e63dcc7b88f931ba22c943ef811f1b2137466e88dd7049d3e4e6d38ae521362c9c7c080891e92183c5968d5b1f0a2f2c7f486651f262bdc1f98de50bd6147c6fc8d151ee22b4c7dd8dd10fbe350c2c88f5d061a189c58d8e7521ea3efa7ddcf49165a183c7b98da715ca426c5938f81153e375c127505ba0b63eec56b8d4a9b9337246148dcf18d2314c3ef8e751ba228348178504964f3d243078b2d2136356c7c28bcb1fd20b643328f931f0e0fcc7b98f7115ee)) (q (ReplayFast.packedGroup 6 0x347479884c32026390467c8733099e217c7568f2119ea367c6188ec700b2405479586090cf638646be8e6d1b7a436c6998e05045e3aa42ee8c511be626ac7394df39df237cc6c18d1f18aa357286dccdd1eda436a6becd331c0a1d3c5ac8c471afa347c54b90e29d5b37d46be8ea29c83307c69991f51f8a3cc480984c31a3a2de438e85c30c3a38144518c2d07f2368c5ac8ea916aa39047568ee700b244d42e18c1f1a6647d47e28f3109863ab47738e4120262afc5bc82791c0a281461683f91b463aa42ee8d7d1bea3fc464a8d831aba3c8c87d8c8f222a1efc4ff8d9f1cce26ac2f491ab1be644b2733cf6d1ccd325660f9013157e2de464a5135a2423a8c73690e31b063c847f88c47226a2a7c61a8b310cc6445468f91490cf634047958e7b11c2405286dd0db1a3d31562f48f229afb34cc69c8d831c0a281487c8ec71af9325687c8c3499eb34cc70282a3185a0fe46d18b591e42367c618898319ea325462a8c511ae52fae6658bdd091a411a717cd331c0a28145808c8f159d3f165af8b5b1a663ca460f91f51c0a28147e28cb71c5e2fac36e8f312136445457b8ce3232a307c7e28cb716be2d6c6998f291c5e2fac6718e4b0dba34648fa8f31213644541f98af7172a09e45cb903f19c20b946838abd1c0a28146168b591ade3d3464790192386320466e4f4d985a3f1460f8b9504f22e5c65b8b5f16b634cc7948e2f207e33841728d6f07f23d3461891f517d61b74798909b222a332c15e904715de2f746838c051c0a19146d18b591a4a3aa48908ea31cda360c62390ad1ff22b2c5688f6b0ade347c7f888771e323a042678d9f235613d48cd4e81983e34cc8fa871d0b8638144518c2d07f2349c7708d01229146567908ea3232a323c64090189c5f307c65b8cc3172e2e4c64d8e411e5e332c7984fc5980a2d7c5ad8f29185a0fe46d18b591a4a3aa47e28c1f1d5217745ac8d25198232fc7178e8123b23fe2717cc1f197e3aa47368e0a9f8b3f145af8b5b1a663ca44328c1f1c0a281475485dd15e638bc2498acd1c5e124c6998e05140a30745af8b5b1e52307c8fa909b1e6247545d18d1e959b445464790fb159e35746de8c7f1b060c5c6908f1d2116391c42a8d1e9f8b44847518e6d1b06311c7fc8fc5188e15bc7058ba91a3d3f167e28acd10ca307c18b908b10aa382a566cd1f15ea2d646928d831ff22b346998d7116be2d6c7948cc3183e47d42e188650c3a38140ab8c2d07f2368c5cb8b9316aa15bc71f8fc51a420c5c64d908b1dca3cbc50a903d1996367c7988ed304063ab47f84f4d9986307c5cb8b931e99426e66582bd213547565af8b5b1a663ca460f91f50e3a219430e8ea90bba2d547238f6d1e3a0c5c64d8ee5207a476447081e51cf538be6998e05140a2d646928ea90bba3fe46c18d5d21f647646478bab2229323e6998e4b03c621e483f4e819a663aa42ee8e05140a2d6460e8f6b23b23c72602cc1f180a31cc65b8cbf1d0130165af8b5b1a663ca46618c1f23ea170c432861d185a0fe46d18b9717262d5460283171936422c7978ee519963cc4720903d191e30b41fc8da31d5217747178d331c0a1d3c5ac8d251b063c747fc8e471cba21548ea8d1e991f080c7568ff1191d30166998e050d6608bc5ac8d251d5230146c18f1d1ff23dac59e8e6d18f62d646928c051b063fe478e8f6b167a3a8c7908b5f16b634cc7948cc304f2307c702822f185a0fe45cb8b93172a2fac36e8f3119963cbc64f8c31207e33841728d6f10ee226475b4c7b9ae231ec2a58c611e193a066998e05140a2d646928ea90bba382c8ec8e6d1ff22bcc7404e4184f23b1a72ecd331c0a28147548e0b1a423974736503f983e34cc5f586dd1e62332c8fa871d0c3a2d5401d903f10be38725f5c2790c3a307c5cb8b9516aa2faa602c2790c3a307c61683f91b463aa42ee8b97172a2d548908f2315e635745f58b5f16b634cc7948c1f23ea38145028e4b19c6407c36e8d191e6221e466582bd213644525f5cbeb180a0b9481f509b97aa411a84fcc1f1a6638145028e4b1d5217747918af31cbe357480f8ce3022242e468c4b41968242da717cd5d1e464482647cdf51d463c8c6b84c359e3a34cc5ef8d1d183e38145ac8b5f16b63ca477c901322e23daa763cc1f0dba42e28bbcc8315fe40826a0cd411a912d0657a8d331c0a1d3c3b68b40983f2e9460f4e679e4234cc702874f185a0fe43df8d1f1532399a7a8c84f07a23d42737cd331c0a1d3c7378f670e892a7e54f8f20a3ab2a648ea4a9f8f7e34cc702874f185a0fe478e8ef91c8e2a7c7338d1e9da72a646998e050e9e09ac6f34a97952e469a60fcd331b3a2f2488a8c1f1da645da60fcd331b3a445435c8e051146392c60f8ba1173e3b1c61a8d331c0a28140ab8c2d07f2368c8bd91211d26348261acd1917be30d468e90b7191e2cac8978e2f0172378a60fcaf72229453665b8cbf1c15458e6998e05140a397c63f8d0e9a933fe45bc8ef8965f34cc70288a317922cbc76b9114a1c741946c790e31a7e3aa478e8e6d1a913ce67a4874f146a2d547fd8e551a4a3ce47b44f179b5e3c5c8b14da782da40925a0ca9912ae36826a0c7e722392b3e8108acf20312ffe6a08bfe9e7344147104f8f952a1f9c8ea4c5f9ff634947c78c5e9cdf2a641358e6ea1db2a643f390ec967b) (ReplayFast.packedGroup 6 0x2a640c691d695db2bb45788c2d07f2368c7f88df5173e42fa576caf1174230b41fc8da315da44845cf8d2095db2bb46478ba522292bb65798aed1a022bc475485dd1a66385c70288a3140a392c84f8c81237640646878e53032a34645d58bdf222a34745958c22a13f2e7c5788ea90bba34cc70b8e05140a2d647298f1d1c8e3dac84f8aa922aa0b0c8c390b71a3e0cac69f509f9a66381450290fb1d5217745788d211aba385c7298aed213e3f3460f8b591a4a2f345e48d491ff244647278f9f1296455c85b91f51bee43847678f3317f62f748c6515795e634cc7028a051c96092c810901f18d631a40888d1917be455c68e51bb9a6638145028cdb183a43e48dd4aed95da2e9488a4aed95da2e7c6998e4b227238bc5c98d189d8f2bc45d08c2d07f2368c8908b9f1a41461e6998e05140a124c8aa4d3f983e34cc8fa8b591ed634fc18b9186a27331cc6358af117423aa42ee8d331c2e38145028c2d07f2368c7258b591a4a2e7c7298d211e3a44846408c771ed635745d29115191e44e468c8bdf1d8e34747e88b2b1eae2e5c67d8f1d1c8e2d648378ac71a3e3be45b78c9b20892e5e8aa901f1a92047c5649068a273307c6848d331c0a28145ac8d25022244e480f8c1504963522717cba1185a0fe46d18d3315e234848908ea90bba385c7298e05140a2d646928c8f1c5e408487d8d49172e092c85b4b9397462bc45d08ea90bba34cc70b8e05140a30b41fc8da316b2394c6908f1d2242391c612906f1a3d2e5e5788c1f1d52177470b8b591a4a394c6908ff921f243846ae4b5d96ba39ea578caf1174a4452578caf11742307c6998e051146055c61683f91b46392c5ac8ea9172e2e4c682803523322ccc6628b331a66381401a8af111462cac5148d76998b34746628bdf1996346476b83f3165e2bbc56f8d0b191e41fc8908ea31cda42dc7648d831fe235c42468c73190a3c7482690491ed6393c7d4911915052cce01a8af11a6638144518e4b166634645ef8d1d1656311c6998e4b1666346466f8cf11c0a055c01a91991742307c61683f91b462d647548d0b191e247c8908ea31cda42dc6c18ff11ae23c748508c851ed60c5c8708e9ca14334cc702803502ae4282623ca2918452cce66f8d331c0a28145998d1d188e31fc6fc4c47983e332c6788ba1185a0fe46d18d331d523a8c7368ff1188e2f745d18d1f0dce0d8c85b8d9f23ea12342678db9122e3b826fccc8f1a1d337e6998e05006a2bc466f8ba1114630b41fc8da31d5237e46478891174641da6fccb2d1a6638144518a29184545468a88df8a2fb45f46fc5081a10237e283fcd331c96149c1dd907ea13f2e8484f8d8b1a422bc46c18fc5216e3aa47988e5d1df247e47368e0aa3f334cc7028a051cbe092c8fc4e5d9b16427c6c18fc5216e2d646928ea9157a35247058e5d058639b26c5d09f1b063c747238c1f1b1633047e290b710ca18746998e050e9e30b41fc8da316b234945aa8f31224a427c6c18f1d1c8e35045d48d1ea24b44947908ff11752347c57a8b5f157a41b46a48a150fce45125afcc1f1b1633047e290b711d60aac4328d331c0a30b41fc8b5f16b63ca477c8bfd1862333c0a08ee4a24b3f1485b8d331c0a28146fa8ea3224a35c26a0cfc5216e34cc702874f16b234944ab8a991a823f145a04f31983e362c6608279172e2d7c5c98b5b22323b1c7948f311986326c6658f2ea13f3f1485b82791d5217746998e171c0a281461683f91b462d646929121224a397c84f8d5d182a092c2818ff71a92347c8ad8fc5216e34cc72f8af304f2307c7028a051c9631fc8b190191a32338c85c515b9752394a6c5cfc5216e09e461683f91b462d646c58ba12242456c84f4d8b96b2360c78e8f6b1b1634cc85e8e049b172e7c6904ee5993a3b9419c8d8b1dde13c47754fc59742307c69991f50e3a1ba42e18091055609e44328e0501be30b41fc8da31c962e5c5c98bcd1f8a404c6628bdf19962fac68c8b911982446418b8f2f1a4e387464e8d011c362ddc89583390b3e3b746788e8719d20b4c7468df51e423fc46cf8c3113063912746cd01183e34cc70288a30e9e30b41fc8da3188e382c42a81e51a3e44545978e8d1fe2323c7514b91983e34cc8fa901319962f7c6628fc516f21c7437485c304f22e5c5c98bcd172234cc725901317be346460f8ccb198a3f1455f8b7923ea38145028ea90bba2e5c5c98e6d15e604447b68c8123ca343c87c8c8f222a2f5482388bf19423cbc65b8cbf23b13db660f9013199633147e28b791d5217745ac8b9717263dac78e8f6d0e6632847978cb7197e47627b6cf6d0e3a307c8098ccb1a66392c5ef8d191bea3aa473691f517d630b41fc8da31fe2387c7e28abf16b233747b58f1d1dd22ab40888af3183e34cc8fa8ea90bba385c7028a05185a0fe46d184211cde46d480b91371b3e437c6398e5311a6349a774cd1f198a2de437485c31c0a28142ee8b9717262f3477488bf19423cbc6398cb7197e343c7048c8f1a02445473d87bf1c36167c7734ee9983e34cc8fa901317d630b41fc8da31bea3fc47908ea91cda332c2e18e051146411c7748ee117aa272488a8e19191e35325c8cb91229a307a5c8cf2f19421ccc45f8e1d1dd2167c5c890f11c35404e7e28abf16f2307c69982790c3a30b41fc8da31c0a2d647548b5f16aa))) (q (q (ReplayFast.packedGroup 6 0x2a5488e8d371ad628a456f8e8f22d23abc01a8b1b15ce29f45848b071b9e140c5d0900c94fb2bd451a8daf152a447469b8d6b14fe29f46f58f95169e28d454a8daf223a29fc69b8a7d157615a46f591d71f023cfc8be8d092056315c7af871b1e6d3d7e62b8a9518b62bd46d089390a0604b47af82dd154a1e8c7834b4fa3ae2e848068503169d40368328b9f1ca545f66d79083174a477c373917d204328a435c8ade98cf2fe4633511d8fce44725bad0992156420c57a8c8316ea40b4810842120e53d2e0108fa0960b314c79b8b0515ea316c6cf91210e1e467421090071e823bf460d83ab102e40347a54c8b991639b454c4c97946a016c6f48c9696eb420c57cd115003a3472638c1e310f2475a87dd06521f630e258fcc71163d401e8038f48a3b72be48ed519da33a3d227c7cb751f1d3c7678e8b62a2eb3c748ba517795f245da790cf2115da3c5a8f6cb7523d92bc657891009ea33d447a44d119e3a344268dcf1d1a352d265a48da319f2217c3998db11b8a05846a94cd99e3a3362886cf1d221943ee57c90faa19b2bc48664d3195e234c2741cb751d052b165788ac49ad72bc46b550dd95e243726a3cc711a8d45ee57c917a982b2be460a51699e3a45a27b3cf671e91403e57c900e9a3f347c75a4d79998e35e2719cf1d1c653e367c68f4898372dd460d5181a3023d226a6cf1d1a9938fe6388e3ea0eb31c483a4e3995e238e288bd1171e9140b657c902ca3972dd48e5510596ea4412603cb75180d469e5ba91a6a3732dd48dc511f9e422dd488f4ca5994a3d225b0cb611e912c2e5858f489c9b3c847268f48a0cf2bc483351cd96ea47327efcfdf1e91478e8f18f48981b30347a451a198e246828b7d16f1e9130866388c20a35746ac7a44bcb9e3a2f2a781cb751e0543f657c90fc9fbb3f748915107a20e3d228e3d1c71e9144765ba911ca36b46d47a450ff95e243fa868cc7121a145c68b88f489fe331c471f4f379e6e3d228e8d1d11e913d067a08f489bbb37747904c3198623c82687caf91a1d309657c8c24a0c32bc48304df59fe237d26b6cd6d1be939565788e54979f2bc45e74f5b9eb63d22749cc711d25325e5788c969c3338647904d9f9b3e37d26e3caf11b8d3fee5788ffa9ffb2bc47fe507395e241ca861cf1d21853d2e7a58f48a1af37d486b8f489aab2dd46aa4dfb98e237ea691cd1f1a453a5668f8e949d1f3c747474ebb998e3aea707cf1d1c1d35966388d64a06f31c481b503598e240d261fcaf9187d408657c9020a03f2be480f4efd96ea3bf280ccaf920313b567718ed49a873f746a14eaf9e3a3aba6f1cf1d1bc5373e7638dce9b432dd46d04e459692391256fcf1d15bd308e78e8c229aef3c746bb4de796ea379a711cfdd1c45355e5ba8d569d8b28342eb880d1e3a3f746bb8b2b18162c245868ec49d9331c457b80351d9141be5788c7115ee41bc5788c7115ee2cac6058d0d20c20f447128035210d41be83781e318164184712803518fe40d2837cc7115ee41bc01a8c7f1d9141be5788f4915f243ec51a8c5f15ee38948378e5320c2177461c90ab22be302c6d48c2b225e2be457886dd15ee33ec56490dd159e3074641905f21060c5c167811916ba340c39d8bf510de23dc85d512fa25e3d5c8b69083167e37141678119032a1ccc2b68b5d9e3a3abc6118cf11a022d747704ac995f23d245648ac7203e408408f906897b32f647d04ab9955e2ae25a5cf1d1bc62d2c6bb51ad9cda46c26a8cf8d1e9143b65ba90ec9e433c846fa4dcb9cbe1fe46e54bb79e922a741d18f3718a62eda8ebd1d71b7532e66d18bf507f208ac6d74df5974637d465c8b9f236132e65788b7518e232e46a88e2115ea46b454a8efd0f2e32bc5d08ea2a02f2be480b901f190646ec7f683690af642028d6caf11aa237d48d68ba11d4546b65788e210842124c6b58d391b0540267718f4915ea2c2c6278a9518b632247ef8ed5059a40248034cb999722bc46fa91ac9a6f2dd47a48c5315363cdc62d8b050eda3d0457a8da11a6e3bf28aacaf1198232fc71290729ad33f746d18bf507f237ac5848b0d1ad146ee6ce8dba955f2bc45578ab520cd427e78e910c9cc33d2454a89e718a63982647cb75160606346aa50bf9fba2fd44858d42985b3d9c7a45183999a1bc48c151d79c96347468c4a99960a2eda837ca3518be385c7294cd595e23d248d68cd5194a388268fc39b1e913c764518f489d8f262c7a44aed85463d227eec7c51e91331e23d8f489693037c7a44af9940a3d22638c1571e913b8e1178f4896eb1d3c7a44b7396e62dd47714aa5954a31c25a7c14d021a373c5a7901e98bf2bc462f4e0597e236ec56f88a31c092c7e63f8af9163d40365a4900ca00f2c1457a874f1b423bf47a088171e96401c663508995e215bc3318d6aa3b72bfc8ed519d98ae2a548ce4f8f9f1e3882879c16d16e2326c6ec90f30fc242247ee4b6396062cb45b1504396e2410a73ccaf1000e366c38e8e7909ee3a1a791cd5d224210847914b5996f24764699caf118b63d243a78ef91ff62c1454d8d251c4238e457a8f4b102e3bf2827cbd9057a413a754cdbb1fd944567a48a051c9636748bd8d189a3b2f7c68e514b9e92228c8a54af195e22e9488a4af195e23aa42ee8d331c2e38145ac8aed165a3b1c5cf8e531e3a391c5d18d1f20de) (ReplayFast.packedGroup 6 0x3da46fa8a9b1b522c143508c0d171646ea754cea920ea3a4c6ce86a11b3d37d662f8a3517062de477c8a9b1ff634946fa8d9f174638846168b0520ea34826facba31ff6349462f8e2116c23da40b68b8117062de477c8c5f146a3fec6928e211a6e36bc1fc8df51536447c62f8a3517062de477c8ffb1a4a38845c08df51b5234dc7f690b51b7637ec7168b8b1b392d866fa8b8316f23be462f8a3516c23b026fdcc5f146a2e0c5bc8ef9153637ec6909121084230325c0cdf518be2e0c21b8b8109ee322c48d816d10663f6c1aa894b1fa23f4c8f48bff196a0d6c1b28f9b1df6444c261903b1c5a2f3a5ffcffb1a4a2e0c5c08c5f1bea322c4198ba31c422ffc7ed88651b7e05b448d8a3516f23be46298a9b1b5217747918d211c7e45bc6b88c7f1cd9322e6d48b8316f2317c51a8ef91536322c6cf91711cda2c7c6908ffb1a4a2e8c5828e20a2e341d48d84b819ff634946458f691d822e8c7104ec197062de477c8ffb1a4a317c51a91811d822e02645cdf518be28d45c18b791df2314c6d48ffb1a4a322c8b88e6d2362445c6cf8b6f18be28d45c18b791df2314c6d491711cda46c488b8d9f1bea322c54d8ffb1a4a05b44198fdb10ca060c73f8dbf1ec634a48668be91c422ffc8e88f3722de30c46738b8b07f23b6c68a908296df3da45b08e2123a2129c2f28b6f21de3a843898a6f1f2e34a45f48c3107f22e9457e91dea2e32e0c5bc8ef91bea322c62f8a351ff634948b88b791df2322c7fd8d2518be28d46a88b791df2317c7b38a349aa3367c6a884cf18be28d45bc8ef918a62a6c55f9091094e17945b790ef1d4234c43898a6f001e3e5c6948c4117d232ac87c8f41236a33ec6188ee107f247d48554d519aa238828b8cf8d1c4245c47b38d9ea2e32dbc62f84a7146a2de477c8c5315362afc7fd90910bca43bc750871314de003c7cb8d2918822fa47ed8f6921f23d048da917103b230c41fc8deb2106427c5d88bf09f1b317c51a8b8316f23e3477c4c8b98be28d448d8c2d1b3d37d662f8a3517062de477c8df519163d9c6cf4c8b98be3fec6928b8316f23be46fa8a3519163da45858ba31c412d0e7fd8f6918be28d45bc8ef918a62a6c55f8c8121f22bcc5a18c2523ad322e62f8b83086e37d46d48b7919163fec6928a35180e3f6c43281831cfe3f2c6db90112372301c6fa8da917062de46458ffb1a4a317c51a80db147e27fc7108e19220e2fc28dcd0cd2346388470c9107174a2fc270ccffb1a4a38846fa90911bd60fe48dc8e18a34704cc8d14c079ff634946038df51b522e0c5bc8c8b1df2317c51a8bff1fe23e347364ff198be2b9c1fc8a351df239847f68c53153646c47f88bb721ae441c79b8d711d5231144828bf119ce32d47498d9d212e45948df4c07974638825c1cda90bba3fec6928c5f1caa30f45c18c9b174638845ff8c0718be28d47fd8d251746388472a8da923963a0c5c18c3d18be393448d90f29c9b2e0c62f816d1c9a3a0c7fd8d25174638845ff8a35152a30f472a8da90bba2b9c1fc8f8f1cda124c81691db1cb647b446c8c73171634846789017211635743508e2d10ca1aec1b291c51c32272c85a4f8f96e2317c51a8ffb1a4a388454a8c9b23623fc47c78d55223e35c465a86bb06ca3ae46d391c91862219470c8c571f863f2c0518f3719da2fc46738e9aa397367c8e58e6d20ea46c2603cdf50256301c8768d9f1e06317c7fd8d251c4228d464791cb1cd9323e4198c5f02da28d47fd8d251c422a5464d91b11fe247446aa8c8f237235c46788cb50d760d9481291c91b3638646ee84e107f203dc7708e93210621748ef4f0395ce3fb41fc8f0318be05b451a8a950926476c72d91ed239a3484678818d1c3235745f88265024a18dc35d83651f4a3c4a781ce6d23623fc48dc8d711c3232d435d8365239139367418ffb1a4a2e8c7108bff18be28d454a8b83187a39546d48c071b3e393472a8ffb1a4a2e8c7108bff025643b45c18c5f146a301c6cf816d1e063a0c54a8cdb187a36a4848902d23da31ac6398c69171633c40ec8dd921163c844328dbf1771393673691b11fe235546b88cf1196a39348798ae707f13e3e62f8a351ff634947108a951f1e35547f68cf121e52ffe57f8afb170145de2499177184a00748eb4e839b5239545d18d011ff634947108c5f146a472c7368d472361422e72a8ffb1a4a2e8c7108c5f146a2a5461e8b8302da376484586a123763a0c7f64f0f9e1e33b25e5cdeb23be2f2c6d7514b95ee452a5c0d1211a412e0e72a8ffb1ed22e0c6908b3d22412e0e7fd8ad31ed12e2e6438c8323592dce5b98af1171545868b08b8317022ffa8b0d16116fa2dec5ff5035a0c240d471251518a0e109c8a84bcb941a14745e58b2b23ae16cc68d4bcb95ee2f2c6f183bb23ad43266f58a0d1c6628a48eb910d19b2347c30a830d15d20f047a88e951e6e432257ecafd21a1335e2958fa0a20f2a5462d818d165a441a65dca35152a31cc6608cbf196e32ec5d291df19ae30ec8168d6522aa478a66bcae719fe28d454a8af519ae47647fd8f391ed22de45ac8c4f194a422476a8fdf1df22cb45958b291e82227c82e5155884217a48aa4a7d956a42ac72f8c1495cf2b9c5d291de95cf28d46d78d0515ce372c5d086e71a6e2a5488e90651ad646845cf8e5295cf2bd451a8daf0dce)) (q (ReplayFast.packedGroup 6 0x317c51a8a9d16a22c0c0c680351f42330449a8da1236237d473651ef9a1647d48f791bb17e21ae478e4b23979642445b08da307f237ac8558bb117e22cb45918d0b23ea430c8dd4b2396c2368c1fc8bcb212237ac5d88bf11f422cb462f876916a233045918cff19e2452c65c4b239646237c5fa82df173229bc0078e7f1882170c57b8a29184633446f58b3b1c6636ac8af4cd1a3ae302c30a8cd1209e46ec61e8317195536ae47b8dab23752c8e5b08da307f22f2c8488deb176244745f8517597962cb45888c2d1d862d846d183f9212237ac8ba8de316962c8c8eb81e31cda40dc8d84cc19a021ae48dd8cc1199a0c5c693871d000e154c73c8d9b16e530b67fd8d25185a2e8c7104c2d9796317c51a8a9d185a09ac6b58af51aa92f2e7fd8d251746388462f8b611b460fe45888bcb1ada28d45cf8c2b212237ac83a91b11cda37d460d8ba517e12f2e5cf8b1116c22f2c76190911b460fe46f58ffb1a4a317c5608abd19362dc46b591770fc2410c8208c41174638845c591bb062e32ec578517796c2368c1fc8ffb1a4a317c5738ba31c412e2e57a909116c2368c1fc8deb1d262e2c8bb91b095832d846d183f91ff6349462f8ac11ff634947e58b1116c22f2c76190911b460fe46f590ab1df233e418b820f237637147498b8b192246c457c8d229df32d8477c8c3d18be10dc27b8da307f228d476f8c3d18be3be427b8b1116c22f2c7618da307f231047438b670986457c5ec8fa116c2368c1fc8c5f146a3be454d8c531e6e339c57a8c3d098604cc8af8bf519a2208c8018efd1a0237d46a391ac96cf2d8462f8a351536379c62f8a351536314c79b8ce716ce10dc8488b611b460fe46f58fc319f63d046fa8e6d236246845d28bf09dbf03042a282251dbe12348af80591e593b7e54d8de71dbe45fc0998ceca2ff314c54d8f371bce45fa7e5cba31c412b065738ba31c412be657c8e6c9bcf2bd4678886f1582379a7e1cedf0b8613847e18fcb1b6e3e9c70087f31e1d2f2e6d183f918be28d45e58abd1ad642446d183f91bd63fec6928c5f146a2e8c7108d57174a2fc25e5cc3d1df22a6c5e59143233a469c6e28bf5193a15b4107813310de42547d051439ff634945d18e20979742441fc8ba517952c465b08da307f22c447d05177a2ee39b2543c4f7086e2a1c8a14b1198be28d47fd8d2516c242446d183f91bd62c4455e8d6b193e3f747108a9519e22bd46aa4fdd99e2368c1fc80db080a11d46d78bf517e23f744858af7163a3814747852723ad327e588909116c2368c1fc8deb193e3d2c8dd8ccd17462de47fd8d2518be388479c8ae7197605b464d88331c863a247158d269e9742446d183f91bd63d2c55e8d6b2122368c1fc8deb18be28a471991d7181644344e1830d0c2a347c6688f5b1b62470c7a44db199f233f425e87631b6236bc5fa881d057a3a441328edf0b863f2c6db90111e213d2e5d28bf0993f327c5888abd1ad642445b08da307f237ac3788f4b10fe2f448bd91bb17e228a471991d7181644344e1830d0c2a347c20d8f5b19f23d8467e84bd0e923b7c6d74c9f962242445b08da307f237ac64f8c5f23a228d264fcdc5193e3404378887f23762fc47198cd8993f265c64f8c5f1b460fe455e8d6b19d22de47fd8d2517f2265c62f85e518860c745cd8c6697f3388479c8ae702da03dc6218dbf17f133665968cd923ad33a66d18ce9024a20745fa8db1016a242c0408e230b6a350a588d09116c2368c1fc8deb1df23fec6928c5f187a2c4473f8cd51c4236fc5738e7b1fb620cc0b68a3518a62a6c7858e9919ce3cda785d09116c2368c1fc8deb1df23fec6928c5f187a2c4473f8cd51c4236fc5738e7b1fb620cc0b68f0b06aa468c32891831a21468e8488b611b460fe46f58ef91ff6349462f8c3d162239fc66a8e211b7e2b9c73d8fdb106613dc0b68f0b129636dc7e590ab1c9640445cf8437234645ec5fa8ebd104633a440e90bf1b6233f44d08f9b00b2346274cce99182e21fc0928bf101462fd2688ce99182e46ec680887f024a2fc45fa8d1122193f6e62f8b611b460fe45738a35153642446f58cf1147e27fc5fa8bf115ee208c6f34cd59b460fe42f284a7173233c406d840508ea36bc5fa8bf115ee1b4c74791d70fbe149c7028b1d163642fc4ae8f5a9623219461e8ef9162242445b08da307f237ac7fd8d2518be28d466a8fdb1ed22f148dd8ba31c4238e48048ca49e1730f462f8fdb1cf6179425380db17332e647854e7b9ff63da462f8a351df22a6c5888d251c4238e457a8ca519ce40246d091bb19e21bc42678e98978b1c7437485c3178a3fec6928c5f199a1bc42678e431cf6349c65b8cbb1c42036c77384c30b3e386a66acffb1a4a317c5b08da307f22b9c5d18e2098b72b9c710517b9a021bc443f91bb17e23a4c71991b123ae45ec66c8e6d1deb2cb46154b61973e2d825fccbf9132e3bd266dcc5f146a46ac6278cdb18b63fec6928e211e72335454a91052112467460d8b790e1e35ac7a090071a66402c0e9511d95ee28a48ba4e6198be28d454e8e6112ae44746b54b439ff63da45a18b3d1ca937d621084931ad52d865d18b6095f32be48dd4b619ff634947108b611ed237d45c08c5f146a2e0c5bc8ef91a6e3aa469091211f1a2e0c5bc8ef91ff644842108b8118be28d469b8fed16c2) (q (ReplayFast.packedGroup 6 0x3e84855911517424192764cffb1f42420c5cf8e53190e3b227d0cffb1f422e845cf90651ca62e948d091de9f433e845d291de9f433e847fd9075173e31fc01a8e531c2e17747618e251a0233948078a7b215637ac63890fb196e36bc8fa8bda9b5f3fec63f8d01173e00d471290751ca6385c2ee8ec314f637ac63890ab201e36bc53e8af31cbe2b1483386a115ce3aac7104a7ba01e2ae453d8c6898ff3fec5cf900f20ea31fc7298e251c2e17747618d15221237ac55c8fa114f631a65d18c5aa21328a47fd8ce5173e44246348c8118e241d463f8e531c2e17747618e251ffa391c807909118462b7c8eb8aef19e204447d0901f0ca230547098ab102da30fa558cab11c2605b419f9160982b3fec83a8b9f1ca6385c2ee8ec31a2a38948078c15182629ec6d74c3f892630fa634cc7118d240648eb8195212131fe63f8ec8987f10845625115a1061ae488a4af395e630fc1258c6b203e471c5914c5b95722abc62d500f97423fec8078ba523be2a4c5968c2b0bba385c5cf8e5295273fec8078a931ff6403c5d291df15ee41d468590730bba30ec6d48ec31816420c68a8fa1173e333451491691ca638946d784cf223a2c6c7258b07161a2abc6bc8ba31c41392e8558deb1c9631c46a68eaf21f62fd46788cb71a4e06ec7ea891719fa338c0888d19112a046447b8b8c99fb3b9c67e88f71eb6346288ecba523be2bdc514911d184606346388deb155e2e8c7104a939856177470b8b9f1ca5302e5d291df0d72302a839cffb1c2e403c5cf8e52a01f2e948d091de9cbf29f472f900f20e52f6e6668bdb0ca2133c5495169965a183c3fc91691632378a53dcccd14f5342e5d291df15ee34e45d291df1a16390c6874ab1956229fc55590dc9a1f36bc6878b1922d134e67fd8d391b52177470b8d1d210534e669c90ab210633ac8f38daf218637ac5d291df0d72342c5748b2b23ae347c1a9830d1c1e408474980b90a6212f474a8f411eb62e7c4e18e2520ce2e8c7104ceba10634e48558ba523be1ae488a90651a3a3fea861cba523be342c8614d1d9d262e7c7295115a22a302c5958d1c9a73360c7fd8ba523be420c69c8ceb1b5e454477a908319d636bc8a88b4b1b1e41945d291df19063b245cf8e2496973fec6758daf210645445d291df169633ac6d79061155e2ae483a8b111d86454459a8b3723ae2e948ef8d0b1cda43ec1b28ba31c4235a48c0812516ea20cc0b690fd1bb22a1c87f4e6d9ff62e948ef908319063b245cf8e52969741945cf8ebb1ca53bd677a8b4b185639b46418ec9173e394a77ac6b91c2e41942ee8ef518153aee6438ec896972e948ef8d0b165a430a588cd831ff62e948ef9151210634e42ee8e6d1c2e320c7648b9f1ca533ae8418d0b174a477c8108e93173e38945578ba31c41343e596860f1bc540863739020982b2bcc60a900f1a1e044463f901f1c4a092c8395075a0ea2e948ef50759ff641d46758ba120ca2c445068b2d0f1e44245a58de303c6475c6f58ebb206a418463f8e2499d73e845888ceb0f1e2eac8ef4ceb99d6420c1eb8bab20ea2c445d091df20ca2cb458081071bc533ae83a8e170bba36a45888ceb174232fc52690651756477c5068b2d0f1e3cf45808d771bc62c8468587f91b5e37c46e289831c8941d67fd9075173e394a609cffd18263dac7b48aa92046371a605caf71906041c80c819518452c465cf8ba116224194605915f16762f7c6398ba1162241946108e251f42385c2ee8c2b17b636a45798d05141a372c6d7848d18d234647019035155e399468581071cd2420c3a48ba31c422a546f38b491dc139965148a0d15be0d8c5d18e20a2bf2e948ef4c0b9816457c7328ba120ca36bc5d28dca9817302c63b8ba523bd31de5798a0d14524242634c8791a1d31ce5d08b1120ca30847128ffd15e631cc6348c8318ee32048418c39174a477c6e58a0d145236bc5b08e4314523e846668ba120ca385c2ee8c2b17b636a4579831720de2f44734915f1d8a046436e8bf51c3a225447b8da51e692f4618b8e431f4233345ed85531c3a349c08c82e517a2457c2468beb20963f045598dc515420e4479b506f9c8628a45068fa1199a385c2ee8c2b17b62e84832906f1cd22fac2a98c971c3a341c7a84b61a1323dac6f5909123ae21e456f836317463882848c1e31656308a588cffb20ea394a610cc7f18412c8e08891d69b97477c6e58a0d1452147456f4d839b063fee5d08ffb16463da4588909116c2368c1fc8deb168634947618e6d173e2b4c8d84d2596c2368c1fc90911bd62c8c7fd8f691a4a46ec7fd8d2516463da467f8c5f174638828ddd1bb1912432462f8bf11762388262fcc5f146a313c8448af51fbd33fe5b08da307f233fc6d79091215647d47fd8b231ed2317c51a91ab1bd62d0c6928c731746388466d919d211239b47d08dc5183630ac5f88cd71be133fe5b08da307f23fec6928c5f19fe2b9c5d18e2096472d846d183f9164636bc5e58ffb1a4a39845d18e2096472d846d183f9212237ac7fd8d25164638845888c2d1d862c0c5cf8aff23de3fec6928b231c422f2c0c6917495ff2e945f84b03a1222d846d183f91bd62c0c57f8afb17e239b45d591b0a3df42445b08da307f237ac8f78ba517e147be5b08da307f242448558deb17963fec6928b231c4247bc5888c2d1d86) (ReplayFast.packedGroup 3 0x5d08b1f173d2e865d08da2973f2e7c7fd4da39b4644846c14ffb9b463fec6d485dd1c2e394a6d1cda307f23fec83a8ba31d86177470b8fa121062e7c7498e5297472e8c5d291df173e42ac55c8ebb1c4942ae5d290ab23bd2e8e5d18ba523be28d476490ab156a43fc55e8b9f1d7638948338fa11a72403c7108c5b229e42648c08ba120c943fe5d18ba523be42ac5cf8ebb1c4a43fc557910b1d92385c2ee8da91f4234e4807911518b613dc710891b106646bc6b48d9b026613847735115974a477c51a90ab1d922abc84c8e2123022e848324ebb9f423aec84150ab9d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000000000040280010000000000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000000000040280010000000000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    exact eq.mpr (j4.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,103,106,114,160,175,177,186,234,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b87,b88,b93,b117,b121]) rfl
