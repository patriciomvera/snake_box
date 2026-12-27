import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 466060649233)) (leaf 4407731)) (.fork (leaf 1252872095844639916863203786938) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4538837) (leaf 112707257475149)) (leaf 1054795642494563965795006758954)) (.fork (leaf 76425118900227) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 123709085556937)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 54499815)) (leaf 55433817)) (.fork (leaf 123710025162959) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 35738356146207)) (leaf 66526426865737)) (.fork (leaf 647) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 47380054034)) (leaf 455590388467)) (.fork (leaf 130) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4342041)) (leaf 124802288115811)) (.fork (leaf 88521223381137) (leaf 4571551))) (.fork (.fork (leaf 136901614280873) (leaf 123705863905425)) (.fork (leaf 35736342732817) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 50064736314)) (leaf 4440531)) (.fork (leaf 4210971) (leaf 55777923))) (.fork (.fork (.fork (leaf 4292893) (leaf 693292363247137775041065943048)) (leaf 4424093)) (.fork (leaf 53959077) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 105014032031887)) (leaf 87421443301511)) (.fork (leaf 44535523123217) (leaf 4587993))) (.fork (.fork (.fork (leaf 4571585) (leaf 585)) (leaf 56351433)) (.fork (leaf 80814775779332) (leaf 4456895))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 970595771292620742025836265480)) (leaf 43432789811215)) (.fork (leaf 990414902064898750246514917392) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 66528305913909)) (leaf 46440415236)) (.fork (leaf 101716973658265) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 990414902064898750246649167888)) (leaf 1030033819615609697566438064160)) (.fork (leaf 130303739076653) (leaf 4440549))) (.fork (.fork (leaf 67626206978075) (leaf 4571563)) (.fork (leaf 135805189939383) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 26)) (leaf 129208120270947)) (.fork (leaf 866625127531762202371785605150) (leaf 681))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1010224360840251973481320742936)) (leaf 4571537)) (.fork (leaf 53332287348809) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 42334217674757)) (leaf 114912724066449)) (.fork (leaf 141304358969569) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4374827) (leaf 136904835899561)) (leaf 57269049)) (.fork (leaf 123709622493385) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4522453)) (leaf 443509318355)) (.fork (leaf 575) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4325659) (leaf 141304224768237)) (leaf 106114751766697)) (.fork (leaf 101716973494325) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 123708011454617)) (leaf 85214231765019)) (.fork (leaf 29138736029701) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 118208171532423) (leaf 56859399)) (.fork (leaf 812149115899509316028228730888) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 35736342749209)) (leaf 53332690001951)) (.fork (leaf 4489679) (leaf 4555265))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 57629541)) (leaf 53331750412365)) (.fork (leaf 4424129) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 2163392811492445440261135065858036871672676356)) (leaf 822024830477183337389646970892)) (.fork (leaf 53823291506) (leaf 451160662759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 55531042086981)) (leaf 15976151900248694787)) (.fork (leaf 56631493189671) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4243741)) (leaf 123705863954577)) (.fork (leaf 95115071037453) (leaf 4227345))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1129071441495734758279226654792)) (leaf 72018749874179)) (.fork (leaf 1059748007188411278803332268172) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 65427854876743)) (leaf 30238650343447)) (.fork (leaf 110511187435657) (leaf 4334095))) (.fork (.fork (leaf 56548065) (leaf 14844413698051)) (.fork (leaf 645) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 990405230067978467210733617168)) (leaf 4587977)) (.fork (leaf 47834058006599) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4473303)) (leaf 4325755)) (.fork (leaf 4538777) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 114912724066501)) (leaf 4260161)) (.fork (leaf 4571549) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 48453926946) (leaf 7129)) (leaf 435857973953)) (.fork (leaf 68727329169461) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 57990033)) (leaf 56171187)) (.fork (leaf 4587981) (leaf 4374825))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 737863646672391243276268879882)) (leaf 123710025162911)) (.fork (leaf 4555201) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 649)) (leaf 114912858317001)) (.fork (leaf 4374813) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4424097) (leaf 1168690358751333830316596461656)) (.fork (leaf 141304358772929) (leaf 1025081454921766890906921844766))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 134702859460661)) (leaf 44535388905541)) (.fork (leaf 461496689413) (leaf 53746059))) (.fork (.fork (.fork (leaf 4563499) (leaf 4456841)) (leaf 85218258313243)) (.fork (leaf 583) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4424089)) (leaf 110512261111943)) (.fork (leaf 53332690018391) (leaf 4456897))) (.fork (.fork (.fork (leaf 4506083) (leaf 56924943)) (leaf 4506063)) (.fork (leaf 72019286728707) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 67626072694811)) (leaf 114912455172233)) (.fork (leaf 58384725) (leaf 4276553))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4276569)) (leaf 732911280207620468745741565960)) (.fork (leaf 123710025212113) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 58384737)) (leaf 4596271)) (.fork (leaf 52212482138) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 18144022437911)) (.fork (leaf 141304358985975) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4358523)) (leaf 48934106603603)) (.fork (leaf 53330676293661) (leaf 4235779))) (.fork (.fork (.fork (leaf 470893077275) (leaf 443777786579)) (leaf 123709890928845)) (.fork (leaf 85214097530891) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53221707)) (leaf 1158785629363639204299945443412)) (.fork (leaf 45636067449) (leaf 57826173))) (.fork (.fork (.fork (leaf 4571561) (leaf 33538661785629)) (leaf 35737416605713)) (.fork (leaf 86322065793051) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 55630449)) (leaf 4440573)) (.fork (leaf 464852542219) (leaf 53401953))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 633)) (leaf 1129071441495734758279361364040)) (.fork (leaf 91818818592899) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4522395)) (leaf 4456927)) (.fork (leaf 4358441) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 55024167)) (.fork (leaf 5014110) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 66526963769429)) (leaf 35736342749201)) (.fork (leaf 4276505) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 4588005) (leaf 4506057)) (leaf 34637770743823)) (.fork (leaf 935920755438411884356153589818) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53331750395921)) (leaf 138004616012003)) (.fork (leaf 128106594902153) (leaf 58384765))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 140204577906811)) (leaf 85221614641283)) (.fork (leaf 767577834835439090877182820374) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 46574649350)) (leaf 136904298930377)) (.fork (leaf 50601672770) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 140200551833759)) (leaf 4268551)) (.fork (leaf 455456154355) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 121510330736797)) (leaf 55056939)) (.fork (leaf 4407711) (leaf 26941055115281))) (.fork (.fork (leaf 4489697) (leaf 53002939)) (.fork (leaf 4506061) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1109252612881106658073752371264)) (leaf 99509627953173)) (.fork (leaf 4276503) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 57219891)) (leaf 139105067163771)) (.fork (leaf 4260169) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4440571)) (leaf 4407743)) (.fork (leaf 112713566101581) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 931005867666333557036501762104)) (leaf 41877512257)) (.fork (leaf 437603017411) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1143928535577249675704961974350)) (leaf 123710025179351)) (.fork (leaf 53795217) (leaf 47245819920))) (.fork (.fork (.fork (leaf 435992208065) (leaf 125909316690019)) (leaf 1084509830362490931463398277174)) (.fork (leaf 140204713140347) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 136904835915945)) (leaf 1188499817268446144018875940960)) (.fork (leaf 136904298930329) (leaf 136904298930389))) (.fork (.fork (leaf 35738356211743) (leaf 68725718491165)) (.fork (leaf 122606352326811) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 85222151577731)) (leaf 124808194449539)) (.fork (leaf 4473321) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66524279119897)) (leaf 53332287332425)) (.fork (leaf 473577759523) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 16084304263614980227)) (leaf 629)) (.fork (leaf 58022805) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 49796268086) (leaf 109410601984131)) (leaf 106115691372703)) (.fork (leaf 54532587) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 123705863954585)) (leaf 35737953542169)) (.fork (leaf 1247920940039705221736103870584) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4489631)) (leaf 4522465)) (.fork (leaf 665) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 137996964618331)) (leaf 99513654485013)) (.fork (leaf 1158785629363652716749034520660) (leaf 24740957921293))) (.fork (.fork (leaf 123709622493337) (leaf 742796666782183246296282071052)) (.fork (leaf 58186665) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 841863304062557166928214507588)) (leaf 4210987)) (.fork (leaf 92918464454791) (leaf 4522493))) (.fork (.fork (.fork (leaf 53598585) (leaf 4366867)) (leaf 103915996749877)) (.fork (leaf 747768376060085868192602570766) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 767577834835439091427274276902)) (leaf 58384685)) (.fork (leaf 4407767) (leaf 4440565))) (.fork (.fork (.fork (leaf 58384741) (leaf 871577492225609516479219892256)) (leaf 851768033450220264447797690392)) (.fork (leaf 1129071441495703231432567619656) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 53286355050)) (leaf 58006419)) (.fork (leaf 34636696870935) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4456857) (leaf 1158785629363652716749034913876)) (leaf 136903762026697)) (.fork (leaf 4276533) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4563499)) (leaf 101717107974313)) (.fork (leaf 129207986053219) (leaf 4456929))) (.fork (.fork (leaf 17043571204103) (leaf 48185458718)) (.fork (leaf 139100905971885) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 57072417)) (leaf 965653078595662189055595044870)) (.fork (leaf 58203051) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4465183)) (leaf 74225826193411)) (.fork (leaf 46734143692805) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 985462537371051437238592258062)) (leaf 141304224555201)) (.fork (leaf 641) (leaf 4522489))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4456849)) (leaf 4555191)) (.fork (leaf 24740152582149) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 14844950634499)) (leaf 53332555767885)) (.fork (leaf 70926889607261) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 56515293)) (leaf 4407803)) (.fork (leaf 66527500755017) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 4440501)) (leaf 42336097181701)) (.fork (leaf 121509793800269) (leaf 57252663))) (.fork (.fork (leaf 7194383321030331514884) (leaf 5021748)) (.fork (leaf 53778831) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4473337)) (leaf 464718308107)) (.fork (leaf 42334217707533) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 42817151055) (leaf 812149115899509319876720754696)) (leaf 61029942616163)) (.fork (leaf 931005867408065628105368862776) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4555237)) (leaf 448073278175)) (.fork (leaf 4374789) (leaf 44025258081))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70926889590881)) (leaf 121510062301261)) (.fork (leaf 1267728283084202655529647472768) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4489645)) (leaf 69823350956063)) (.fork (leaf 106113677861009) (leaf 58384695))) (.fork (.fork (.fork (leaf 57285435) (leaf 836910939368709853920291733522)) (leaf 106113677910169)) (.fork (leaf 4473315) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 30239724216359)) (leaf 58383297)) (.fork (leaf 120406926319643) (leaf 463107498759))) (.fork (.fork (leaf 66527500754985) (leaf 52228882915351)) (.fork (leaf 4538839) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 109411541508227)) (leaf 98416693764227)) (.fork (leaf 70927023349823) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4260137) (leaf 4440525)) (leaf 136901614280857)) (.fork (leaf 83022322917507) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 673482905652448238364382052364)) (leaf 53330676293649)) (.fork (leaf 693292364427837485998026178580) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 55220799) (leaf 4489665)) (leaf 141304358985919)) (.fork (leaf 940910596906454227163330347068) (leaf 58384687))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 119311307448473)) (leaf 4342049)) (.fork (leaf 4555179) (leaf 4571545))) (.fork (.fork (.fork (leaf 4571543) (leaf 119311441666201)) (leaf 1044890913106887354728030945318)) (.fork (leaf 141302345244833) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 97318389293101)) (leaf 4571547)) (.fork (leaf 118208171548823) (leaf 53188935))) (.fork (.fork (leaf 130307497500845) (leaf 117110136316053)) (.fork (leaf 457066963705) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 124807791796355)) (leaf 98)) (.fork (leaf 851768033450251791294590943256) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4268551)) (leaf 18144022437905)) (.fork (leaf 655) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 130306155323469)) (leaf 121510330736837)) (.fork (leaf 113809185431687) (leaf 39192829977))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 473711993635)) (leaf 4260225)) (.fork (leaf 4309265) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 66524279136309)) (leaf 69827243532351)) (.fork (leaf 48051224604) (leaf 4243789))) (.fork (.fork (.fork (leaf 4587983) (leaf 437468783299)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1109271653573455062323789299776)) (leaf 56628003282983)) (.fork (leaf 137997098901619) (leaf 4243757))) (.fork (.fork (leaf 88521357598865) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 136904835670185)) (leaf 57088803)) (.fork (leaf 457201197817) (leaf 4391243))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 464584073995)) (leaf 118211393167559)) (.fork (leaf 4424105) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53332287348821)) (leaf 461765157637)) (.fork (leaf 123709890896077) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 57056031) (leaf 4555257)) (leaf 827006209390692394298373619726)) (.fork (leaf 4571527) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 447939044063)) (leaf 4325661)) (.fork (leaf 1079557465668652625655670014100) (leaf 478410187567))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1188490447982663666200514658400)) (leaf 56630151028807)) (.fork (leaf 635) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53025075)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4227417) (leaf 120406925860891))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 88521357615255)) (.fork (leaf 123705863938193) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 47830836387863)) (leaf 68725718556749)) (.fork (leaf 4292909) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 88521357615247)) (leaf 841863303177095435342177665044)) (.fork (leaf 18143888236565) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 72019286745091)) (leaf 45631544647683)) (.fork (leaf 53330676293663) (leaf 4407751))) (.fork (.fork (.fork (leaf 4538779) (leaf 732911281978543932467369508872)) (leaf 24740957888517)) (.fork (leaf 970605443289509498214958530568) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 443375084243)) (leaf 4358447)) (.fork (leaf 4571529) (leaf 4555199))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4374849)) (leaf 25839664226311)) (.fork (leaf 4555177) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 15971647750865510403)) (leaf 4358463)) (.fork (leaf 57613155) (leaf 470624609051))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 472369652513)) (.fork (leaf 114912724033613) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4588003)) (leaf 70926889607285)) (.fork (leaf 812149115309177476872504115208) (leaf 43085619283))) (.fork (.fork (.fork (leaf 56679153) (leaf 643)) (leaf 467402990357)) (.fork (leaf 4211023) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136903762043093)) (leaf 454248047345)) (.fork (leaf 136905775308983) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4391269) (leaf 138003542139035)) (leaf 673482905652448238364382052360)) (.fork (leaf 792339658304644129070137081888) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 438945358537)) (leaf 639)) (.fork (leaf 137997233119323) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4292941)) (leaf 792339655980340863884071403552)) (.fork (leaf 871577492225609516479488393248) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 55040553)) (leaf 103915996995637)) (.fork (leaf 4588027) (leaf 55417431))) (.fork (.fork (leaf 4325683) (leaf 4325717)) (.fork (leaf 99517413531813) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4407723)) (leaf 54876693)) (.fork (leaf 623) (leaf 475322802985))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 106115557138605)) (leaf 452368769771)) (.fork (leaf 140204578824383) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 625)) (leaf 4407719)) (.fork (leaf 35737416622125) (leaf 442032743119))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 106115288703129)) (leaf 39033669476355)) (.fork (leaf 80823433846787) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 127007486189767)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4530727) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 34637770743847)) (leaf 67626341195803)) (.fork (leaf 593) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 577)) (leaf 55958169)) (.fork (leaf 4325697) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 55614063) (leaf 1109271653573446052925511303232)) (.fork (leaf 1010224360840251973481320841240) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440477)) (leaf 139103322218701)) (.fork (leaf 44535388905489) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4489723) (leaf 53332555702301)) (leaf 473980461859)) (.fork (leaf 48856629288) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4260159)) (leaf 122608365592731)) (.fork (leaf 1005271995260933923337441165334) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4325685) (leaf 4407779)) (leaf 55827081)) (.fork (leaf 55401045) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 87421577420827)) (leaf 106114751766673)) (.fork (leaf 4522451) (leaf 133))) (.fork (.fork (.fork (leaf 43756789853) (leaf 87421711769627)) (leaf 97318390243373)) (.fork (leaf 4424149) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 117110136348821)) (leaf 1109271653573455062324326301760)) (.fork (leaf 437334549187) (leaf 87421577519247))) (.fork (.fork (leaf 4374801) (leaf 69825498701855)) (.fork (leaf 4505993) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 451026428647)) (leaf 1015176725534081272640691126410)) (.fork (leaf 453979579121) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 86322064891931)) (leaf 4596271)) (.fork (leaf 1188499817268455153417153937504) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 43435608825863)) (leaf 4588001)) (.fork (leaf 57105189) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 53332287348761)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 76424849481731)) (leaf 45501833335)) (.fork (leaf 136905641205941) (leaf 4506023))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 137997098901595)) (leaf 53582199)) (.fork (leaf 55530505150469) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 85221748859011)) (leaf 931005867666333555936184696888)) (.fork (leaf 4456905) (leaf 139104127590573))) (.fork (.fork (leaf 4440533) (leaf 4538755)) (.fork (leaf 35737416605737) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 40266702889)) (leaf 134705812644067)) (.fork (leaf 673482905652448238364382035976) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 54696447) (leaf 53762445)) (leaf 56138415)) (.fork (leaf 101716972740661) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 461630923525)) (leaf 436126442177)) (.fork (leaf 4489725) (leaf 4243813))) (.fork (.fork (.fork (leaf 4538769) (leaf 47832447000599)) (leaf 476799378221)) (.fork (leaf 138004481663099) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1267728283084220674327277469824)) (leaf 439079592649)) (.fork (leaf 44) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 99517815234611)) (leaf 4301323)) (.fork (leaf 4391247) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 72018481422339)) (leaf 52231030431771)) (.fork (leaf 128108608643271) (leaf 84122371432583))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 125907840344261)) (.fork (leaf 54494462076) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 6 3 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 688339999733990172990103502854)) (leaf 58384717)) (.fork (leaf 21441483431939) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 58039191)) (leaf 91819355463811)) (.fork (leaf 16079734143533146123) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 53328528744465)) (leaf 4358525)) (.fork (leaf 69823216672815) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53975463)) (leaf 119311441764553)) (.fork (leaf 56531679) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1084509830141125496230477217846)) (leaf 4587989)) (.fork (leaf 99515801968661) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 54352341) (leaf 110512261243017)) (leaf 139104127393965)) (.fork (leaf 57039645) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 56875785)) (leaf 53942691)) (.fork (leaf 123709085556881) (leaf 58384657))) (.fork (.fork (leaf 53565813) (leaf 4309291)) (.fork (leaf 54303183) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1163730740281207899548793618518)) (leaf 4522397)) (.fork (leaf 4473239) (leaf 4473289))) (.fork (.fork (.fork (leaf 55450203) (leaf 120406926254107)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 58219437)) (leaf 4473241)) (.fork (leaf 439213826761) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 841863304062557166928214392852)) (leaf 440690401997)) (.fork (leaf 139103053652125) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4538849)) (leaf 955748349207967563039883952259)) (.fork (leaf 99516339658901) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1105924)) (leaf 4325655)) (.fork (leaf 4391263) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4505991)) (leaf 4456953)) (.fork (leaf 57416523) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 54663675) (leaf 18143888220177)) (.fork (leaf 66528440279095) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 881482221023039860632889884708)) (leaf 4497955)) (.fork (leaf 51407077454) (leaf 4456919))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332287234073)) (leaf 95115071070253)) (.fork (leaf 138004481728715) (leaf 787387293610801321311109300254)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4342039)) (leaf 46843117578)) (.fork (leaf 112707257344069) (leaf 55990941))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4555255)) (leaf 110510650499207)) (.fork (leaf 121509793341517) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 140204444672215)) (leaf 70926620958785)) (.fork (leaf 55528894341157) (leaf 4358465))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 54843921)) (leaf 31339772813337)) (.fork (leaf 4243835) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 44535522664463)) (leaf 445254361817)) (.fork (leaf 4432411) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 44535523156041) (leaf 38655893521)) (.fork (leaf 66526426767385) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 55237185)) (leaf 57731273482279)) (.fork (leaf 1010214688548219814063071363096) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4227393) (leaf 140202699514015)) (leaf 70926889394241)) (.fork (leaf 99517816021045) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53332287299657)) (leaf 4210999)) (.fork (leaf 4235779) (leaf 466194883345))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 112705378295877)) (leaf 54335955)) (.fork (leaf 1044890913106887354177939357734) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 97318390276241)) (leaf 140202833862815)) (.fork (leaf 1049843277800734667185862017064) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 57432909)) (leaf 54680061)) (.fork (leaf 35738356211759) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 1049843277800703140339202981928)) (leaf 4456921)) (.fork (leaf 70927023825015) (leaf 41743278143))) (.fork (.fork (leaf 107211712913411) (leaf 4538835)) (.fork (leaf 4301323) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 139105067032699)) (leaf 137997233119347)) (.fork (leaf 53205321) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 46173003905)) (leaf 599)) (.fork (leaf 70927023611969) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 92919001325703)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 122) (leaf 657)) (leaf 141304224751809)) (.fork (leaf 4391241) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 118209782145159)) (leaf 4555181)) (.fork (leaf 4440475) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 56367819) (leaf 118207768879239)) (leaf 4227357)) (.fork (leaf 138003407855771) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 34636696870927)) (leaf 653)) (.fork (leaf 448207512287) (leaf 4505999))) (.fork (.fork (leaf 31339772813353) (leaf 990414902064898750246649135120)) (.fork (leaf 124801482793059) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4243717)) (leaf 52822711)) (.fork (leaf 141304358985951) (leaf 4440451))) (.fork (.fork (.fork (leaf 51809779796) (leaf 18144022454287)) (leaf 4440493)) (.fork (leaf 55073325) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 445120127705)) (leaf 4358529)) (.fork (leaf 31339638497305) (leaf 4456873))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 95115071037483)) (leaf 43488321625)) (.fork (leaf 615) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 127008827564131)) (leaf 4456961)) (.fork (leaf 117111747322053) (leaf 54483429))) (.fork (.fork (.fork (leaf 53926305) (leaf 4260113)) (leaf 4309293)) (.fork (leaf 52883652708) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 5021876)) (leaf 990414901474535384244131266576)) (.fork (leaf 68727597867061) (leaf 12645390409731))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 139103053717709)) (.fork (leaf 29140078370853) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1049828770395719859609753681960)) (leaf 46732801122309)) (.fork (leaf 4571573) (leaf 4342113))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1208304440598833875863278780520)) (leaf 4555235)) (.fork (leaf 58399683) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 454113813233)) (leaf 4276521)) (.fork (leaf 66526426865689) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 450892194535) (leaf 85218258296859)) (leaf 122606218076311)) (.fork (leaf 4243763) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 1257824460501553204927940493436)) (leaf 87420906365063)) (.fork (leaf 57662313) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 58384705)) (leaf 470758843163)) (.fork (leaf 4506001) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 139104664461493)) (leaf 4399639)) (.fork (leaf 464449839883) (leaf 4342033))) (.fork (.fork (leaf 135805190037703) (leaf 4489627)) (.fork (leaf 68726792233005) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 52642485)) (leaf 55253571)) (.fork (leaf 444985893593) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 58384681) (leaf 123705863938201)) (leaf 871577492225609516479488393296)) (.fork (leaf 56908557) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 140200686117047)) (leaf 67627683438675)) (.fork (leaf 127007083520135) (leaf 4424081))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 49259331630)) (leaf 4325657)) (.fork (leaf 4210967) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 107212249784323)) (leaf 4530727)) (.fork (leaf 140204578660475) (leaf 56498907))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 51129505521691)) (leaf 58384669)) (.fork (leaf 473846227747) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 48934106112023)) (leaf 56892171)) (.fork (leaf 631) (leaf 53328528777233))) (.fork (.fork (leaf 120407060602907) (leaf 452771472107)) (.fork (leaf 4456887) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 65427989127267)) (leaf 4489643)) (.fork (leaf 141304224751841) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4555261)) (leaf 112707257376845)) (.fork (leaf 112711552868493) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 67627817787491)) (leaf 51944013910)) (.fork (leaf 443643552467) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4292987) (leaf 103916265447477)) (leaf 4506089)) (.fork (leaf 1104319288879598739917588643902) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 140202833862863)) (leaf 693292364427837485998026178568)) (.fork (leaf 127008828317795) (leaf 470356140827))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 112713163448397)) (leaf 125909315919971)) (.fork (leaf 85214231748619) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 46734412161093)) (leaf 134705544077493)) (.fork (leaf 58384693) (leaf 4260119))) (.fork (.fork (leaf 57465681) (leaf 172)) (.fork (leaf 53331750395977) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 56154801)) (leaf 4309253)) (.fork (leaf 4522423) (leaf 56711925))) (.fork (.fork (.fork (leaf 42145980485) (leaf 29139004465157)) (leaf 57731273269289)) (.fork (leaf 58384761) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 135804116164807)) (leaf 673482905652376172523805573128)) (.fork (leaf 69827109511271) (leaf 4391245))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4473257)) (leaf 136905641074869)) (.fork (leaf 434515632827) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4227369)) (leaf 136904835801289)) (.fork (leaf 53332689936415) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4571523) (leaf 4407695)) (leaf 4506085)) (.fork (leaf 35737953558581) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 35736342732825)) (leaf 250)) (.fork (leaf 123709622509721) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 58384665) (leaf 467805692693)) (.fork (leaf 57645927) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c4c480390a660a94158823502c619f45a84b7986422a145418a7f16f21c844a0854b13962db432c8b7b090d2e165b88b6b09b61fbc49580ab0a9625745aa4b8f9612215431f84ef171a153c1ff8b8f168e26245a58b03046a058c5c0867d05d22d4420682b1065e14cc1278119029a2e125c7c2a506de291c1584b858bfe2e125c6cb030b222e1a5c5c2410e3e2bc457a883a97131bd40748b84970f1d845c2ca4506ed2e065a3898914d2299411a81630cfa2d3a5c1cb6b13ee27d44f78b8313ea27bc5bc825d155e2acc5c085d4970725045588ab704ba175434980aa97032d74349821716ff24ac5bec54b12b92dee44c83be96f32dac19080ab0e421a4c2a585d512ba2ae410b8b5c96ef234c2e3826096bb23f45ae89c1138621e4243807b086d2d765a2882f01c61d6403d8879138e121a5bacb7116d62dd426d892b0a961fbc0558b5512ba085c03d8b5d090e27a4559825c96bb18a426d892b0a9602ac3f78b5c96eb2dac5b887ef09b602ac4f689f316e7097455785d496e318a45b5c1db16df1f0c10b88fd16da2dbc4e189c716d52dbe5b782810dda1f0c1798217128201ec540848696df038c21b882f168a270443c8a7b14fa121c4a085f905e61bb25b6c9c513922dae4bd8b4510f22da63ac882e96cf0a941b783fe96cb0fd419080fb0e1626042b380c311c603644104b6387ea2aec55a899b006a16ec5b0c5d513d209725afc3bf090d2d762ea8b5515722574243821700f52d6e10c805e96af23dc5ab4b598bea2d5e38283d896ab2d544f489f104ba2ac44a04b558baa2abc55b825d13d625025a9c3eb14c21c625a8ca6314ce2d3e1f58b270e312d361588a6310aa2ca41f54b4b92362d2645d8b4793120c3a5a2c6730ac12d0e34084fe96830c4c27f4b3f82ca13fa59ec5ad09fd2cee11b84fe96730fa427f4b37807a13fa59ac95109fd2cce10084fe966313fc1d58196965f13fc1378196965b13fc3a28196965713fc40b8196965313fc2828196964f13fc1a28196964b156c2ef4b2383da177a590c6cb0bbd2c7e39f866b09fd2c7639f830709fd2c6e39f87cd09fd2c6639f84b909fd2c5e0e7873e962b194439f4b1385d61cfa588c7bb0e7d2c3e3a6873e961b10ac39f4b0b8d5a1cfa584c73f03161072583c73f04be1072582c73f08221072581c73f128a1072580c73f05aa107257fc73f0f4a107257ec4ff036a033257dc4ff06ae033257cc4ff0036033257bc4ff1346033257ac73f0e920d02579c73f084a0d02578c73f01aa0d02577c73f103a0d02576c9130bbd2bae23985de95d3219c2ef4ae78aa2177a572c3710bbd2b8e2ef803b04d52b862ef82e104d52b7e2ef87b104d52b762ef849704d52b6e2ef813104d52b662ef857304d52b5e25980cc95ab052c0664ad391420332568c58f01992b3e37980cc959b0f140664acb81020332564c90301992b1e2fe80cc958b1a940664ac38ffe0332560c40b01992afe066893b10212af606682cd10212aee066848110212ae6066887310212ade066855d10212ad606681ef10212ace066839910212ac6066805710212abe066897310212ab6066874f06812aae066842d06812aa606680d706812a9e066882506812a9634885de95470c7c2ef4aa18fda177a54fc34102ea033254ec3411196033254dc3410b72033254cc0e106812a5e4168340952b146c1a04a93836e0d02548c35906812a3e00e8340951b26941a04a8b8d460d02544c32d06812a1e3fd8340950b0d04437800095070d040f3800095030d041c9800094ff0d04028800094fb0d04332800094f70d04180800094f311740cb4a7785ce065a53ac275032d29ce211819694e3065c4dc84fe94df065c35984fe94db0ce40cb4a6b832e239427f4a69832e098c27f4a67832e105c27f4a65832e252c27f4a63832e0b7427f4a61832e1eac27f4a5f832e1f1420e4a5d832e12bc20e4a5b832e227c20e4a59879e09aa52bc08b04d529561d8841c94a723c420e4a51884e1072527c81f08392936286841c9497107443b873e949310742af873e948f1074260873e948b10741eb873e9487065c08d88109483065c4348810947f065c2a98810947b065c0f08810947726641354a398b3209aa51bc6f904d528d61e5826a946718141354a31852609aa517c76704d528b6135806f0bbd28ae13588ed0bbd28a62f2826a944f09ac13885de944b09ac28385de944709ac0cd85de944309ac00485de943f09ac4db85de943b09ac06285de94370fdc1354a1989d6204250bc1811021285646b8810942717344084a1184aa2042507c7351021283605c8810941724dc4084a098c722042503c96f10212816333881094070c0c4084a0190221bf406649ff9022022406649fd9022242c06649fb8c1220424fcc8110ed603324fbc81101e203324fac8110a5203324f9c81106be03324f8c811004e03324f7c811131e03324f6c811063203324f5c8110fc603324f4c81109a203324f3c811090600024f2c81110ea00024f1c13d04d52786448826a93bf160c13549dd841a09aa4edc6e504d527661da826a93af00042f8881093ab164c00049d3843600024e8c6f70001273e000884b0681273600085350681272e00087af0681272600088830681271e00085710681271600083a90681270e000806b0681270600088eb0681) (q (ReplayFast.packedGroup 6 0x348660c8b251846213c64c82ab1a3f0cec29d4d1d8f9e346e23780029a330ac442a836f19f9345e3f383ec9a2b12f43b64d138e321f7c3894a5d94b629740024d118176343e0948342955b311c5564c9d993a2dc2686c33b0c7534065338b2b165e2cc41f587191a0221525a8c4cd07ca16ac3ef8b50969f11541f285ab0fbe2d3a685c2530c2932e65f58cb8988331043644d0986762422632cc650561341e39487849a0b0a7c3494cd799ae0ac264fc77f0da9339e3438ce6994f2dc46538b6f193e1ce2681c25312713406630854f0b560ffc22a869899ff1b0c37a4cfd87fe153a64dcc9b11c533ee60c884e993f2d7c64f833296bf2fa45af4cf986ba0a5267bc29f025633d603185a699e704ac03188b696b330d45ac4b57927a25d25acc3b90dd22d6408e8b5699e326a4677c28b169b05345a68b4b049d339605087e719ca20fa676c6870e35336e66d85a699d71a1c1cd8ce98b4211225c3cb8710020102673c23d00e52d261b78b49013d33962d088ab089204dc3438ce1047a09dc0394ce389d219b2670c9551802193a66fc73b0f4d337649584db08a222dc66dc063104204ac3a884f908253366209812b00c5335e5958b3107d62d9e42a8b4716ce153a64ecc9d045d2ab65568af515f6067266ac0e911b5334e5bd81f899a3238c667c70b0186159c4c04ccd8ec213ba5a6c1df02322d341ff4cb980ea25c465c86e099971764664c94703f6331e33b83db16e133164bd88789987317c228870b1302159c06188e301b21b8c0e985410b0210bc3a8833709f21cec20987a702560e94031815b0b4e246414f80350d260fd449581150a962d5444c8b6d1282257410b8c9304f1330641f87e6997f13a40cc4cbd974e30cc5e28a51930629442b44cbb986613745e2856899731dfc1654cb798fe1aa265acbe9032532ce41081a50ea2202a655ccab138221e421b8b7508a21c2c4c085670186238c06c8820996329bc1d64caf97d62c0c19886a9058e24d43cb853717ba2a6c54f8ae4995b13f4545826694170564505822a99572d1441780e316ea114438589810ace030c47180d9104132a66368940994f24ac26d8451194b1c2c410898101b2159c47180c2994729ec2434ca18a961c8412e4c9f845e32764c085670186238c64dc0d9104131de63b89be9933312413b886d17ca04d264bc3431922063264ac349025221ea5afcc11101d2db64e58b5f16d92d561908659070a152c49587210d262d52649ca7f15062d72648c8d50355323e5518b2508660b6c3c84c85990a1e42510cb9f1442278c51d89fd0ade01a407a81e90eba2e5a646c33b137d322e0dd8833126a1b542624c8986ba0f72643c8d506913216496877f1369320e274851099030b2c63fc77f039531f60e5877f09f531ee36a887b126a2354419834903762fdc2e94c798c7631de19d801298eb0d3c237800c98e726fc19d89ac96f32a145418941139627c45b6848716f20efc5aa88990d2631c432c4b7f93d227ac2ea89410d262dfa638c92b0a9531be5b584db08a20622636c95d042d2dc60c4884302ee2dc25c3c591170d2d3642a8b29165a2d34630871914c2299c6354b4d8d32115411a85ab054a0dbc5a64c6b87d60ac45a38c69854a0dba633cc610e31319611a82a506de0ffc1c5854f126221544ce8b2918c711542d583ea98c3262433e4b47968e058a5a4cb490135317e3f78b7096d702ac5b54b6f90c62dba62ec6731161316e04b891698b3184414c4c578ee2112a62ac3650061314e4cb868c98a30c743f54c4f89ae05ca626c8c90b6d312e120871e98930fc40534c479246188a622c2b50f19310e231810c98830df40224c3f92b2195261ec2ef0f7d30ee252813e9873224c2c24c3784261b9a61ac3b700ed30ce06e882a9863145c0d84c2f86a6005a616c9a10d3930ae19487f69853234c2e34c2784a21cba612c4df16ad308e0bd8b569843233c5ab4c1f8b7e2d5a60ec24b16ad306e3928b5698332d5c1ea85de982f2d5c04985de95db2bb45ab4c158a5a2d5a609c1c116ad30461b08b56981f00b45ab4c0d93262d5a605c68916ad30263f48b56980f13545ab4c0582de2d5a601c27d16ad30065ab875316b12ffe5ab80db16b12ff65ab882916b12fee5ab851516b12fe65ab81af16b12fde5ab835116b12fd65ab801516b12fce5ab899f16b12fc65ab869b16b12fbe5ab832716b12fb65ab84e316b12fae5ab87110bbd2fa65ab83e30bbd2f9e4798b5697cb17b45ab4be384f62d5a5f0c67310c12f7e339838297bb19cc23d834097b71af45ac4bd987122d625ebc96116b12f5617b8b5897a72d64019826a947728ec5ac4bd196b21a3c1354bcf924a2d625e6c62516b12f2e15b8b5897931e3c5ac4bc788ca2d625e2c10f16b12f0e42e8b589783151c5ac4bbf83ae2d625dec37f16b12eee5ab869f16b12ee65ab832b16b12ede3fc8b58976b2d642728b5697672d643988b5697632d5c2028b58975f2d6405a8b56975b2d643198b5697572d644b58b5697532d64123826a974f2d64391826a9437286c5ac4ba596b2096c5ab4ba3881e2d625d0c0bf16b12e7e49f8b58973b19045ac4b9b85a22d625ccc79f16b12e5e33981be972b1884269852b0e0608a441f81370fce21b41f6807296cb2d9408a4b938f0e09e25c8c01316f70cec25d4b4b9696) (ReplayFast.packedGroup 6 0x2e324e7c35b170b1744091866f012214ac269862103122d141d981ad11c6030c2b389810e1611445c282171a462084665837907652d1602186e306f22d12655ccab0dc6150454282789957062453e8caa968b2df413c4b518d322d4422a4d23992609e2636cc6d1a462d12636ca8304f12d160c48a7b19552da65b48b449b7737a46dd854a9bd337a463689cf1386379a6f4c9cb1bca25026f3c97b16b937966f28de7019a22941a04de79bce20443f280cc9bcf000446183409bcb37946f380010b620d026f3c811063603326f2c0cd02a60d02694cc35053622526f1ca2f1866286c4668bbf0ad1318601a8720971331641324b6d9926085c5428a830cb2257444c8b6d12812dd653f8db916ea11440c44cdd98aa243a6f0c28314720e8c50c8de0968f30e42e94cc396fa1b8c021862109a614ac048866f156a330c17482cf161221545a382a511b6337422a8b0317121b0c6308de30e31318663085ab07d6298c6944de3961221545818b890d86299c158836f0e521e126f0c75b117200ba661caaf14ca0fac5be86e300861884269852b012219bc53488210e32330c63088db0b56115466e4cc3956a2acc558879d059e25d4174870313ea062441f85d50fce02846614ddf98922bd4577811f183e1ed268cca471a3136566198be9185236544044ddd8bde0cda513ca27144a04bc0348ba714a22ec45cb4db794d629a45328db69bb727144e18671054e08844fd4b6198b61bea5b5cb6b04b9317e61682269b9f29245d38bb31b9d329e5e880f9146207da527cc590996293c33d4c9d94fe09e42a086e3185a062464e8ca7112e0cca6cbcd970312114426d8c5f125617545b789e90e7218ac12e4c6f83122aec55a845118de317c5b04cc981b233226eccc59176a2ec44c24dd793fa07a26eac70117ee24426e9cc2f009137464ae85889b4b22046d286e10efe17ac1658da89b9f201c5d881a3172e133c1464dcd923a1b745144dcb90fe123c15383e704421e8c0fb805f141a28144fd4dc98ad6123a6e3c48f0ad61e8a6e2c79d12e9370e39487849b831c0c41f4dbf943607f25a4cb49056136b633981d8998302843818cc0970718fc1cd85a108921a1c38d8b2f139a09e408381890b0232ac371854101421f9c41f870312ea24f41748b831b5a20826dec45f1762186a6c9cc331b2536ee4f689f316e603ec38589810ace030c47180d910412e362c8843d065e02f40f88157052e00ac2d988590f0e1c6c13c8687171a112427785a10c7e0e6a6dcc0e3086e20bc43c89c1168936de6328d2b9ad6319a5a8cb511a5536d6378839c9b6715041054db193021c2a6d7ca4918662e9c4c1812d123a20dc3558b97176a201a6d6c751053e36ae27c8cd999b2169a6d4cc3f12e22a342ac4b73864224ac390869316e529466198a1b14a1369e6198a1b039a2f340fe4da597d617ac03a4da395da30e44024c698b02074c05087e7107e1c0c4ba893d05d22e065358b8118d20ac26d0c1d30b012df653f8cab03112dfe5768c39022e23725aacabf157a2aec55a832116aa2dfc44c825d16da1c845be89409b3f01945d987d896a72cbc5958b47846a2d1c6308b529b3b30a4084875b0fa1334606c8cd09b37332c4104d9988de0d3a6cbcb6b09b611440c44d9598ee203a6c9c7c116bd2d6e51d8c3914622f242238b5a9b2330cc3e082c11b15363661c8bd11b19363e3c085e9020536364188bc70ac5362e5f4880f1b1331dc5bb4d879aea31e45bb4c91869232445bb4d85985a040a6c1cc4915ea2bbc670897d193f327c0e54d8198620e9a6bfcc291466150c0ac4d7d911e1d2a6bdc2350c2535e60b587dd11cd35de57685d3024a20126bacaef15e207aa6b9cc1908662c944274d71858e26cc5854d6f82b624626b6cc3915da20141b684f299d70cec4064b9385d233c40f88157052e00ac2d9885917261c6c5c78cea9ad72c9c5968b6787d62d9c1584c41938631026b4c39d0de20b4a6b3cd030f9d3596209848c9ac7114462f85d49ac32dec4d64d5f805217ac4b84d19948a346269ccc3915da12d42198d389a5f34bc5308c649a6305ac6984d01966221542a78d0107fd33ce2098cf3066535761ae80a29a032cbc6804d5b97ca21b43064d019a0229845318d598e320ac46308cd786de08d41524d019a02335a6abc86d19c935565ec89ba9aa711541f285ab0fbe2d4a6a8c8650f2a244266eca47148a33726a7c70301e53536153800b14d9352e41a84ee9a932bb461c854d100934be69583ff0716153c49888551a5e0ac265cc5eb1971351e62489ba9a8b26740584d4389d206826a0c4a30e9534fe5c684ee9a7b315c3874d3b8b421db41034cfd99fa215269cc4c5192a174a69bc8210ea213e269ac09f07d62d1c3094d3380c20db44be4cb9983a1a1465c4d31855e014a697c99d165a115438c8d2d8fbe0f92695c4cd046a0a941b782b09a3310f45a6859106ee2c0468c4a5d98922972665c513199533260c78cc8998f21f46634cef99de007a5a5cb4b0b852dc61178b7099e333c412c4b4d969a17fa694c2b10f0a0dbc3944d278c760cec0fc4d139a2621225bcc931133a0ac266ecb0316120ddc42a82b101d2267437a89310d8532760e98581085e0cdc39d87a7074a131c64e8cdd053e1b8c2a5854104f2324c6368b789a4b09e4691c5410dc5))) (q (q (ReplayFast.packedGroup 6 0x41a7adc0350ba93d661f5809f0b561dea689cd1307d534b604f87191a5a1dea6bdcd7b013d3d5e366849e9a2f01cc68b8b44969721543c28b4b0a9d33fe67f88549eab215402680829ea7010421e86a69bd7010441a88009a8337ac6a04a298de215dc5144b978de210fc5cb4f518de21ea25dbc56b06aa2eda7a7c56b01d62e5a7a6c56b12d13d2e2b586689e9315ac11c4f478ad60812599c1290f662cca585c1290a1e2c2a572c12908ae2b927a2c1290c613d0e09489bc9e8304a44c34f3f8252190a79ec1290b693cee23781a916153ce623780ff15c9273623788fb13992f76237873317b93cde237859e9e6b11bc3254f3388de1b5a798c46f07e53cbe23783f89e5b0cec1a68b0a9e570cec05b8bdc9e530cec1124f2786761d1a792c33b0475375e06082c91bad3c8e060828d172d3c8606089429e3f03043244f1d818207ca536c915103229b2658c915093632c278dc915096d3c6648a86469e2f245416c4c038a16083c6014f158a161df45724e6b8a161b047354ac18a1613b45604f138a160ef44e64f118a1605fc5ee4f0f8a161de2786c50b02d93c2e28582429e130d742ba8b329e0f0d7417c8e6a9e0b0d7439b8ac09e070d743ab89cc9e030d740684eff86ba1a0a77ec35d09093bee1ae84929df30d744bf49fb8c3208844fd4ef78c320c8a77ac619075d3bce30c873c9de318642534eef8af20d1c5364eed8af200645db4eeb8af221c46eb4ee98af220dc5cb4ee78af21d0a772c5790cb93b8e39c824505753b8639c83f508d53b7e39c892b16dd328e4a08645070a05126e8c9410c8a37446514edd8efe22145994edb8efe00445854ed98efe23d46014ed78efe14dc5724ed58efe095c5604ed38efe18dc5ee4ed18efe1082767c7b719613b3635c8cb09d97034c5364ec9833e29b2763c50914d93b160d98bb69d870b7c5db4ec1840628a275fc49514513af60908dd69d7711f46eb4eb98f32375a75bc5571bad3ad62b78dd69d6705444fd4eb18ec62e5a757c069172d3ab60998b329d570b8c5994ea990462c2a753c84d15c93a964b28e6a9d47060c5604ea18b9e2b0274fc8d915813a762e58bdc9d371fd44984e9992ce1bd274bc1bd11b53a563f380a09d2710bc19b4e91904e13e2747c0fb06413a361fa81149d171cec16b4b7193022dc25b4c4ab16d13a2644c8b69877e2da26d7cc290f3618ec16384070e6e004c27b847107fa2b026c3cc3f1b0d373e6e78dae9a73314c69c4dab986636aa6c1cc531b05357e61f8d5e9aa330b46a84b5597ae2d5265ccc3f14922c8c65c4d8f985a363a505cc29141534ce6298d329ab730b46ad4d5598923552743cc4900093a1662980609d07314c1854c439886114a740cc430ee939fe62188449cfb30b44904e7b985e1a5a73ccc2909ed39de61488e09ceb30a42eb4e7398522022738cc550c1539be62685949cdb313410e4c35986a042a735c9ff0f9139a661487d09ccf30bc2704e65986a216a731cc350a89398662484989cbf305c0dd4e5d98921ed272dcc490269396662482e49caf314c33a4e5598a61f52729cc2d07a53946616808e9c9f314c2624e4d98a625f2725cc4b01dd392661f83949c8f30fc4b84e45987e07aa721cc3f00a53906616860c9c7f30fc2ac49cd939a10d271ecc35028138ee62c85dc9c7331640644e37989a172271acc53132938ce61681029c6330b41564e2f98a6070a716cc530a5d38ae62983629c5331641864e27987e0232712cc3f07a1388e61f890c9c4330fc1114e1f97761fca70ecc5b0719386e62d804e9c33316c4354e1798a61a2a70acc53005d384e614822a9c2330fc37f4e0f9492201a706cc291159382e61484be9c1330a42d14e0798520562702cc430b79380e5f580749c0330fc3634dff98520632691cbd11a452d1e5768b46994f30e46534b7f95d62dfa6feca3714a1375e51d8dd69b7f30cc6df4d49981a35226bacc3f1ae935de61c8d76997b28dc65e4b5f98662d7a670cc4919c12f4e6168dd4972f2e9c5cb4cb197a632c26cfcc591b3d36f66168dbc9bf7312440a8bb50a05369e51784dd1b4d364e5748d929bcb37941d04df9989228f452083351746140a6fbcaed181a2d1a6d5ca1b1796260a685c137115620fa6b9ca6f15e62bbc6478d731a160fe267bc46f0b512d5662488df088226ea5b1ca6f1832072c29d877f06761aa41558b4715ba213a691cc3900be08b42b14ddf97ca377a5b9cb6d0a962dcc14f818898c330d43c54df39be60cdc39d87a7074a056c0c4891916da152c55d8ab513da27cc12e8c610ba9334666886e31042074c2a085811a462d8c3a88217022a13e45aa841319ee06225b1c82116c61d446d587729beb0cec38e4ded908228c46c64b53843e0a446614d19893e20fc36687029b732ac45598b771b0e1abc5ee835d0f2d331635789b506ba1dfc409853715ca2a7c50e8500938f2a7c2804ca38bf20a0421b8ca3138e270c6624ca3994636e26b7c73b0f4e0e946b74cf183e233c405e832f1a320a945a9843d1bda16426f9cb8d0bde2082665cccb10412e16197840c99a320846688c6e939f29144e78b0105f6020c5c2852306ed273e4e7865f10a9273e48289ce9be319bc6f7c091172714ac6cdc4d30c422d165a283b31b352e3609d8deb9bd62e346db8b929bdb36dc1744deb9a02) (ReplayFast.packedGroup 6 0x37c46e0900a9e2b3c5450e8b1f0a1617844e3505f95ea2bbc6118e609f7313d47574c0398062eac7dc505d9c1e26d4739500996122c0c804505b948a333282cce7d20af3d243d14f67964601c47b34e4b95ea2bc4725505595722adc76950299b6e164260dcc1b0bee228c7d89028a0a718bc2938ecca0a340ac770892f1cbd413e5598ab117b93f167708fc516dd41364f789f51a0a2daa825c3671efd2cf66a08d3696872d0c59e8e82a0932aec78450479ec2358c76f8aaf11fe2daa642c63f148a2e146668d010b212c3e15f8c6695fb304410a8ae905b62a8c5988c931b162ddc3ee8a91136a004c76d8c8d15fa2c3c7b54afd98522bf457b8b2315460b6c6428808a08b085444b8ee11ba1410e68b8dc10c7e2d5c1cd8cd119d2339a623c9d9134e282a736cd471d0e39b420c82fd1de6311a736cd471d0e1064736504198be40fe5bd8f9ca07b34145b5503b8a32220413b8e4519c21e0c5564b459ec2358c5578b6a972b2e545a24d1d9a3a317a7fecf631ff940e65e28f80a06f2de467f50359b82366c0828d16a0672f1c719503182f23e02817cfb500fe3732816caa51c1d3a466388e9119b240ac5578d04a0573d8c650502989f62e22813ce95001e342a812cf5b194140867b19020a047358c7b089e916d540865b7901d1dbd407e4e289c912f63da280ec9e91a0937c66e28df11b82406e74a8cd0a03317146584ba997b62ea280bc9e117463aba6a9c4cd1aa540566318a6718cd404e5228d4ea0233a1c6aa8419188d403e64d8ccea01b29145a6500b9d2a3fe2804ccff200f291466a500599da2db47f1899b13de3d7c5578feea00740045358a6914ca3a6467f8ccb16522cb468950019f9229ac5bc4fff9ec627d44f78ffc9c5b28f451f8e2f0d7638b27fecedf16de2abc6824ffb93ea358c4f78aaf1ec22daa7fcc1d31a4a16047fbccdb1f993fd65f18e409fe72db476d4fe79fce31aa7f8c9ef16d63f8c4fa8f5b19422db46768d050b02336a7f7cfe313ea3d6c76f8ee11a0a2db47f0ccd919da3f827f6caa71552317a7f5ca6914ca3fa66bd8d351fcf2c9c6334fe5888e2d246834a819a8234dc66c89f513de31c47e5cfcb1a0937466e88a810c8a19640a24a8194fa2a045ae4fe39bba35ba7f0c5811a6d3f7e66d8f629fbb2c045918cc49fb71abc0098efb16f636043de8c5e9fb3113c2508fd79ce63f565c88c5e9b232f8c5748aa516be364435b8fd38b1a383a7e8caa5182e2acc5808b03164633147398b77152216345ee8f9a9f9f302c7b74fcd93ea27bc5b94fcb9ec62abc6504c5d93f227dc6f281f518b93f265348a65099a2d3a7e3cfc713ee27d44f78f631a0a2ae455b8aaf1bce32846544fc793ee27bc6388b6b1f8b2acc5588ca91bcd322e4fe8c171915378661c8c531bc131ee61c8aed18f531764bd805d18b93f0e2c58c29147236346b487d09b172ba46198d8a9b4b2c8c5248da49d130174243887912820e147444b6980ba121c43c8645008e2da26c8cae9182236427e0cbd118720d9c2b14d31895230fc6984fbf943a1bc42ed894899f729bc094891f19f53ef658f846f0e82271a7ddca1d018206444a44e5f93fa142c1448e5e9f730d7420080b29f6f2c7c1ae8813138d3ed650e8619082a25227d9cbab0af20e3c3314fb194de1dfc22c8cfa9c3f1dfc34a8e1e9f5f1dfc39580b29f5b2c7c3bf80cf138d383e4fe877f1066397a5d4cba9032a383a7d5cbab03c6198a7d4ca6f055633ea7d3ca6f013a33ea7d2ca6f0c2a33ea7d1cb1f083e271a7d0c9fd0a42397a7cfc9fd0ebe397a7cec9fd01ce397a7cdc9fd0876397a6eac1dd185a1bac2508dd4992f2ba46198c1315462fa46148657092220f464b82669af32fa461984a91af132ee50d8a351975348653785f71a413e665548c2b05653e5e5548c2b0c3d315e62b815e9f2b30f457881689f27286c61986d89f23286c61989829f1f314457c80a89f1b30dc04c4f8b986e1c1a4f2cc2b13ca206a7c4cbd118721b4a7c3cbd11872017a7c2cbd118720e8a7c1ca1b1866260a7c0ca1b186615a27bfcbd1187207da7becbd11872158a7bdcc3915da13ca7bccc3915da23727bbcc37073d3dd661b86d09ee730e457681869ee3309c54e88b49edf2fa4619880e996b30cc65a4f6d97d230cc4734cad98662fa46564f6b98662fa413349e798662fa427e4c47988e279c4a64f6980ba121c43c86591d1131065218c409c072924094888d1c053d9e524846f0afe380a67aca490efe1b847014b71949204e47014b8d904206945c685ef0d6133264108cc9034937764108b8d1bb935964d783331aca2dc2745c9af1d1633d26d8c9af1aca36c2663c9af0186331a66fc33319be0e942634f6586662dc406185669a0b062468285d49ac7358c0c44d6f9ade06227b1c189053e0c827b0c18908a2136a7afc25d0e7216ec2354b6f84ba1ce43908b6e9ebb09742dd81149a8b0ac46a28784939f0ac43c289cf064a18b266bccd70561332e158832505852d361bb80410ec220025c2c37705d22d345c24d4f86ee01045a686a6999b33341bb4cd599aa0dda6f7c2e9093e37bc49e805899df0ba40208cef08193456174843d17092d5e5ab82e89be337c416782e899e304dc1038cf11a292e4e5c98229026d366e1038d4f1b3536ce13c874b1b66332a676c27919da)) (q (ReplayFast.packedGroup 6 0xe6c67490a91a7e18fc1cd8ce920ce3c1457b90ab1e0a2bdc5be8b6d158e077456681171fbe34fc830900916ae2e046834fdf9b823a540e985811afa3f7c74a81d30b022df47fc90612012291c5bc8d3f189a2dd45e380ed120e262c0428c03208637bc5c580870c0e0f346818c7f1e86423c62a902f1d2a074c2c0906120122de45ba894f1ab236ac32b8e4b0a4e0c5c7f44dab95e22bbc2488e44a05f13346bd8d37205e356467982d3146a3d446d550ab9fe23fdc5ab8cd91b823a540e985811a6d42a680684711fe23fdc66c8d370b02074c74a8dc116ae39ec853d0611a0e4022852cb9913c63ad2851ca591d9942865e5812f145e29427cbcb9b03e941f65d88eb49ab32dd457a8aef183e40bc72e8bf71c9641848048c5b062e2e2468388471ab1392e7c38a351a6e33ca782cd3f0c7e0e6c6748c4d15ea2bbc78281d31d2a37047258abb158e07745668b57200a03b44c58c0320fa3d5a725cf0503a63a546e08d3f20ce18fc1cd8ce91fe22d5c5238e7b20c2341c8044f0d9b8234fc31f839b19d23fc45ab8ddd1ade2cac57c90612012291c5bc8c4d16da2bd45778a7f1f7e03b44c580851a163d5c69a8ce108b60dcc7868cf91c962e2c1518f969cf72cbc5958a29a13e335a782cd3f20ce160484e8dc11d2a16047498d6f1a7e419c6268b6d150a2bd45418aef19a23c1408b824d1f7e03b46018ce11582116a782c5811a7e2db47828ac703ba2b345148fde9e0b334469f8b7d1ff2314c8338c4d15e22a1457a8a8315de3a7c7828d0303920dcc73d8ce10226300c29290430922391284fd09718d53fde5b6909b18e1427684e8abb1fee2d5a84ecb6d18e234dc66c909b9a0a27a481550999a6a35ec84bca6118cd3efe4cd8f5f1dc242564f48f5a9fcb28bc6d5508793c624cc75a4baf946221047c250758a4e0c5c6dacc6718c53f7e7ef8ee094532df47fc8cd1189a2bd457780ed1316300c6f7907d99c22e2c67c8372a0cf2ad44fe8ac520ce41f41fe82c1212633645148b09169528a669f8a2920c2402474a8dc116ae2e046834a2983a6160469b507da0ce2ad44fe8b7d16da2c2483e892f145237746b78aaf156a2c247b18cd91eb627d469b858103a63a546e08b57169634fa514ce8d20e228a44fe9061201228e46da89dd211536d6523900d16f227746da8b731d8e37845a786db1c2528a66be8b3d1502074c66c8e9516e637045ab8d3f19fa2d4436d8a29211941f68338aaf20fa419c55a8b7d20ea34fc5ab8dc11d2a074c2c08d7d20ee41c46d08e8ca1272db45848f6316e63b848498fcd171e0e6c6748c4d16fa2c240768907010a2ebc848904319ce34fc0e98cfd1afa2d445e39089129e23a48438f88975f41848048b7d16ea2bd45778baf16ea2df45848cfd16a2253c7f28b0919fa2d444a7812f171e0e6c6748b7515e22bd45778e9519ce37046858b5719c22144681909508d2195c71f8c551b5633cc59e8ded1f7d42562488d749fcb074c2c08d7d1a6e37b46d84baf9a7e291c5ab8c0320862de46e08ce11d2a21440e98d030b0235f469b8bc7175e423c62a8dab19e620f46bd8fe5099a253c7c3509396964032848cb0921222d2c69f50919f9a2df45ba8af115ea2bbc5ab8c031b82338474a885103a6340c2c08d7d1a6e28d467984910cae3912847caf115de39242348e3ea05f2bc45778657107a39225d7c12f1b922d3c3d18f86a11b27745054a2996ea28cc6d84de193e6277451c8bd11bc227cc4f889dd14722f4450a8a1703aa3e140fa812705a63c645d38fb51452183c8464de19c1a19c436789771e3a3c6404a8f871bc22ebc480902ea11b240470a4db5947233646da86db1c2536d683090092002420a763d06120122de451c89fd16e63b1c0848841169e3e141698db51c112d3e2668527062e2d3a845cb0919fa2d4436d8a391c253b1e36d8a3902123822843d089161234fc67e844d1432385431790869f7f4224474894f13e627d45e88f871f0a2ebc2268a191c2a01fc480862f1d7e3efc5238ec6a1132c2469f8cfd0a4e0c5c843ca471a56335a842c99b1bba35ba841cab516122d4467e8d371a7e42062c0907f96ae330666081d2a0fb41848048b6d13ea3f8c54090011eb61b6c7469071147227747095077a0ee41e283dccd91ec541e65578b6d18e2341469b8cd8a0ef28e45b68b751a6e33647b18ee120ee1b3c78c8ded1b6141de4ee8a0aa0eb2c245a5507396122d2a838ca85192629fc5b4cca3138a27244e58b68a0df003c80b506d97363ee26d0cf631a6e3362833cac3158a1c9c31590671b4141968328ce0a0d72c0c80950699a063cc45788aef14fe35d45f0ce3f05722f82833cb091695368655a8b8f073633a45578b6d1a7e40345238da120c240245bc8ab5171e0e6c6748aaf189a2df457a8aef19c2419c7fc8fef1d2a262c0428dc11fd641947ab5067989a2bbc57a8ce1156a2db45ab8dc11d2a074c2c08d3719b23d8c770898b010a37bc8328b4920c2341c8044da1980603b47f78ee116ae3d8c6e08cd91d2a368469b4c03971e0e6c5be8b931a16402e8058b56a0cb307c8324ae1946604247044fa994660424706506586e633e40808f431a3e116c60b8a85181e419415188471986165c7d48ae1180541966078e4b17122cec831c597198540362c8906116064032830cb7d1b8a) (ReplayFast.packedGroup 6 0x266c8428f5d21662db48158cd920ce41848048b791c96253c6ac8d3f0c7e0e6c6748ac31fe207742388ddd1ebe40345e381711f0e28c47454ac39586356469f8b6d210a40ac66c8b571b823a540e985811a6d2b0e73d90a6a10b2ad45be8b6d210a34fc56190851a7e2b1455a90671c160ff4160900d114e41fc5c090a6a0ff2d5c8218dc120c92b0e56190b3015e35f4540907ea0cb05c474a81d30b0241945a8894f1a6e33648485065a0c2341c804508596122d2a848cc39189a2db47b18ee1178e03b48488f8695873a347b18cd9189a2c2455a8aaf158a2b0c8428ddd167a35bc393862b1eb63b8c4fa8d370b02074c74a8dc116ae34fc523906b19fa03b44c5808520ca2d22859cb6d20ce382c83890b3205642dc6db8d3f2166313474a8dc1213a350480288b9201942de0e985811a6e3362802ce951b8218fc1cd8ce9188a1e4c468836d1fe22d5c57b8af91d0a15948348233208536de5b690b3205633646db8d011a6e2cf42c081d31d2a37045ab90b5117241aa85acb8f073633a46228c4d150a2a0c3c988d11d3e41a41198ce6a16736345be90b31a7e2ad45b68e951b822d5c540872711724032859c1d31afa1c9c45c900ca0cb2ad45c7839b15ea2bbc6e08d0b20ca3d5a6c6cb091695382e5238dab1336382c6c68f5c9c172db4705902b19b242cc830900916f22db4705902b19b2392c6509071216a4014626906717c241c285acdab14463d6a859c1d30b0234da6c6cb09156a36ac7468aaf1eb627d47b18cd91a6e16040e98e951b822d5c5a58d3e97c32b245668e951a7e18fc1cd8ce9188a2bc45798aef14fe08cc45c80fd19ce2f848065005a0c240245bc8b6d1c1640ac66c8e4b194241c48028d011b6e2db48158cd91a6e16040e98e951b822d5c5c7839b20ce3134839cac9159a3a546748c4515e22bcc5778a7f046622e407e8ce720d62f8669d8f0b90ca3a040ae82311e1634345f08e44a00b41c46d58a231eb5382e838906120122de45be8e0b1d2a370455a8b8f073633a45629071147241848049067188a313457a8aef200a41cc69f50059d422d5c7e6900119b2253c69b8581200a3a546e08ea120ce24bc45c900ca00b40145e38f8718b605c4806823319ce41a4428856519c23a1460187e11eae0e0407e8d3a9c17074c7fc85811c16419c5848d3f19fa34dc5a88cd91b1a24bc45c906a9c17382c5848cfd1a6e2d4466c8a2316e5382e69b8cd91ec62dcc55a8b57158a41c48338c45189a2db457a8aef046622e407e8a23208640346cd84cd125e3b8483488510aca33845c9828f0fc235ec7058deea16333cc5e28f829c172d4c1c08e849447253c36d8a3913ba39a450a89d71efa311c6f9cbb11d5d42a642f8cc29b1b253c36d8a3916da3d8c5b98ee11b1a28544ee8e68a0cf419c8548df3144629b47468f6319b234dc2c081d31d2a37046d58a2313d23a347ad8abb13de2d5c7f18d3e94db41848048a4716f22db458490711472276c81786db0d9e25dc5a88e4b1e3233f466c8f631fee29b47708865201a2d3c7c38bb112663baa536cf1913de2e645e38eeb1f0e348c53a8a6c9fc72c245a54a23a0ce37cc8548a471b5641848048b7916da40ac66c8e4b0db6266c7ae8a2320e142b672890af980238e2750cdb71a022d5a511ca3913ba384a6d5cddd1add37ce6f98dab1446336267cce8b13ba3ea2511c1d30b0234da6f9d067215231345b68af515de3a546e08df31b56336459e90a920c240245238b7919b2392c51190711bba1b6c67c902f14663a2a67cd0a920c240248338a4716f233647258e95144641c469f8d01171e0e6c6748b0919fa1b6c5b68ca119f241ac7508ce7215a42ba6f9c63f213a37cc1cd8d41140227bc6db8fe319d2266c7f88ac7159a15343c98f5f201a03b4483898b1806339c7ab8b8b010e181c8348c7f0b1a33826f9ce951b82418480490672152291c5bc8dab19b2392c36d8b6d16ae2aec6f98ddd1ade266c7058ddd1ade418480490a9148e2de466c8e4b0db627a47ad8e8d20e240bc5198e8a9c1732847ae8f5b20e227c470581f513b23ea474550af9c1237746b78f5b02123a2a856cddd1ade266c5c7839b1b8231345b68af515de2b1c566854d1ebe03b44c58d0b1eae2e2c043860720d231fc2c68ce093af275c5428a7f13e207547444ea19bba35bc4cd8b8f07362db45428a83120e14943008f5f1a162d242a68ddf1a3e3a8267cce091bba35bc3c98f5b02123a2a511d0671bba35bc4cd8e8d1eba27a47ad854d0f263b8c8358b99210d382e66c8e4b0db60754704ce091446382a725d06120122c245a8900119fa34dc69f858103a63a546e08b5716562cbc6a94daba0c240246d590671fee2aec5c7839b21523d8c7469071159a2b1c5b6902b1f9a291c6268b7d16ea2c2457a8aef0db640bc5128a371c96421c4998bb5174a2e845cc8ee10a9a2cf46a08d7d19e6074c74a8dc11a16427469f8cfd19f2377c6708b490bee1f2c7668c6a9b572d446834cf99d2a3704608839b19d2313422d837319c633e47288b8b12b636aa725cb091c962d2c69f4e4b95762df45848b571b823a540e98d7d0f262d2c806502f93b6384a854d02f215136ae67383111ead35665848b4aa05f2c245a54fdf8b8a4292855c5c108e23efa782cb6d1ec63fdc0ee8ee0a153419c69f8a470c7e)))) (q (q (ReplayFast.packedGroup 6 0x2c24393862b201a33f47508b511b8207fc74a81d30b0234dc66c8f6316e63b844f889f320ed3c368158ca119b23d6c52389f113e62de45c78e4b201a07fc4688fbf20ef36f40c281f51736269c7574fe3956a3f8a6c6cd8d1d2a074c2c08d37214e342483890771e1a27748428b6d19b23d8c8158b730c5627c44f98ee119f225dc02d8f1d1e9202546de8a13030a38bc0fa8b9b0eba3ba267ccb751f5236c26c6d0a71a1241c483b8f0d210a36ac830900916da37045408a4719b22de472586db11d236345ab8ab51942377467c8f5a9b1b28fc51e8e2e9e1b42146d5906120122db478690851b5641848048b6d1d422a04523900d19b22de446887271c963efc65086db03fe36347ad4f0d9b823a540e985811e1a291c8068b7911a21c9c7df902b194233647ad8e4b13af1b6c0ff8d8c9e1b42145b68b0919fa2d4436d81ff1a6e33647b1902b16e618ac7865077a14e342483889dd210a41848048b7d1a8228e483b89d71b5641848048b6d148e2de45408cd91c96253c4748e2d16ae2ad45958b2f194241d47ad8baf1bc1275e6e08e951ff2291c5bc89d719b2392c36d8e12a0ef429c684907113ba429c684907114724184804907719b2291c5bc8e4b0db6384a83bd0a71a1241c45b68fcd20562ad45ab8dc11d2a074c2c09077211641c283bd00d125e41da4ebd06120122de44ee8b7313ae2d3c6f08fa91ad22eba4ebc9f314722f444ee86db11d238347d48a1713ae37847178ba7062e149c4808ecb1f763afa540cb6d1f9a40ac55a8b569a832df45b68d411afa2a040e98e951b822d5c55a909c971f3a845c78d369a1336ac4cd8e8d1eba3d8c55a8aaf19b23d6c7f1c9f5200935665e58e329dc72e648434e85976a38c2649cc931c653a4e5cd89e11f7141a60c28dbca0e72c946354ae195c22dca649cbcf16913c367708d8d9c12283c6de4c89830a07d25cec1ff173a3612833cb6d155e1e4c8158b3d19b1429e5848b4b1a7d35ae5e48d231f0e319c0128d6aa10b2df484289ef214e419c6448cc1148e363483390a7210a27f46804d8da0c240245bc908513fa3fdc66c8e4b1b1a322483390a7210a27f44f78dab16da3a546e0909d16ae3a846a08af7201a09347868fdf1f7d36360e985811a6d330655d8117198132265848b4b1a7d34060be8471167a33647fb5067948e42144f790671a0232246c68cd9216a33644f489eb1b562a146498f5b1d1a328c83981d30b0234da6c6cc891a02429c84289fd13de419c6228c4d16fa2db47b18ff715762b1c5668b571b823a540e98d7d0a9a3b846c6900d114e262c8218def20d2021c5c550b5957640165ab8d37171f37045c78580a0e73a546e08ea111724032644cd0120c240245bc90a7210a27f44f489eb13de419c6228c4d1b562df45b68a8515ea2bbc6498c891fee3d6c66c8e8d1c96328c4ed90731d2a40146e08d41213941ce0e98cd11afa2d5c4688fbf17323ad46278233208641a44288ce10e5a2e4a644cabb0f2633065ab8cc11af92e3e74a81d29a03429c84289e913d6419c6228c4d1b56266c5428b0915ea2bbc6498d3f1a0233f45c78b51073633a46448d3f1a02429c84289fd13d2419c6d5907319b234dc59e85810f26074c7ad90b51d2541ce853908513fa27ac5be8a8519263d8c7fb8e8d0f26328c6be907303a5322683588a7014a322466c8d37167a16040e98e9519ce37047428ac7159a15348348851010e2e2c7ab867f117a262c5a48d0b1dc6307c6518e5d13b62e9475a4e859b562a146498f5b1d1a22e46514c89a0ce42144f58a8519263d8c74688b919453a4e7469070a14f291c85381d30b023a4c84289ef191233445ab90671d0a356480681711fc641848048b7913fa31142988d9b1a123364725894f210e2ec47c38a311d1534266268af115e63fdc7828ac7159a2b244c58e811bde08c46848b8aa14f42144f78c891d2a37045ab8e7b214d3a166448fe3210a27f44f784711fee336469b858103a63a546e08b571cf6429a644cd591a7d42ae6d590ab16d93f8e84289eb20ce2a146498fe319123a140e9858120f6328c705908513de3f8c64490671d0a33445ab89fd03a6160483d8c9f208627ac6498a851946311462680fd1b363c2c7fb8d3719b1382e45c900c9587313c28c8eb517422e4a785caf115e62bbc53f8acd15923c2a64fd08513d6419c5428c930466328a83dce8d1a6e41ea742c63f073641848048b7913d227ac4f78c4d1b562a146498e951b822d5c55d8af715f22cac5978f5b1aa63a3465182331d0a40340b880a520f93a164ed8c4515ea06e483e8eb518b62e847428c9f19c932267f1908513fa27ac4f79067188a31345788a8516122bcc6498cfd1d422d446e086db025e3a540e985811a6e33647b18ff71d1a42cc5668ac9194628e44ed8233208642c43cd8c891d02366c4638e68a1632dd45788aef1c8a38fc4ad8c5521613f8e7f18d3ea0fb253c51c89db20fa3e1a839cd3f1a022e3c1cd9067189a41ca859cb0919fa2d444a78cd713d62db45428c931d1a3b846518b99178e28e44ed8eb51f0e348c53a8d2aa10b36ac4cd8b6d210a3d748598a471586382c69f863f073633a4848907f150142468428b6d205633648488e0b1a7e41848048a4716ae39ec68350919b823a540e985811a6d41fe08b8ff09c172c245a54ac39b56) (q (ReplayFast.packedGroup 6 0x4276601909d16913f9e66b83170a4e3f9a7c6caaf16da31c45c08c89144233646828b5113fa34245119070a1831d548608b491f1a3b844e88bc91542253c0ff8ab51912421452c802517aa3b347c484031422300c5f38c8b189a36f24e8cc6b191e35cc1248c011cbd3e365c08b5103fe32245108cd91ec62abc5b68c711a0a2a8416d875521822d2455a908515e62bbc5f18c8b1cbe07941248c03191e1e445eb8c6b145a00947c650c18eaa0b6c5508ab5191242145b68b0921823b845e389d1213a322c7278c0317ee30045d2887b171238cc6b98b33108e1f846f749d1989a2742860cbe3058a322a85fcb09169542f651a8bc51a4542ee5578b6d18e22e046448a2119b234145a886db13fa34248388a39211942e63aa8aa5191536de5fb8e0ea13f335c3018597213d418e3019062943311346334e2b943238aa839d0730f2142de2fb905ea123321c6fb4c9f96f63fd2705c5551c7d42765f388f919f23eee72f845a996f32dc5a34ecb990e3e7a845c7891c19284e7ad8e8ca0ef18bc52c898d20ed33e657a8aef17ce307c72e4b9d973a335a83bcbd51d993e5e641848aa0f3308c67d5057a0e208cc8174a2596da3b845cc8a249ad728c46b54b9d8522087c84f4d019a0232ca5f0c9e317c140be8388a33205e41c2785cc751ef1399e46f8d549713322c7278c0103f233ac5c44f0f98f6393a634cbe701be322a536c79505e2361a644cd3f16122d2a695cd2b19ad36166a18e5f17ee2d1a695c3c9096a427a512cbcf1c6542264ee82331c252cf68578e40a157340c7224f8d88063b327dfcf2f1f3529e61e484b51985429e6058b469a03378c6794cc194663c160848e689b1b36f46158e62a10b42146c68f05173233048309009148e2de472581ff1a022e3c8539087201a05f48198d40998336347828d01214e27f44f7908520c240245be8b0919b23fdc2388cc114f236344f78d0113fa33647fb8f0516fa429c6608b99210a07fc8194a7996a233f4523900d16f22d3c5e38b9913d224cc4f18eb91bae3bac78c8a79122a130a53cc09506f61c547508f891c2e38ac7188a790a623efc4d58f8c9f7f314451f82109e0b363468089fd214e3c1466c8fbf1a8241848048a4716f242ac5c7900d20ea392c4a78ddd210e2ec47c38a311d15406e8058d3b203541d64f78d370b02074c74a8dc116ae2cac83a4d019a022c2469f8cfd16a2363459e8b99210d2cf66808d3f161233f45a888e9148e335c6c689fd214e42147828cd91f7e2cf484489331c56253c8438bb517623e1c7c48a2514f2414c6954fbf9b562db408b824d1f7d340669f8b0919fa2d440ff8d8d13fa429c842906b215634045cc8bc71b0935664f989f11ab236f45cd8c88996327cc4f881ff20d23a4c0fa4d8d9b1a2db4658902b19b241848048a6d1576341c6348d3694db291c31f839b19d23fc45369061201239ec6834a6d96ae370474a81d30b0234da83acb2f20e9288673d900493a327cc4f8906903ea2e6c8194e859ec63b82658cd8d156a41848048cb119b2341c5c09004996341848048d8d214e02bc6a082c116da2dd47b18b731dc23f8c6838b51129e37b46d8500b8c7e0e6c5be8d9b1a76402a566cb6d1ec63b845e38b731f9a2b3450c8f871f1238d4512844d142203dc307876f1a9a3d243178e8519612b360938f190c1e38d470b85f30c5e353250ccb6d1ec62dcc7708a19178e3e22750ca31178e3e1a6c6cd3f16122d2a853d0a716da2c246c689ef1d422aec5ab8dc11d2a074c2c0907b1a6e41c466c8f63159a1e4c2a68ee113a222e48068cfd16a206e485249d19b1a27bc8538ea115762d5c6e08e9503a6160483d907116da34dc66c8f63159a15347708b990f26278c8428b75161227445a88cfd201a24cc7758977205e28cc6d849d193da27ac36d81ff205e38246de8a2113a12b367508d8d13de429c55d8b571b823a540e985811a6e33647b189fd20f641c45648acd13c642145b68af115e635045368a39188a22e407e82331b36410c740815d04623c3c6868e671b823a540e985811a6e278c5848865201a33f45a8812f21622f845ca4e679cce3b847858b99178e0e447198b930e2a1cb47754be197421cb475a4ea19b1a429c4f48b6d18e2341466c89ef1d423a540e985811a6d27464e881f49d4341848048a471b822d5c73d8d06a0cf307c0808f431c713636853906120122db4684907113ba36345578ddd205633645238b79171e392c36d906716da3634557902b19b241848048a4716f2392c8538b8f1a1241c431f839b19d242146d5899b1d4222e4119900d10ca3d7c5e38d370b02074c74a8ce717c20e445ce8d0a9d4328e45b68aaf205633648309009148e2de472586db13ba384a833d067201a22e47098a331d153c3623a8d469b1b429c684907113ba42146d5906120122db46c688b91e1a429c68490711b1a22e44ee8dab20c240245b68ea1148e2de45c78e4b201a415c8309009148e2de472581ff0db628e48428dab16da2ad44978fe31eb641e4770858103a63a546e08b5713ee27e473490331b7a27447cb50579942288c7ad4ea194722774684908516da2c2466c8f6320562dcc7508cd914462dca750cb5119fa40344978ee11d422f1c50a8a0f1efa415c6de4ea19cd23f0c02d8a111e9236f2786cd411e1a22e44ee908516da) (ReplayFast.packedGroup 6 0x4032860cc89210a2db47e6902b15862f848608c0293b7322455d8aaf1eba41c45b68e4b19b240ac4ed8f63099a421457a8aef1bae25dc02d908117b23d246018a2519c2040463f86d51c9e395c44e846720f2354a6ebcaaf1c9633645ba90831b61289662686c503ca28946bd4f2199122aec5578f5d20e2277436d8f21200a375c7094f21955e1b6c5ba8cd9210636c26ebcddd14663a2a5b9c9f92169284e644909520e227746608a1295c33b2c6fb4eb7a0c240246448eb70db641848048c8913fa2b845b98cd920f6341a75bcff719b241ec6834ae193fa322484a90711fc633645708a139912378284acdab1d1a4254684502f9b5627a4509902ea103322462785191dd62e846014b4f8f82365285fca47217d42ee2338f06a17f42fc6448d4120c240245b68b7516f242ec5a7906120123224840907b1a0d42068408db116e92d3e26690011c962d3c66c902b1fee24cc55d8eb7188a0f7c5be8db113c633647b1906120122de46448b6d15ea2bbc5188dd705a612247908f511dd62ed45d28ba117323b3c6018ee118c6308c43690b11902397275bc93320c240245bc8e4b19b23d8c5a79001099a2dd475b8abb1266278c6448b6d15ea2bbc2448f191e423bac3078bb5174a2e845cc8e151c2e300c7708c51055231346f782ed1d9e2e2c6318607184631fc72e4eb79b62375e4f18a311f0e3e145d98bb101f2375c75b8d4d1d9f29647675081929e42ec830900916f242fc6448d41210a2dd46678b6d146242044f7908717c22d6c5d28bb117323e1c6918fc120ea149c7f48cd91ec63fdc7708abb182a2d5c6018dc11bbe047c74a845b03a6338c2c08e530f7a32ca840cc8920c2402485f8b6d2056336483d8d069c57277470949f793ee42d285dd061201242ec5a88d069d733c6475c50bba17641848048c891c56336483d8d069c5732246a08a31129e04bc36d8e2b188a42fc5b68b091f9a3d8c8158ff71d1a2f8455d900518062d5c840907120ae03f45be900b1b06403467e90b319ae2e546b590b11692414c16550bb9f1242ea829cc7f1bbd360e55d8c8917c2300c097908516da0e440888d83189e41f48528c5b1dc2395469390b0a03317144f18bb31762406475c50059576401250cc2db15762c2457a8af315de33846c188511a3e119c7978c8f1d5938ae83090091c5628648298f889c572d446834bd98e5a2e847754f899bba2aec6448f891d1640167e690049f1336c45ba5053943241848048c8920a6420483d8d06a0a732246a08a31217e286455d8f5d0db641c44ee8e129d8f2bc45778ec6a0f72e0451050819912350485f8b6d161233648159081157632245f08c031462418480482db0a32341c55d8c8917c2300c66c8f63129e42145b68cd720f629847ef8c671dc2119c0f28d82a1032d2c8064c7798ee3dba83dcabb191233647e68b571b823a540e985811ec642145ba8ccf16da335c6358b2718ce42f46918cf317922ef45e38b4919663b8436287bd0f82377c5e98ce308b53d766d5899b1eba41ec4f79080a1072db47b1902b1d1a40ba50cd061201242fc644863f073633a47f88ff719b228846834f8f888a3e3a85dd0bf1bba3a2c7fb4ac395ee2d5c56150bfa17e42ec6448d411432291c8309009210641848048c5b1a0e23a44a78c8913fa342445c907115420f7c5be87c7188a2abc55a8b8120a63e245ab8a2117b2370466c90651c55420e5a88d069433291c83090091432420c6448d41217642fc830900918b62abc7c48d0694332d446834f89929e32245b68c711702335c5a48a2120ee2f2466c8c6b1f1234145938a18a10732246a090bb217e420c5508c5318b627f483090091a0e2e044e8905314422f645665083a10642fe85d8c89217e3502860c3911b0542fe5238b09217e2d2c80650bf991242fc5188de0a17f316c830900916a6341c5a88b49129e2f247c350bb948e42ea511c7c11b2142a616d8755154a2bcc5778e0f1f361b547978e83191e42a262ecbe301962a9455a8c89210a2bcc577875505b6383c7cd8c8b0daa3cbc626879503ca0bfc7418c8f16fa300c66188df10be402c71090170412222c62e8dee9d8f1e5472250bba0c2402485d8d069bc337745578b6d18e22dd46d88e8b21273f8c6824acd99b22b345b68f631dc227f455a8c89212603b447c8c02a10732244fe8d091a8241c445c89dd20c240245bc8aaf16da31c48418a390db6384a841d00121062d3c66c8d051d8e37825bec63f073633a45be8ce71ff2410a85dcc89155e35045b68c7116ea2d445c08a21129e336468290bb14463f9c5d78db094472a946228c8917022abc5b68c71144233646828f6316a207fc8428af315de288c85f90c1201942ee5c08c89144233645a88d41210a2bcc57790bb1f1a2a847f389d120a63b345f18bd91cbe2d24124907720e542ee6448b81155e2db46388a2119b234147b18b5103fe42145798aef21762a8485f900d05b64302511caaf16da31c45c08c89144233646828b5113fa342451190709d9b314c4fe8ab5191235048498acca0a72d4455a83bb11f231ac6018a5920a52f665f18b5119122ad48428af315de397c124845b0f22377c5168b25180631ac829cbd920a527465508aaf16da31c45c08c89144233646828b5111d22ad484286790922402c821827f1c2a38d423a8c4d0c02))) (q (q (ReplayFast.packedGroup 6 0x2d2a510c7c11ed5324e75b8c89192641848048c89144241ec6834a2194422db466c8f631dc23e246dc8cd916da2abc8158a211ec63b845cc90612012421c5a88d069f133e245848f3116962d8a649c49116f92d8e6dc8abb19122db45578cd920562d445f08c031fbe31ac61190a5189e07fc5cc90bf210a2dd457a8aef201a42846958cf318162d8c6708c4d0d8a324a831cd431f4d2886644906120122dd45108eb71546418a510cd07170228846d84ba994ae2ea2831d06120123224831907b1a0d418e8318db9155e41848048b6d16ea3364815889d1a0e2d440979087174a2ec47df8cf3145e14fc7c84fbfa17e30346dc8eb715d62bb48428b0917d21f046628e73159e2b4c62f8d611a91418e75b8b0916960b6c8064f899f1236e2798d0611a0e40226dcd061201232246dc8ff719b241ec6834d7599c6356a6dcd061201236e46448d751e620f7c5be8eb71542311485f8aeb210a41848048b6d18e22dd40ff90631a0e2e045108cd91ec634147708fbf001a1aa46cc8c7f16ee33e46d58a129f7f35d46228c891e6241848048d07170228847df4db996a2341a798cf31191236e466c907b166d36e675b8d75188a3224830900916da31c47b18d051b72322475b906120122db458481c72036341c5a5900d21523b8484e8cb09b732df48318ee11b7200343548c7f212a341a6dccc8916fa3f8c0ff8eb7154242fc5758aed210a2dd45848db9189a35646798be91816195c5a38d7716ee330c59a8cc49b7342fc75b8aeb19122df47f18aa1210a2dd453f8db90cae33cc8508de09e632d4459bd0611a0e4022831caa1217e2bac8428be3181a0bc46488b7714f2418c4da81ab1c1e321c7a28b3699232bac6fb82f1192142a685f8a79210a2f8c8544cf9989a33e471f4b379aee2cdc70c4cf9956a31340768cf8a16f388c71384f50f7207d26bad061201235d45a88d069aeb322483090091aea3fdc66c907b1a0d373e30e8dce9aeb35d48309009191241ec6834d7594fe35d400690851d6e2a8485b90bf15d636645bb8d031e621aa46448de1150204bc0ff8b6d18e22dd466c8f631a0a27c44f98dab19e63a2c7708fe517bd3a2e63f8ab51d6e3224830900905e22df47458d069aeb42dc6448a8120c240247df907b1a0d3efe85f8eb715d62a847df8c891bc22db46388b7519b23d8c6828ee11aea42846794d75954242fc5758aed210a2c245f48c0b1b5635dc5bb8cc3164a331285bcc891d6e2a8454090bf15d642145b68c710b1a19e4248901b16fa42dc66c8f631a0a35d45c786a91dc22f8c7074d75956a23a485f8c89210a2db46388f631a0a09fc5c78ee117c630346fb8e5f1aee316c22d8d74a16f4184804907b1a0d3efe85f90851f7e37da6d5cc891b562db27dfd0bf210a2bcc5778be3181a35dc6618b35166e3efc3c84dab8f82195c6d54d75998638d485b8d749b573b845be8b8f920e32c2540d061201232245408ff719b241ec6834f8f9c9e3e3c7414a819d6e32245408cd9171e403485f8a791b5632247f18f5b154227f40ff8aeb210a2db45798aef14fe0b6c3aa8c5d1e1e361463d8e831dc231341248445191e330c5a18b3f1ef21aa44d68e0f1e4a37d45fb8ba517de3e647198c3517822e32540ceb7154227f485f8aeb191242145b68c7116122bcc5778a7f1ec634145408fe31b823a540e985811bc235cc00686a91a8636647978f330916423c63f8d9919123f8c4f989f11d6e2a8455a90bf15d642145b68b75212a3b845f18e0f0b1a2ddc17887c116fa3a2c679508f99fa403416d8a790eaa323c73b8e83211e330a6b9ceb7154227f485f8aeb210a2c246b9812f217e3adc575908516ea333c84190b49ae733f480682db14f21d547bc8b4718f62d0c6b9508f90be3dc284acd9919123f8c75b8aa113fa07fc85f8aeb210a2dd4584909516fa12445bb865719e635646268e3f1696418c847900c9ae72fe46b98cc2a11f1d54787509d989a3adc5508ab5191242141e3876521393f966ac8fe5189a31548474e8b945e04bc7908b491bbe300c46f901703ea05e429f8f92a1072c246958b4b201942d65a38c0b180a33cc6f18cb2a12b2ad46448cb1189a0f1c3b28b4919f333e46014f21979a1c5c7c14eb79912342475b8f21117241c2684ce8d1a1242547b189ef216a3362790d06120123c8436d8b511a0d3c866448f212106401455d8aaf1bba3a2c6448f5d20e228cc71550839e422abc5ba8cd9210636c2812cb9f09ea3aee5cb8ebaa05f38841048dee9e4341848048f211912425483889dd20c240245bc902f191242548129070a05f3fdc8178ddd1d153c865a88d0694273564679501b8c7e0e6c80d502593ba1b6c64490251bc1402e3548ba51c1d40965198e12a05f322484a90711b562db47fb8cd91c961b6c8178fa9204935d62928c029d6f322475b8d7515762abc7ae900b20e135d683090091aea322483090091426341c83d8cd894271b6c5b68c711fee284c6824d7596a2341a71fcaf1160e2bbc5818d031e6e38fc6ba82b91ce1276e25a8edc9d6f3adc830900916f242fc58489db1e423ada4edcb5119fa40344ed83c9096a354a75bd06120123adc5a88d06a017311455d8c891612277411980fd16fa402c6eb9061201242040888aaf1576322483090092182336483d8d06a1032d446834dd79696) (ReplayFast.packedGroup 6 0x3eba84ecaa5182e0eec84e8fbd1f352e261c58a4716f136f647c811f193d284660686eb1c7a3bcc35780131dfa2dec7bb90738ca6317a697c4391f5131966328a631a5d3b365cd89e10bf63abc3ae8eb49f1b28dc6234acd981632b24e8cd251936333c5578dad15462e6c4f0812f1bc63abc664875d214a30bc47f8e791b6606ac5758c050b4a321c6d1506597361b6c4ee8a331d5e297c4d38d631c262abc2fd8daca0a70b040ee8ff09ad705e429f8f929f5f305c5f18aa51f5d42e65f190b8a1672cc46e28deb148e33fc73d8d069b070864141903ca17f28cc85f4db9946631142648db8a0af137429f8f929bf31d946fc507f815e41fa83ace3311de39f25c5cdc51bd62cc467f8a4716f128661b38a191f81385e5f282771ca22b1c4ab8ff1155a2b146704b719d0e2eec5ed8cd5164617ac0148b70a16329dc35d8dc7945e0d9c6f18dc71efd413616081dd20993b3e5358bd9199538ae5d18e2a9cb32ab472c4bb5954a1d5464fcbe3193e3e7283cc62b0a9a4132654c63f073633a47e38b57157a2afc6f390511f2a33b42c05051a0a2272c6544fc79f8e336469b8ced0b013e5663890c113de27a469b8b5719b22aec6824b17945e3c8277fceff1aba3c0c7318b171f2928965228cd497b313345348a651a5a2c9c7ac50c1a1822d5c4fa8d3719b23f2a860cab519b640aa6ebd081209a2ae455b8dd6a1032acc5588dd7a0a22d7277aca310ce21b3c77a8f191f8227926afc4a91abe34c47f94e2b866a37e4791806c9ebb31143eb8db89f973f2c63850b583a215247835083979628bc0978a50a11f322c5ab8ca518dd3cce0b58eda94bf28cc4ec81090a3a39a2782ca3313b23c1252dca5b14be3bb263bcaa30922195c63b8dfe93cf302c4f34bdf822e2f7a74dcc4d1c8931e655184910b0e1e0c73b8c791c8931965a884cd071633f46328e9b16522cb45338d129ae726446568cbf16e134be2668d2e976f296c52f8bb6971b28bc5e59030986b1d541fe8db693cf279c7e74f999ede279e15c89e69b6f2ddc6c58db7136931a6626876518d22e4a792c4911816195c6c54b3f972640ee1c8903a98bb2c9470c4f979f2e39325c7ce331cfa23bc4f24bdf981636527f2cbcb1bf93a2e61d8b57189a3a2c6268c3b1be2069c07687e1169a37bc01487831c913a2e5c98e5b19c22fc4556885718c12a065e084f11cf93f0e08488411f8537865528be711f2383a82cc83109e22f1c82c8f7c966b3e0c73e8e3318aa200c6268d4d9c861e0c6f75011825e3e0a504c24d141239ca53bcbc5145e378c6e38fc096b32a8c16d85c116ed38f6551824d1de628266cc8c0d1b9700346d14ef389222dda778c86d04ee36a2615cb230bd6380a80fcba3178a36ec59b901f201e322c5188bd1066a30ac6048cc906ce23346f1887f025a37247788ef313f63b9c77487a314ba372c7ed8a091c7a2d645d68a7720223532615cbc517c63fd462f8c4d1856194c6648367119a378c43f812d1de23b9c71e8bad1a8d35666928a1394263b7a84aca891ca532c64f48d2519f1427655283bb164a3ebe5728f9e9f132e8c7c44d619ac2317a842cbb321092eae5d58faea01f403c6d650a9994a36b259bcc711427403c7b04dab912e2d7a67ccca51ac53efe64d8f649e630cd47574b63963e2c6476b4f9192f63a227c4c3351dd142fe3c490be9fb72ef47e050858bc6351a7a5c12f1d5e3e0c61d8c551c8d406e5d1901a9caf395415e8e5698a32d5c62881110a92366c6f7878905420824702502f96a209a452e8d4717ae2d22761ca5b14be3b0a80dc3351dd204b45284dad9ec22daa5a7cc11169d2b767be8a198d763dfa828d01f19513f8e0ee86eb1baa2e447394e3f9a4a36ec6e88c711936333c7b04dd1a03e3742645cca51ff5324e6928c9aa17f0a847035061a0c2402485f8c9319b2291c6458e3f1a7d322e83d8d0696a717ec8384e3f96122d2a85fd06120122db463890bf1a1241c471f90bf20c240245b68c7116a642fc8309009191634248388c89087235044f489f513ba30bc5b68af315de29fc55a8fe3154a1d5453c8cd91ec63b846068be320a2383c124845b125205543548a19168e300c5158add15ce1e4462288810fae2df46d6901b1416237c7fa805b189a0bfc7a5902e99173fdc66c8a4720f6341a5a9cd0519b2291c83d8d069c7f38fc6448b090eb62d2c8064e3f9a0a3364523907b1a0d405e007901698a732246178755154a2f8c7cd88810f2a314c5a98e3e98a7314c3ca8be3191542fe69f8b091695324e6448b6d18e23d8c6828e8d0a3a41c26dccd3b17331e247034eb791be14947114a1995ea2bbc06f81e519c1322652390612012322450c907b1a0d2866830900914323adc5518b9916da36e45578cd9205624cc55d8c891f9a2d5c7b18c93217e2bac8428b75210e2f848528ba51dc230347ed8cf31f122db46dc8aaf19b240ac5cc908716ea36c45d8812f145e14fc7c84a1996a2341a7c4cf8916f93f6e5838a7f1fb52e66830900919122e6483d8d0695873ce47deca1d1f793e261788b951b0d2e66830900917322d446834b9996da33647b1906120122dd45cc8db9157632245b68aaf19b240ac5f08c0313c63f3475b90851f12403456181e514312e667708db117322d8c6834b9996122d2a7edc7c11b163f6c5bb4f899612)) (q (ReplayFast.packedGroup 6 0x30847c486cf00aa342c64e8e23154a01c41dd8c4d1cbe116c72d4ac59822050c51e8a4113c237046e28c9d19f6342c0078ba3172e178c7438dfb17762f6c6268cd51fea00a46158308993b30bc4978e13117237aa70bc9e1173234ec082814317c633a45528db921d6342c436827711f2391420482cb19c6397c7688c7f1c2e2fe472d50eba1fa04b465d4f4d946637046e28aa521ee37ac45c8f4d1f16342c861c86d21853e2e4f08ba321fa3d3c09688b312c6378c2588f8b143e43aa7a6cdc11b8a003c1a58d0b19aa30947dd4ee793863a546e0863f073633a467685811f2a42046738d3720063fec84786cf12ee016c78e8f191dce3d3404a8fa119e632746be90fd182233a4673814314662f8c7fd8ccf147a28fc74a8dc11b8a342c4368cfb185e2b144978fdb1bd632cc45c8e2d1c2a194c2238e511cde05546258ed118fe2ab46724c9d9822270c6e0863f073633a467685811f2a42040a18d3719b228f45208dc520f22b9c67d8d0b001e2e8c7438dfb17b6313466a8ff5160244343e74cfb9822050c6ad8de102a93e864bb86cf1e2e050c5f185811a6e33647fd8ccf1bc643f46598d0b1812194c4368e5102aa3f9465d8d7c9fcb41e46f050e58c7e0e6c6748ced0b0234dc7fd8db117363a546e08dc50c7e0e6c6748ced0b0234dc8018ffb14d629a45328a43147a27d450089e1211e28cc8728fe50c7e0e6c4e18dc119d233b42c08f952102423c6e28fa119f632746e08dc5113637ac6178a33173627845998ee9025a437a64ec58b1af933ee5e589e114662e6c4e08e13134e3ba409687150dbe43a27d0ccf31f42162c44d8d7d19f637aa7d0c63f073627845198b9b138637046748ced0b023e5484089c1211e371470988b91bd6269c77484890e2a1b7c67d8d7d178e2e3a7f2cce7046613d48448ee91e9e2e5c617858b113604b44b185e31afa37ac2588df9154a1d5452b8fe51a1633546798be716022fac5738fa1213a3c225c7cfdb171d33ee3938cfb1a26273a67dcae718162ca425a910d001a2d1a599cdc11b8a30ec007834b1a1633545f3839101be2c046128e5b08b6040472f8b3315c612d467d50e99bc62e3a872cb9b13c23a546e08dc51d2e33a436789771e2e43f47748d0b187613d41a58be719ce33545808c2521be3d546798ccb0052344c03c8b211c06179c08090dc9f3f22043ca88d11c9944565988dc51d2e291c6a28f549aaf3a546858ce91aae339a86fcbcb14a1444e8898c6d1956438c8288de721be270c6e88c6d1956438c8288de71a4a403c6688c8b16ae2d7488a8f9f1936333a7cfc62b181a2a945f18c1719a22d5c6368cab20a2379c5ae8d631f3e435c3158c0d154a28cc4f090e5219e282c8218c45037203f40a1903521ce2e8c8744f9f9f7e2fa444b8ae71f3e42745b18ead193944566d98d691f7e43bc87c51139a4a440a698c4091c8634c4888c0291d51443e45c8e0ca21b346c6bc8cad00523cea885d0fd025a378a884cda3210b00344d68d1b1af232b40148f2c9b9f13d44f08a571b9d406e27a89e11746149423a8b97210a406a883cd2522053eee5528be311f23eec64c5105942a33e2881cc9b198d440655290e8a1ff30fc36789771e3243f45c98b951ab6394461786531fb6332287ec9e1001e2e8c7744b99946603f45cc4d679ace391287bc92f21ed43ee6568029170d43e664590f913c21b3c4bb8f191dd22ec48798ddaa1f343d46b18c9b199d43de3ca8bb4a1eb10e478250f394662104878c4391ef943be44b8c11154a28cc5f189e11876269c27a800f172a2e4c47c8c9f185e384c3678f191fb6332432981611ca205541848c7f1e7a3cfc72d8f7517e231826b4cd691ac6326c6674d69978a28cc42084391efa35a478250eda1da2f14519884108723e346b48f7ca1db358c64d8ccea1d7278475890eb122a110a875cf1709ba008c5268f92a1d32e4c5ca90c2a1cf050c5528be313c23ac45cb8f170bc6378c664865318be1f3c0aa8d031bc2383c5c982f51c8a38046268c551a8e2ecc7c150e58d9e25dc78b8ee9176237f286bc62b181a2a9427a800f20862e4c5ca81432185438e6928b36a1bf437c69290d91916349450989c31ba231b4655905116ba438c69290d71936333a86bcd631796297c3678f171bf9438e87190d7199d438e6688b9b1a4a27846b18dad1f7e297c28e8fc3182e2a945f4897700b636cc7748f4915ce13d45409043199212a40b090d51f9d438627a8b96a1bf349464d8cc69d5b1adc6468b631d59437672d8e610b362ab286dca3717962e6c4f0851d21b62f2c3678f171bf9436e7348f8d141e2e5c2d78e7ca1b3349459b50d79a4a326a86ac6b7191a2d8c76e8b251dae3e8e50e8fa2a1a72e7c6268b950c6a1cb4007902ea1a31b6c4f18eb50ffa384a70fcedd1602387a867c9dd0466282a866c6af1fba35c25c4cb89165a2d2a865c2c117c62bac80a8a2894c72f8c5d18b931bc63784664815520e730248394a29981a35da80acaa5001a1aa46cc8e0f218b16345bb50ab8f9e13248554b899712431480a838b1452341a80aca632029432616086eb17c63e6c7078d9902aa39e4863ca8f18bd43165948b4aa18723e464f4f9f954a2f8c60b909d1f3e012c78a8eaa9f3f2f8c7cf8e0f1a1e32760aa8c9d152a317a7d7caa517c6163444e8f9b1f7a) (ReplayFast.packedGroup 6 0x2d5c5988df11d2e3d545958d531a8943a68898dc11d2a32c27a3cdc91e923d1c4e08bcb21d131d663a8da29ccb2a4c700509d97d22ba484e4e3d8dd61e547268565091636646718e79151e439262bcaa318ad28465518aeb181a2bb45988b2b0dd6284471e84911de632445ff8bef0d5e06ac6418fdd1aba3bf47a28ea91eee019c70c86530eee3992599cb331bc5444e8898e951b8e444c74a8dc11b8a3a5c5358fc9144a35147aa4dc79b822d5c5238b2b1aa6371a62bcfb3163a2a447394fd3842a161c679911719cd2afe6008fa6a22f13d45cd89e1145e2f2c7749116957b18fc1cd8ce921023fc45ab8abd157e3e3e8288b5ca03737fc888c0131906323465a816b222143865cd89e121c142c65e588c11e2e2942512d0031602289258ecc0b15da2fa435780131fba32346b887dd1edd371e6e08b571662371474b8d451ea9310e7008e36a227444c69291029e132f1c51a8f8097831c548195037a06e37aa889d11318da32ac871905116ba2f043758cd11a4a322c5ab8df11712403c55082c11e122f04692900f222631b465590e320a22d746688c8b16ae2e2461c8c431f7d3c268218cc514562ba45758fbf1b663c246e38bc517c60b0455086eb05b61634707815520e633248588b1c9b8f39e414e8dc70eaa23e45c9901b1639371e5e28be305822a848648e0f1812136436a8cc91b8e42c462d8f8f1639417617a8e44963b42fc58e4cc59a4a403c1608aa10dd633446458b571e8236cc6628be305822a84375905d05823f4c5fa8faea0bb163482e4cc59a9a407e8078be3136a383c627801316f6305c47c804b1726407c7df8be919893d065f182c10dd630347a08c0d17c60b0455086eb1fa6163482e4f419a9a1abc00981ab1dfa2dec64390731eee368a7e9cbe305822a843758a8f18be3f4c0aa4f3f95222a4c547849117c60b045508c170dd6317c86487cf02aa0c2417a88f90776340c79e8f3f1e8238047228f7508fe25b462b8e631756387c76c4c579622315a88dcbe305821bac60684911a9a1abc00981ab1dfa2dec64390731eee368a61cc2c11542305c3758be915d230447d790c91de6012c885ccc51369310e1608aa10dd637c46928cd118862f8c1608aa115d62842621cdb31e12124473c8a9318862fe46048fbb1992442c5c94c43892228bc61f82c115421bac8649101189e003c5d190e6963b2d446f58d0719fd40fe5f190e50eaa40fa784cbc517c61abc4da80131c1e2dec8398cc91bc642c409690fd1726037c03c90bf1e114426605910896372ba465f8c8d1a62004c5498dfe998b2d8c6624ead9bde1e0c69850bf96022e1a776caa1015e44525e0cd59178233446928c6d1956438c8288b5d22263bb48078aa1182e30bc57590bf201e2e6c64589e1145e327482184f51dd204b486f50bf9f7e085460590bf1f653bb66d98831208e326c6674d4d95462dda7ccc161180e3e6285fc161152242fc7394c9d993a28bc5758c2f0b0e2f2c5508b9b16ae124477989b5002637846868b9321fa04b438a8f831b1e315462687e11a992f065cd8cd11a4a322c5ab8c6d1956438c8288b5d13c2444c8078c171542296c82184f51dd2122438a91191b662bac0578bc11736278427a8ee9025a28bc86f4bc19f7e08547d98161152233247398bc1136a38cc6f0876517253ece6058be915d63f3c6c58c8d113a3e8c7534a5b9a4a403c5508b9b19a2322c5ab89e1138a270c52d8aa1015e445459a8fbe94b736cc5e88bc71462446409382d309121e8c7a88b9721fa3d2461d8b931c66313486f8fbf15d2296c54089fa94b72fa45f38ba714b6305c4e28cc91f66301c0b08eed1f322eec35b8ead18fe01e472d51199bda32946b14a0185a63d445284b35945e32740578aeb0b0e2a845cd8b571796124477989b5002637846868b9321fa04b438a8b34993b358c64d8ccea22b2bac2c38c0b1e4a3bcc0b090bf8d5e06ac77e8c871eee368a889d11313de42fc74a8dc116ae2cac6a989ef1d2a370488a8b56a17f32c48894d759aea116a7c4c9ed1b8218fc1cd8ce919da16047ca8dd11a6e33644fe9021146617ec75d508989ea42247a7805aa22f04b452850e582861e545e94ebb973e278c75d8e1312ee3ba43ae8eea96673ba40964ebb973e278c0dc89a71d75444e8898e951b8232a48898e951b8218fc1cd8ce9138633b42c08f951ba22ccc7fd8d371b6218fc1cd8ce91fe227d474a8dc119da160469b8cd91a0a439476f89c31f2a42048479117046627845198fc91b82371480185811a6e3fec5328a6914d63e246798e6f12ee381c61390bf1a76327470988971822280474b9119154a225c5f48be3182e2b9c84e8faf1a263ab46658fcf1eaa2a6458d8b1d16c61c3462151199afa12b46258deaa22f28cc4fa8e951b8218fc1cd8ce919da160469b8cd91a0a3fc48728edf13863e5484090031ff6423c6738ee7222e0e6c6748ce71d2a400c2c09119028634dc66c8a69148628f44fa839b1872303483c8f4ca233385c6be5117958a33ca599d1131d2a37045ab8b2b1aa63a546e08b571662371474b8a471a8a3d52625cbb5189a0794715ce2b1a1539be27a8a6b148628f44f08dc11b8a3a5c77284b114ae33545808d451ea93e2627a823314662f8c6e08dc513c23a5c6e78cd516023d5426e853f19963e4c689812d1e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c588877707c2310a761ccc51386447431f839b19d233b42c08f95157a3a1c8478d2513c2371c0978ec31bf62e246e3863f073633a4676911d198a3a1c76189c30b023e5455e86eb211e34946e2812f1546124457c89c30b023e5455e8ab516ae3fec69b8ccf19e62cac575911a96572cac5f18ab509222a8c3758a7d181241cc3e78d991a9a39e456c8f3e9657378c6594af99fe22d5c57b8af9165631bc71e8d37142233646798d7d1482360c5c584910dd633ec84c863519722e1a520ca2f0c7e0e6c6748ff116ae31bc6678afb15ee253c7ed8a4119662c6c6048be11ae937ee6738fe51fe22d5c6378d3719e628bc7dc8bb114a13f963758e95211e16044f0812f0c7e0e6c55a8be316ae3fec69b8ccf19b233cc7dc8ba31bc6342c659907302aa3f9465d8d7c99f704bc6d34ec3a11e37142c089e1174e253c31f839b19d230bc12685c10582414c6be8b5717a22cac5988c6f1a6e33cc85e8bc51482319c58d8b9f210e3ad476190370b8a318a520ca2f178a21047be4e87998a44748478d251d2a270c31f839b19d233b42c08f95157a27846e380cb0db637445198e870c7e0e6c6748ced0b0244747ca89c31ba233148478d25157a371c0a18a411fe22d5c57b8afb18de333c69b8cfb19e630446fd8cc5223a18fc1cd8ce91b8e270c67685811f2a2af46e88a411a6e336436d8c2f218537ee80b8d749d0f339c11984f5219e384c75790171ac630bc5d28b9f1a162c6c55288f91bc2289c0aa86b7112e304464f8c5f189a2a547118c551ed92c6e5b58cdb1a09289e4f084f508362ad45ab8a3d148634dc2588a2719e535d661f8e951a1635d46ab50c394663c1475d903c99f7050c61f8e95025e378c80b8cb31a16355c604865317ca21b422d8ce31ca129060a1908f1a4a3a546e2863f073633a4676858104d22ad45528b57148228f45328a6914d63fec69b8c67199e408467d8aa5025e378c80b8cb31a1630248614cfb99e6304467d8d0b001e2e8c58d8e871bf61f3c6718bd7193e340c5b8858d05ea0eec74c8da9199620f47ac50218c7e0e6c6748ced0b022ad45ab8d371ff628cc8478d251d2a37144f0894f0db630bc315892f2042422c6be86531a760414264903919e605847894dfb947a2904626886d1bf6342a789c14313c21b6c5c4863f0736405c7348e131a16309c45c886d1e2642fc69850399466253c09786db20722f1473486171ef92c6e55a8ff516ae31345208a3d1bf54086617908f0b022ad43158b571afa3fec7ed8cb3199d331688e908f1a4a3a544e1863f073633a467685811f2a2af46e38f89198a371c88e8f89211e349474a89c30c7e0e6c6748ced0b023e5455e894f156a2cac6378d3719b240847498ce7163630bc88984911546161c5cd8d37199e27840978aeb222a3bcc6798013035628bc5e58de31a1a321c7a2901719663d2c6858c050722155470c8b46963718fc1cd8ce9223a423c6928dc71d26339c2488aa3138633b42c08f95157a161c5cd8d3719b231bc6678b3116562bec57b8ab51d2a253c58d8ce91d26339c5cd89e103fe28bc5e590171c6631346728c811e952c6e6798f4115d235f45e38a311bda3f046918d051966319c5b58f99210e3f7c5f08b1b18c6342c1c88b8a998b2d5c7fd8ff11fde34dc7e98aa11d26339c6628aa1182e333c2c08d37129e30bc0578d7d178e28c47e08cb3210633cc5f48ae921aa3e62662ce6519e62ba477989b51bc2405c6854e6589222e6c55089e1025e28bc5e58f83202e3abc62a8d0b187637844da82cb1cca39e27a0cbe909222a8c2c38aed15d62c746ff8a9315223f3c19e8cbf191a10247d18ea71646196c6b8906f82d63802889cd7d11fe37b481e4f89a11e349474a863f073633a467685811f2a270c36d8dd11f12444c519908f1a4a3a544e1863f073633a467685811f2a2af46e289e1025e1b6c5c48ab516ae3fec7f78d3717363a4c8378ce71a163abc5f38aa511f2269c7098c2f1136162c6f08f9d1afa1adc1658f271a3e437c6798ae70952302c81d90faa2272dac69b8cd92042297c682511d9b823a546929103223a370474a91131ab231b46558cb121b241445ae8d25201e322c6e38f411b66296c7df8ae9187233148214a5b825e32ea67cc84119f13d065758f40a23b370474a8d252206370474a8cb121b2270c6e88d25201e444c6ac8c8b1be231b4655905116ba371c36d8b89146644746d98a5b0db62784617894f146633447df90ef2209296e52d9043219e358c64d8cce94b72f8c4a786db0286296c4f0812f14c643b47574a5b9f7e304487b8a5b0872358c64d8cce94b730440a18c3f146627847ed908b199240d4329907302c21f3c68d89cd1eda309c0148e0d11722e1a776c2331c2544164a786db1cd23abc8828bb11ef9422e51980fd211533465e28e69220a3df288eca33201e322c36d911d0c56303461f8143202e440288ed043219e358c64d8ccea227370474a8d252206370474a90d91a4a371c4e191131ba2253c88e8cb11a4a322c6e38e93208631b465590d920a22d748078cd11dda3efc64e8a5aa23b44646d94e1f9962349480780af223236ca889cdc11d2a34948818dc11d2a349436d8a5f1ac6326c6674dc79b8e291c8894dc79952370474a8c6d1956438c874d0511bcd315e5758aed18ad444e88990e913de) (q (ReplayFast.packedGroup 6 0x2ae455b90d920a22d74227908f1b8227fc5c49025140e2af46928f231936333c7b08b9f15722adc86c905116ba423c6e08c8b13c227fc5c490bf140e2a8c55e8d251e46326c6678f6115722adc86c905116ba113c6458b8915d6045c62e90430b0e124477990d313a2004c0d58edf16f63d1464850d3822e2bac5518c9b199e3d84227908f1916161c2488ef30d5e26d400981ab1e022dec6868f4518ea33248698c7f173e37c44f08de31666372459f90ab16a2370c6f550d399223b7a85fcdb31e123b7c85f81dd09422f145518b9f089e37c42c88c3f0b0e124473c801303562dec6ea90e5189a434c5ca800f0e5a3ae4097826917c2351c10c8bbb17b62d3459185eb1c0613746df4eb98e5a161c5518491089e077473c801316f6375431a84a121ca2f145cf8a3b1be227845d38eb904323af47758bb7091242f45ad8d2d139d3ae66838deaa17f345c27a8eb11e2e415a812cf6517d22ba410a902515722adc86c905116ba08545748be91546349464d8ccf173e113c6458df113c227fc2488dff0d5e26d40098b051e0231fc5bd8c8d1a1a3e646648b1d1b662ef41b390bf20762e4c3968eb9208e12846088d50a04b345c5ef8db3204a11c47398013191a3ca45c78b4f18223f8c7ec8a210fba0b145fd8fdd19b9409610a8ae917d22a8c64d8ccf1ec22e7c2278c8b1be227844ff902503ba2d3c6088fd917ca39cc0b08bfb17263f74664872d170e2ef41b382191d71409627a8b9f13c23b7c8238bc721c240947a782d30b8a291c6918ec8971f270476f9047178e2e3a5efc21515d22fa4551844f022e2f7c71f8e730fba2c645918f2d00253ae675c8f7ca17f42fc8238219182243ea85fcf7d129e12246a98eeb126640da58ec44f15d2085455184911bfe26d45f48aed16c62c726dfcc551b7d40de85f9036960b3064592910a97ff07745fa8bff1fb13c265e28b9f147627845d388ff14023d1c7be8ebd12021d747608eb112a63c5c7844c5d973e278427a8eb11e2e415a648c4a1181a3f8c64890e51fb218d45ff8c5d1c7d31d608b85a518e92e3e870857b0b5e0b4c5c750ab80fa24cc75e4deba17e33fc6f54f23957a34945578dad1936333a71fcaa315da045c8858e72967f13d40078b3f20853c6e5578dad1936333a6e9cbc51efa3dfc35d8dd308da3c6c6d38b60940f2af455c8ab721b241445ae8d25140e440a81bca47206d281e50386db157a38fc5198d25211e322c4f08aaf1e462e7c64d8eaf1f72405c5cc8ccf21a230bc74383c11b6630348554f23957a34945578dad1936333a6afc7cf02aa340c6af4e8199e62fa444b8ae718be1f3c1848d1b19ee2b0c6438fcf02920a146d18a9915ae3a02855cd9b1726410c5ca90350286356c13b90aa9fe32e6c7574a079a4a2af455b8ab9140e3fc471f4a0796ba41446388ca51ec142264f090889fe32af46928ff1155e36b464d8cce94ab29547084ff1957a3fc45198d25211e37046458df113c22aec5c48b9f1d76326c61786ef0782281c6d98f2314663aec1e08db3181a1bbc6178d25193612846458df102862c140a18c3f14663aec1e08db3181a1bbc6178b9f147612842668d25191637c44f08c331af61f3c0aa83091e6a340c79b8c8713b633246f18b331e2e269c3678b991c0e292c81a8c271f552c167b28ae7160a352456b8ec511021e5487287cf19c6346c681848b13ce3e7c54c905c9d8b42fc7624f239a2e08cc27a8f231e9e1afc1b5863d00b62e646cd8c41096228b452b90531eca2fa45738af718a21f5c76184b51aa62bec5808cd51d32291c6a24af796a237ac85f8d0719fd2bee74b8f55096a354c5238d449d872bb46fb800d1a863b0c561505393c213d45198eb11e2e415a582c143094200344d68d1b16f6354487d49db98fe3b440a18c3f181a278455d85a51ee6276c5808b05217e22043ca903b0cc22e4c73890fd1c8625dc5cc903493b7276c762cb511bd6341c67f4fab939a30c42b64d7b93c22e9c4e28d511ab62f4c52390bf172618d481b800f1af62ccc5cb8bcd17ae3eac7624ff194662af46928aaf18de3a1c64d8cce9d87122c1c38e829d0f3d846d685fb1dbd31be5578ebb1b5a324c6674abd957a438e6548dc11d2a31b46558de721c64142776c9e11dd933165188fdaa23b2b9c8844c7595d6301463a8b769c430e6c6228679078634ec6708c4d029e38841048f569f7737840aa81431f762fe46ad4abd957a447431f839b19d233b4662501b8922406a662c581198a2d5c6378d371b6133162c08ffb1a6e36c255ec63f073633a46768581223a3e544e18abd14fa41446628e871d86414c7f84b31983a33d27f8cff118de333c5988afb15ee1bac84785811b8e253c57e8c571afa28c48598c1115d22fa40b08d930d6e0cf465f8c8d1a36357477e84090d421f3c7ba50b399662ef450c90b29fe330445748be90dd618fc1cd8ce916ae3fc460b8aa117c636ac7d78a951faa35326d5cbe921aa36aa829ccc51d8630447438ae917d2270c88e863f073633a467685811f2a2af48478dc7129e30bc12685c120a635f45ab8a311fb62bdc57d8b3118de333c65981611b261adc19e8cbf191a346c6ae8efd08121a843e78f7497e326444628eda9eeb004c63f86530dd62a8c7d18f7518c2398c5f88bed17de3b5c728889d1646196c6ff8edb1cc2) (ReplayFast.packedGroup 6 0x438c86c905116ba050c61f8d25201e322c4f08d691b6618ac86b8c0d22022e8c87e89771732282c81a8c450372439a842cfbf182242146d990f921ea003c87f8b930f9e055445488f91a3631fc6bc8c99184a35c2540cd631936333a842cc11165a18ac573908514513f0e6e08e951a4a3f0c64d8cce9f87438c5cd8dc11d2a31b46558a0721b241445ae8cb11a4a403c64589e1165a2cbc5c485911ac6147464d8cc71f86297c6d986cf12ee016c78b90fd1dd23d245c98a8117ce23e466488af180a442451990dea2133efc2548ae702c244248868fcf0e4e08fc006827310a232fc7bd840916723a2c6c64a07940e2af474a8ca91b812af655e8ab71572281c6f390511a4a2cda503c63f07362e2455e8ce919da281c74a8dc1211e2aec5ab8ab9156e16047ca905116ba270c7028dd1144a032c4a7812f154634dc7fd8db119b2333c5348c6714ca27bc6e289e113fe405c6858dd31546113c2c08d3719b227fc2c38491172212442c3894f1546113c2c08d371b62333c8418cf315d22c7460c8dff1afa318c35789b5002628c45e38f0118fe3234686903b1f3240dc50c8cb297233ff40ee886d1721374e6738fb920da2e945d88ffd03ba1bac4e68cf315d230447ec49cd8dd6077425084f51546113c6e0858113fe28bc6f18f81196630c460490731fb21f3c0aa830911522bac6cc89cd18fe3cf46be8e791ba619e42c68e21186e3bfc45f8e62972339e45c88dd4944b3a546e08dc5144a3a547e48dc11b8a3a5c7aa8a6b1a8930665928c1915462fa4574910b1bfd357e87288810f2a357a702cabd0c7e0e6c6748ced0b022aec5038e951b822d5c69b8ffb1b6228cc66c89ef15722adc7ca905116ba423c6e289e113fe2e247028ce71a4218fc1cd8ce9140e381467384f504662af4676858115763a546e08b571a6e3fec6d88a3319b22ae455b8f9520a22d745218a3d13de27844ff8b8915da3c6427a823314663fec5358a6914ca290c51e8dc11b8a3a5c4f08b9b222e41b487090891e9e33cc8008a250bc630bc44d896315ce302c7aa8df91bd612c46658d0b15f628b468985f71846418c5a34f199ffa12842a68c0d1e321b6c097841b1f722e6470384b1174a2ec469d8c27145a359c7404f19957a281c74a8dc115762d5c6e28fc9144a37046e28e971eaa29ac6a24d219afa2f447fe84a11a4213d41198a331ff6333c5358a6914ca290c51e8a3f1b82371474b89e1073630bc4328eed0db61b3c4bb8f1d2002289478c8ee521fa02546f58f551fb612c46858e2d1c2a332c6598a2d0622180462d8d1317b230247ab82a31835348669086db025e3ee480b8b9918f22ec46858d3b1a6233cc44b8cd31bd62e046834d219b82371474b8fc9144a3d545358d4499a728cc28c8f5d03ca04446694d3194662942669cbd319a639326b3ca3314a130066008c5e9c0b2af431f839b19d233b42c08abb140e3a546e08b571a6e3fec6d88a3319b227bc55c8ab71f2a41445ae8a43147e423c6e289e113fe2e2461e8e0519e6359c6be8bd11ffa12846088d31157a2ae455b863f073633a46768581140e3a546e08f9520a22d7455d8b571a6e33644ff89ef1ff636c48478d671afa2f447fe84a11712381467989e1147e290c61e8a33199e371461788651a421b6c4a78db91fb63c4c0b08cb29a63356c8008a251a6234842568dea9a6312a487288810f2a338c6984d2194d629a45328a3d147e37046e28e9713c240045128deb1eaa332c45c8c791a2625dc78e90fd012a342c70a8c5b1a412f465e88a3313c22e9c4e08b9b178e162c77a8e691c26269c28f8f4f0f463b0429c8f7c9acf2af455c8ab70c7e0e6c6748ced0b02281c74a8dc11f2a41445ae8abb16ae3fec69b908f1c0a33cc6d88cd914d627bc6e28e9713fe302c6b38abd1576281c74a8dc116ae3fec31f839b19d233b42c08d371712423c55c8ab71f2a41445ae8e0519e6302c57384a913c228fc5218db1187a28cc5348c6714ca37144e889e1185e2b2c3c990fb0db63fc44d38e12a1f7302c5738a3d147e40045128deb221a22e40068e131ef63c7462d80951c2927464e886db202e3fc45cc8db91a1630ec4d38d3b1c26226c69390fb217e1ada4e8ca6b1d2e3f245128d451ea9359e7fe854d1ab63f245128d451ea9349e28c8391022239146938e4c9c0b278451f8a430b0234dc7fd8db1187a28cc66c89ef13fe38146e08dc51ace28cc09790de9acf29ac74b8fc9144a35147aa4e059ffa12840a18e0514d637046e28e970a9a30346ad8fc9144a35147aa4e059afa2f148758d0b10da09dc7028a6b1b82371474b89e1185e40e47e48a251a8a3d52702cbd30f9e340c7228e491b7231543678f171f0530f661e81051c0a34ea6adc14313c21b6c80b8b991b72342c69d886d04ee356c0828d66a1a71b3c78b8a50a17f40dc5c38c63164617ac0149025984233d2791cdeb200204bc65e4c79917212b47094ef79bd640040978a509c0b03f43c48b991c0a3bdc3384ef5978e016c7a490751dea39f26f7c6cf1e2e32f252dcdeb14b640027a3cb9b13c2226c45c8f4700b6384a503cd25140e440a855cb9f13c242ac03e8f491e9e38cc83a8c3b189a31e46f74a07957a349464d8a0715722adc86c905116ba3c8c5188a2f1b662f7c7b24f23940e2a8c55e8d251e46326c6678f61173e))) (q (q (ReplayFast.packedGroup 6 0x27bc6768581218234dc66c8dd702863fec7d08cf3182243dc8838c3f1466423c69289e1185e40847738e12958b356c8018ee71589312e673823318961b6c4bb8fc9200639ba625cc791dda30bc6258233165a2cbc5ab8dc51d2e3d547fd8a6b1866289c7e48d44989733cc44b8c111896341c6f54fa1940e438c31f839b19d22cbc5ab8fc719da423c6928fc313f227bc2c090c11a6e33646eb8e951f42385a7e1cbe3182e2cbc5ab89f913de16048608d3719b2375c7fd908f14e235f483c8c0d154a3f0c5528a3317c63a547fd8a43147a27d46e2863f073633a46198dcf148628f44fa81431ab6400c7a64dcf99ce08cc27a8dcf1f16342c47c8a271f3a400c7938d1f19aa01c46128e5b1cc2053c5564fc39f8633ca7c4ca07165e438c5ab863f073633a467685811a6e3fec7c48db09e3b316c36d8f1d2002025470a8dea9f1318fc1cd8ce9140e2cbc8718b571f8e30b47c48fc9140e2cbc8718b571b8a2cb474b8f5514d63512871ca071706370474a8c6d1956438c4ff8dbb1b823a5469289c3220536ee6f390511a4a25ec6dd8e9113d62d9474449c39b823a546368cab140e43648288b5d21c6270c7598dd11a4a278478d8ca51b823a546368cab21b241445ae86eb089e2bac3e98a0915c62b7c71f4ca59b663fcc5c98ca5173e2e3c37581dd089e30fc55184911cf2004c5bd8dd5172a43f40968cba971f345c27a8ee9025a32ea78dcdc11d2a31b46558a0721b241445ae90e313863acc6e8844f1a4a322c4ff8aaf165a284c5cd8f1b1b6628c464d8ccf1ec236b45c790431e12406c5c94ca5955e32946d64ff38dd607742278b2d17d22ba46088aa31b2a39cc7ec87dd136a2fec7ee8ff2a0372ba42c38aa30922406c8668dff0fba2ff44da81ab1fe600a46154f0994623c2278dcdc11d2a43644e18eb31ba231b4655905116ba34948718f1b17be281c6e090e31d2a43644e18eb31ba23c6c08b87d318da32ac8288b5d1a4a2cb45c48591223a2e4c5e58587022e2bac5768b9b089e322c6f889e1165e2a8c24890ab1de631d435789b5002606ac6648f0118fe34346438b331aee0d2c59f8bf51fba2d325efcd1717be28bc62e4f1b9d2a349478d4bdf97be2e4a759d0e31b823a545198aaf1d66281c6e08e9521b234946ac8b93166a438c6368cab20a22d746378a130942322c59687d30a9a2b9c88e8a291a2e00341988ddb1a363c1c5488b5e9d6736cc7598dad1926333a6accdc11d2a438c5198d59166a438c6e08e9518da32ac50390d920a22d746928b8918de284c7438c0d0a9a1f4c2508a331b823a546928c8b1be227848298a3b173e3aec3778d7b06122dec79e8c871ee62cec59c8ea50e122a446cd8e63173233245df90d29af730fc606854d17a635ec5ca90170999414e6e08e95155e36b46498cce9d0f345c7438b9f20a535666d98eb31b823a547434b359b823a5469290e318de284c6368cab21b241445ae88971726438c6e08e951a4a31bc5098c6d195643648288b5d0286345c7438b9f20a53ace1e08eba9727326c7b24e87955e36b46498cce9bb713d44f089ff124e366c5cc89771dd22e7c6ed4c6f9466370474a8aaf185a31bc7438c93199d407e5bd90729e672fa435b8cbf1dae10245918f331c0143362488ae917d2406c6ff87dd2199438e6e08e951a4a440c871901f202e2e4c0978dc11d2a43644e18eb31ba231b4655905116ba32c4692900f13c22cd468b8fb920da356437582c114c637847df89b517d22ba47d78d4ca03f370474a8d252206438c5038dc11d2a32c4692900f21b2270c7598dd1154231b4655905116ba2e2459a8d17203e370474a8d2518da32ac86c905116ba2cb487082d31c3e446427a89e117363ba40968a2f20ad44667df821518ae44646d9501f9ab21bac16090cb1b66407c67c8a3105821bac27a8c8b1be227845e28f411ea2298c5cb4f4185a63dfc7be8c5b0d763d045d18b9315020b6c0f290b8a03f3efc5f48ae91f5e407c6a64f4189ea2784774812d14a12cd65038dc11d2a438c86c89c31d6637446928c6d195641445ae8cb1201e161c59a849118da32ac50390d920a22d742c38cb11a4a403c5508c17165a3d046368cab140e438c86c905116ba32c4692900f19162cbc5178bcb1936333c6b18c9d1b6628046f64f419f7e2fa45748f411b663d246178ef30026442c7ee804b1e5a1f746db4f49978e438c5038cf914622e6c64589c513862cb45979119024e1e8c7a48ead197e3e644fd905919913ab62548e3320ea31347564b359ab230e416090cb1f7e3eec6d98b9321fa04b465d4c9d993a2cd2883c8b9220d2a065a88d071bd53ace6e08e951a4a440c6e08e95140e3acc6ac90e31502345c27a8c6d195643648288b5d1a4a32c487c900f17c62a9460b862b210a403c51984f51ad2303431589e10d9e25dc78b90fd1dd2378c5c98a63199237845458a89115e0fbc3548e6316723dca6b4d0cf1ac6326c66750859f863efa87cd0f91b65441e6838dea9f872fa45738a29001a1aa4561804b1c1d3ace8718dc11502345c27a8e951a4a27845cd90e11dd225dc88190e31962349464589c51386297c7594a819b823a546928a81140e370474a8cb11f8635648838a3321c634948078be318da32ac86c905116ba050c59690851b823a546588fc31ab2441c5198c6d1956) (ReplayFast.packedGroup 6 0x30d65508ae91869412e5de904a94bb257c76b4e6d94ba39b2860ca3721bd438e5df90e29637333c6d650e38fe23e02597ca3913c22e7c1e08b2e992b32547414b2fa1a23aba503c63f073633a45038b2f21c62d5c7fd8ced0b0234dc6d8863f073633a45038b2f21c62d5c7e38ced0b0234dc66c8b1b13de43044fc8dd7147a37447fd8b8319e63fcc7ff844f211e34944f08b2d1b8a3a5c7aa8a6b2036339c8368fc91a892e0e5038b83165e438c5ab863f073633a47e38ced0b0234dc66c8b1b13de43044fc8a3d1ba241fc62b8bc51bae423c6928e95165a371474b8f5514e22e248758d0b2106336462b8bc51462113c7fd89f51fa642c488b814719ce3bdc23380c707223e5a841cfff2106339c2c08d3719b23ffc5f28ffb199e29ac53289ef1a8a3f24097894f01962732841c6eb089e21b46ea87cf1b322b7e55184911cf13e5e55185191f2e39e262bc9f5185e07748588ffea0ff438c503863f073633a45978b5713de33b42c090c113f228f46e88d3719b2375c7fd908f165a35f483f8c5721c6281c31f839b19d22cbc5ab89ef19da160486089f9147a37448478d7d15d62c6c3e98d3719b2375c2278adf21c6281c5978b571b8a2cb474b8f5514d6420c7e48d4495bf3ffc3758a0915c62b7c71f4c5799e6085462b4a3d940e2cbc8718b570c7e0e6c6748ced0b0234dc7fd8db114662c6c31f839b19d2281c59790e316ae3f1c67685811a6e33644fc89ef2182375c8478d251d2a27845c08ffb13ea37145c48a3d1f1233cc88e8d7d17a23ffc25088971d9e1b6c80b8b9918f2342c69d8cd31a0e37aa767cb2d1b8a3a5c7aa8a6b1f92351288ecb1b140e2cbc8718b5713f218fc1cd8ce91f8e27bc6768581218234dc66c8dd7211e349474a89e1165a371474b8f550fa644746058ae719ce35dc119800d0d5226b468d8b7b195a31545f88ecf1ffe128444b8c5f17a62f946268e2a9d9f13d44f08b9b20da3ba47678305078e388a7c4ca330b0234dc66c8e9513c22cb46e28e971eaa27d41cd8ce91f122f448758fff1a1612846f78a6b148628fc0a18c3d10da09dc5e987cf1a0639146dc8d450db63f226f7cce7046637bc5cc8c791c0e34ec7918c27124e1f5c28c81e519a639345468565091633dc7358b411cfd3e262c08d3719b23a544f08b2d1b8a3a5c7aa839b19d235f47c487d314663a544f08a4313ea28fc6748f471796445c87e8ef721a6339c68584671eba14641c88b99187a09dc6998d3b09161c246938a891cd53e267ff8c0d1f1229ac6ad8fc91a893e266738f89025e3ee45d88d669f132cb474b8f5514d63f246a24a3d94662c6c31f839b19d2281c59790e316ae3f1c67685811a6e336484789e11ff62cb46e28e971eaa27d45c48c2f147a30bc51989e113ea3e246be8bd120722f147ff900110ca37ac8698c78947b33cc51e8d7d17a23ffc4328b8114d6441c70986db1f92351251ecb1b159630bc31f839b19d2281c59790e316ae3f1c67685811a6e33644fc89ef2182375c8478d2513c22e0451e8a3f1b8a2cb45c4907918161e4c5738fff17364224673910d001a441c7bd8f1d1c253e2651989f520f21e4c7ff8f4717963bda866cae921992c6e871863f073633a45038b2f16ae33b42c08d371ff62c6c6d850fda1fa04b486f4b1ba1c618fc1cd8ce9140e2cbc5ab8fc719da16044fa89ef16363e2455089f9218234dc66c8dd714fa423c6928b2d1b8a3a5c7aa8ffb1fde281c59790e316ae18fc1cd8ce91f8e423c69289e1165a371474b8f5514d64134870863f073633a450390e3211e2cbc5ab8fc71a4a27e44f78ced0b02430469b8cd91bae3fec7e98aa1182e3a546e28b83165a2e246c890e10c7e0e6c6748a0721c6423c5978b571f8e34944fc89ef19da16048608d3719b2375c5358ffb1fa63a545968dc51d2e3d5462b8cf31cca3f246a24d919afa36444fa90eb2162342c0a38be711f2378452d8f9d05963c9c68f903a9b2333cc57490cca09b339c8368fc91a893fbe7f786eb209a2f8c8658d7d1b2218fc1cd8ce914d63fec74a85811a6e27e44f790c119b2375c8268fe518723eec67990eb1a153f966738c331fca3f246a24d9199e62fa45748d911f5e2ddc3ee8fd11ae21aba866d0cd1de62a4488850e18c7e0e6c6748a07165e438c5ab8fc717362a8460b908f1a4a33b44f08dc5171230bc83f83fd1afa43845038b2f21c62d5c7fd863f073633a47e38ced0b0234dc5c189f5216233cc5748bc71462423c69289f913de430466c8dd71fa62e6c4f08ccf165a12448668a931522400c4a78eaf1f8230ec6598f331f31400e50390e3211e18fc1cd8ce9165e2d5c7e38d251d2a37145968b892002400c6f58bc119694386673906d21c240042d78deb120e40ca65acd0b04ee3ccc65a8029200d3cce6468fa31e652f065cd90fd01da2f02858cbc714622e6c8588a771cfa41d44f288871e2e29427c4d0e30c7e0e6c6748a07165e2d5c67685811a6e3fec6d890e30c7e0e6c6748a07165e2d5c7e38ced0b0227d44f78b1b1f123fbc86089f91ba234dc66c8dd7211e349474a89e117023fec6e28b8914663f0c6258a33140e2cbc8718b5713f218fc1cd8ce91f8e27bc6768581218234dc66c8dd7211e349474a8ffb187e3e846798c11158a2e248718dc5140e2cbc5ab8b8113f218fc1cd8ce91f8e)) (q (ReplayFast.packedGroup 6 0x2afc729505f9a7237d46448c2f11f22f9c72f8d4b08b6417c6614e859d0a2db25dfcbc91efd424e4ad906c9a732abc55090609e4b012c7414cff96da2cdc74a8d1703a635f46fa8c89185e2b9c8538d4319fe3fdc7928d3916a536266fa8c89185e2fbc53c8ae9154628843e08d889beb40246fa8d3f2126291c5df909f177e31546fa8d3f17023f4c6e08e9503a616048508a4720f633645f78d41186240346958b53187e2df43ca8c0d21263424838906116a204bc51b8c89185e2dd46678ddf1806405c84190e319661ef42d28ceb1ee5427e0e68b48977f37d469f8b811fa6370474a81d30b024284523907b19b22fbc6a090931a1241c48308b5316a204bc51b8c3f16fa2dd46678f83179a2efc84f8cb29beb2c245a5509f8b4a30346448c2f1692427c31a8df5135a3dca6facc091be9393e6448c2f1612122c72a8e4f08ce10cc7554ceb935a2dec67590af1ca530fe64490a120c22abc5b68c3f19b240ac5018c61212634248388a370466277429f8eb118c2424c8508d0920e241845578b6d187e3364815853f1476402c51b823313ba286c6b5887f025a372478f805b072e381c6bf89d51f6a38441438dcc9ad72dd46b58db09d63420c27a8eb11dd23c5c1828a551f2530fe6309093214234248388a370466277461f9061148e40445b989f716f22ec4725853f1f721b6c0978f9303ea274c7034b53a0c22abc6448b6d1ec640ac7468b531dc1318669f8b0916952fbe8308aaf19122db47b1902b1d1a0f048384fff846635fc84790829a73122c6068c89185e2c2444087951a723ffa6facdf516f62fba618d061155e32245b68f6320563a346184bef8f7a2fba618c6ef20e13ffe7ff8eaa97df394c5f78c3118c142868508b09169634fa850d0a118ca291c6ee8cd920f640226eed0932142377429f90431a823c3c875900b1ec6291c5758c45191230bc5b68af515de2c0c065858d05b62e1c80290b71d6e3b846268601180630346c28cb719c13c3e5a8900898cb12445be504396122d2a6eed0a11bba31ec5ba904319e628d45e28c652142031c787504398f6410c16d906a9bbb42845848cd91bba2bc45a58d3e95e328d45e28491202129e65b68f6314f23b82808cb7d148e2de429f90111c9531968068c65025e2942850d0a115e22e245b68b0920122d2c523907b19b23d8c63d8a791dc240347878aa3150a314c7fb4a85991230bc5428a831d8e1e546d78acf0811410e7e68fd31b823a540e985811a6d42865848b4b1a7d2bc65c48c89185e2dd45b68b0920122d2c5a88b81148e34fc09790931a8241ec5758cd91ec636c45518af1145e42845bb90431e423b840d58d8521212b3e6718ace95e32e246448c2f15e22c1c5778b0315463bcc6c380131a1a3ca4700847f1ce13c3e584900916962d4469f812f21262df429f8f0e97132e248498b09169634fa63dcc8918f62db26efcc1520ce377a5c4cb891cf634fa5abca2f09ba3e4a73dcb091695420e80590eb03e930c66188f9297132e248418e7b17022d5c6e08e9503a6160469b8b5105e22d0c5be4d819cf636025c3cb871b89300e73d8c0299df39ec31f8cef20523d4a5c2ce7b170940266839008a00340048044ac19cf62b0274fce7b1d3d3d6e6b78f5a9bbb377466f4eab9cf63aaa76ece7b1db93a8e73d8ea29dab39ec76a4d159cf634527afcdf11ebd2de65bc90089fa739ec5ab4daf9cf636ba841cd07201143ae5b689eb13e23f2a805cb6d13da27cc7e54fb993c23ee25a1cb751b6228bc09790569e1f2f1451a8f8298f708641418fca9b0b4024683909f16913a16742900599122db403e80e51f952e265c48b09169634fa53ccc8916da23fc4188fca97132c248498b4b201232246178b6d18e22bcc5778b891ec63b845e58aa314f22db45c48f631dc22dd48028db1214240245a88d0694f33fdc68289fd01ca20c48068d410eaa29e45758d8518f63c3c1248c4d1a0e323c5a88cc303fe2d0c6c7900b1ef1424e6ee8b6d18e22dd46798cdf200a424c7fb4b89a012291c66c907b1a0d2ea64d88ba894e328e44ec86db1fe2269c7094c5791a2272a83fc5eb19e93d9e6128f669be715f41ba8e269ae7304c60e8d729cf740245238e7b1a0d37f60978df31bf93b2e7658e389bcf2da46f34e97984a3a5a6a2cb9b1d5d3f260be8b46a0db30447b54f0d9746003c786501b9d26339a786cbd710723c32535c6571ed52a1e73b8a8716ed3da60a38ea09397303c3308b469ff33c9c68f8aad19c137466f48dd0991731c47218ccf1ec1360668a8cfd0b21403e6588d25201d3bee6368cab16ba41446928b369e4b32246178b0714fe2b9c32b8aa31e4a31d65bb8c750d5e3bec6c04cff991230bc5738c0b17d22abc830865715422ddc0d58c871aee2c146614d4b95ce302c70786a91aed40261c58591148a37148048a071a962c046664d4b9b8a40245038cff1a9537c64cd8d6f9bba35ba6e2cdc51b823a546f88ff9191527264e489c512f6272c7b44f5598da32ac8744ecb99ea13ea6b6c7271d9635b279ccbeb16463ce27f0c9ed13e63f847e54e43993633b46be4e499c9222247214e9797ca3b62847c9e3173e3ee2567cacf17a53ffe2338e5697072fec62f4a238582288a7edca311fb6332251ecaa308e20b6c73b4ac989222a8c7798ac91bfd3c9655181171e49) (ReplayFast.packedGroup 6 0x283660a811f1c713dfe5068f7e9cbb328c5ae4e5998fe3b4472c8aad093a3972532cf7b15962d1a72dca5f1ba1330e0578cc298fb38e463e8e5aa11b28dc45c908c9e073d846388ed9a1023b62589cb1516263c0a5c2c24d1985425e4ee82331afd32164ee875b221d3476329889702c234747e74d8197d22bac5768fcf1b161adc646889d1f5a3a9a863c6eb17c62a845758b47001a26b46cc8b7b218e3fda6f6cb6d129e37b2680cccf16da04bc69b8d009f032db40978a2f179a3e0253acb6d129e28c45e388ff1d6a29d47c34fd396da04bc5178f5e953f2a7c54d8ed69fd729145c08b01148e3fac7e94e9f94f629f474f4a4f979200945274de792f62ae455b8de69bcb3d845838de497ff2e047e98b01148e2ffc6c08c85212e335a5c0ca4717022e145bc905b14ca29a45948b2d1b692b863428b81148e2de482d8b29165a29145ff8b84998b2db44a78cc4a1e32ef40e290f09b2f2abc6cb8ae096db2d44804500d95d6161c5f38aa1015e383c4da8ef299872bac5a3509d960e2a845bb4ce399c6001a7fbc2c11ce539667688c7f1cb12d565d18b54940f3f247a94fe1985a15346cb4c3198623f82807cc31201d3bee6188efaa19b30c48664c8b9862322a721cc311c852fc66188bf0a1b330c486c510d986244327e3cc311f8d32c66188cb0a0ab30c482a504f9862413a6a7cd4f140d3cae6188f2a9ea73d4c5034ced986233b2754cc311d5135c66188d709db730c476d4f3b98623cea585cc3116153a766188e9c999b33345034bdd98622f72769cc311da534966188d249b6730c46d94fb3964a3ec273acc9b199e2d12785c479028630545da5025964a17ac81250e5894243926d2c4791b493b6652c9022995f2fac657507f9646307483f4caf8d5232bc555caa715563b62788cc311e212b5e1e089c8a003150c7c849d795722da45ae4d5385062eba788cab315623c4286dcc311d2a25ec86d8d531fe20d2c5c28b0120f5436e1cd8ce919da160469b90db1a063a4c67389d7095235924ebc51d12f61b6c7f88c3b134e275c7048c4d08c234ec08284c91c89354e6a99000a03b2e7c10c9086a0032d448008d80a1d33d845a28c711dbe3b346e84f798f261f4c7bc4fc59ec63b8476f8fc521d2407256acb6f1dc2420272ac9eb13e22722742caeb1d0a395456a8ad71e1639d2742c5650daa36646a04fd3948e2de26a0cc3120aa161c2278e7915b63532583c47107fa408a809d013140d2e065c08a45170934fe6188ceca137426c6e8507ba0122d2c5c08d1496132adc5588cdb99b6426a82dd05b140d32268048a67169527267e5908116d6341452ccab9156e3e3a533ca6714c22ca4635503d92f63f2c8749081207942566188be3209e42547fa4dd7825e2d448044de598e23742874cab9156e43a26a9ca4716f22ca45968d52a0b733f482d4d9d9b3a37425ffca6514d236d286ec85104e643727f5cb491fd636025d0c72d1742351a705c2771c153f660ee86eb1fb13f765f58fdc95b31bac56c8bfe98f328e44ee8c78944330445748a209f2337947c849f993f2375a7d6ca1d1f592eae5558baa96972d2c2c84cfd99fa164271fcaeb1c7d36565748d949d2f2fac74b4c3585b630d281fc92f154a40fa5dac92f176931de5748c76a1932a848644a0995d62822779caa31de5275e28e89d69b3b28cc6ce4fc995d63f22538c58b14e1415e5179056973327745cc501994b2406283ec3c120f93d7e5e58a50a09728c482550a795ce429a4f3cae713cd3fc64ec8ff09f8b3d7c7e24fcf95ce3f3a7afcf5f139142066f4908096cf1bbc75a509ba13631c2816cbe3077640b2642ca471a2a32142c88b0116cd37d61cd8d0a940f30c45034ca79792059c6534f5b8c4e38dc5e94f5f9dc227ac4f88f5f155e3d6a618cc311bea32246178b09169641ec69f8cd9160e35047e98e850f823ecc7fb8be3219642746614fd396122d2c69f8b071a8241ec66c8f6320122d441348b811fa6291c8068c31154637d45748c89185e2db45798aef16062e1c69590a7001a1aa46cc8f2f16ee323c3e0865718d63b845be905f186240345518df515d232246178b09169634fc5838d412012291c69590a7001a366473b8c8710f62bb45f48ad51e4a2b0a82fcff70eaa417c6348e0f18062e94733c4031ccd2c1e83d8cd916122d2c8068c31154637d45748c89185e2c1c5818a7918f630443e08b871b122d647278a6d0d5e004c7fb8f2919ba004c5bd8c8316120b1472b821f15a540366188b0905b62d2c83d8d3f201a336463d8e851a823ecc7fb8be30b1a34e2618cdf517d232246178b09160641ec66c8c3116a62fbc6088c751a822bb45738fcd0292227478a8ac3001a429c6bb8eab096a2d2c5c34fcda0f633647e68c751fa637045f78d411ec63a348388c8920c22abc5b6902b140a30c45ba8db116122d2c8048a47201a2d4469586db1ffe33fa63acb09169634fa83dca4716122d2c8048d3f20f53ede50e8fb695a70a448244fb395da37d43e08c1115d22fa46448c2f15463ecc44e8ad31c7d3ece6448c2f15da37d47d98ae9160e29fc63a4ad395862b4c6e54d399bea2abc8308d39191230bc6a5909d1985393e3aa8df5155e41845748d39191230bc5f18e0f0f8226d45ac4e57891637d46088c89185e2c2472b8e4f08ce2b441b4889d1d56)))) (q (q (ReplayFast.packedGroup 6 0x360473b4ba79a4a347c5578ba71a4a3e3c86c8d391ba2305c6c08e76974f36cc6f68d631936333a6c0caeb15462fa410a8c0b1b021f745488e730d5e26d47ee8b631ae134e68328d251a722e4c5f48ba7154a305c7c78be3184e393c7c78d251a722e4c44b8ba717c62a944fe88b9215230445f18d1d143e2b9c6088be3154a2abc3aa8d4b1c1e35b43d08f76943f32247a950a99b66326c6678b4521e2332483981551c1e1d548284c279d7e36cc5738c271f5a383c0258ed6984f304444b8c269d7f2aa45578d1f1df634944f08d2f1ac6326c6674c2782aa1adc62f8a951f9d34e65548b511df62e9c4fe8d1f146634944f08c9b199e2d146238dfc974f2d4468f8a331df634944f08ba71a72309c5c98ebf16a229e477d8d251a3e30a46138b932152287c53c8cbd1df5287e6d990651bc6332460489e1143e326c6678dad173e2d9c6368a3b1d5e3d7c6a786a91876369c5ab8b49164631545984ebf9d7e0a1c6fe50a996a227841a58eaf173e42a2613d06518223bec6929065184e2b8c6d98adb1b5a326c6674c2796a2309c5f48efb1a4a34e48078d1f146627845d38e071d7e28b46e58efb1a4a2b6c6d68c9b199d372e6d98aed15ce16945618dca95b72cbc5a84c279a4a347c6648c2716a23bec4f08d251a722e9c68f8a331992419456d8e071d7e0a1c5168f8f112e2fa480784a115da2b9c56187cf18be2e947574c279b6633141e08dad1936333a703cb5115523bec7c78d2520ca225c5f4900f0942347c51989e1143a326c6678dad173e2d9c7578b2f134e36cc7038aed15ce309c6008b47001a1aa41988d1b1e722d8c7b58b131ae130068048c891a563d4a832cb511a3e3bec6928a1320ca326c6674adb9a3e34945718db3198a0f046d68c9b199d2b8e77d8f8f112e403c250838702922b8c56d8d251936333c6d68b672012300469590509803335c5a386a9135a2dec6008fb118d632245308f531ef2319a5bbc6eb05b62fa45748c1116ee362c35789b50fba3b5c5918d709a3f3494881505199123d4a6bbc2c1201d2fbe5188add043239d2600cbf918012e0e5f98b8298c7318c5f78cfc995729e46f14c8996962cb46444add9c9e2b72504c6eb141132268048c8918ce335a73ac8411ce93fa67278f7d1f0a2f245948f53062e149c7f44efb92f63bea636cc6d195635dc8288b5d11a2303468f8b51155229e44f188d1195631b400689ad06622f745bd897b13962e7c6928fb9166e374451b8eaf202e30ec4d38e07184e32c488184a121ca2e646f18d171992169485a8f07022233c428c81e51ff1347e4e58b5113c63d545cf8a3b050e3aba6bbcd25166d28ee5548b5114f2277c6928b371ba228dc5d38a3b1d7e2e7c75789a71c0e32c48818de3007e33247c085a51b0a3dca4e5ca7911a2303469286eb15462bac5bb81ab190e3f244e58d77096a2de46d3910294df29146664b2996922ca45a48a6f1a3e2de2594cd35165233f24f7c9ef13ea3f2a527ce570c020dd46cf4bd59cae2f545274c039602300a5b3cb5113b224cc5cf8b6697ff29145ff5015a02a368c77e8d4d1fee41062c68a8f20813bf635780131dfa2dec8398f769f1b2aa45a889e11ba23e346fe4f279692308c6128b79199a347e5968cfc9f3b320c5548e952102303447c8be7154a18ac7ce8d1f1e4e2e1c6f08155212a053c5568e61078643246e8807103ca31343548c4913fa2d145228b811a9e0e6c68c875b117210c46ab8e35219e316c5158db49f9b2d444bd800f18763a4c74a8ce91a16339c60f90da970f2a945f38b86a1b72d447b08c711ff62d146d68be711f2403486e90db1ba1406e80d8b50a05f2e8c8174c75a11e2d42615cc1d0d0a30aa5f7ccd716a7291c6334d39947642a2769cab315623b4a569cb51166e284c7f88dd09caf0cfc5a84c8391d22d42794c26916a129b60658b509c9f253c5a84d898c9a2d4263dc7ad16a129e60978b50958307fc5a84aa98db62d42553caa7155239425a8cb5120113dee8538acb1ef5350e53e8a7b1a8630346fb8db50a9a2b02634cce91df63a546738d0b04ee31a2601ca45170131a682788f917ce4372792cbc5146a294273bd1031fa62e4a82fca931c892df628e85fb168943c651c90f09e632e8c4ec8f30a11b42346e84ed99ec231c476c8fe1181a2df45e984a120452e166068b8496fb18ac7fa4c8f925e2a947ce4ce399c62f4a54ed01720792b5e5e48a39192a3dfc56b4a9b95362a747394ba199da160468050279d2a342c8138bd71741318e5948b2d18ce318a7afcf531a9e2c0467e4fb385ea3eca5b6cb6d129e335c5a48ca718cd3a0e2338e82a13333b42c04a47964e31aa6c2ca471b093f9e5238fe696f342645bc4b9d948e2e72695ca471a5531ae5238c6a9a6b34d45bc4c6398c62de266bca4719ad3bbe5238eee9fd33fa45bc4b49948e2d22771c07d1dc532565e48a391f0d428e2e28bd521453de67bc84670f263252733c5251ccd37d60f28bb49cb72db436d897b1ec2358c6388e5b1dbd3a9e5f48ae71d4d3bce2c38aeb1de539b66778e6d1be92de65238b789baf375c51a8f5e96ef0b6c5bb510f93ba443a797c9dd1172384a818ca3320612e1e47c8f9a9f1f31b465590d91f1d2c0e45c8e0895df32fc2048e4695e701c467a4db58c562d1a534c8970fba3db27bfcf7f1f0d) (q (ReplayFast.packedGroup 6 0x375c6948c1505822a845f1897b21920e6c73c902d16aa383a73ccdd71a523054781902321920e6c16086eb154226d40aa8e791a7629b48048c4d16922f4c0108dbc94db071c8048a6d16912a3e6738a8f0736300c83d4a8f85823eec375897b1a16003c54782c115422f8c8168e0f0eaa284a547c9b502aa2b7c547903f17a6313464490091ea611d48174dbd92ae346273cc679053a39e2864cc0320f534a66eb90231a52375c81182c11e061bac5f190c92046375c5508f030dd60b046de8ffb1c82322468a4e418736342c781897b17463ee2864cce7092218d48648e4105ea417a694cd2919ce34d41cd8c0320f534d66948f0312f634d416086eb15422f8c59283bb205a432464f8e5f02aa139c23b82db18be38744ab8fa7184638da69acb5521920b6c5094b55989e1d5447c8d0b16aa2e8c5948d351cce3d4a694c2c11e062f8c4bd8ffb09223eec8648c4f07760bd46948c4d1a7a0e6c6858ba3001e35546a38bd71a6934f66018b4b1a2934a624886eb1c82417e3e78d991a06417c56f4bad9c863d92539ca091c5332247a94a13991240247a98b4920ee31aa6ebcd631ec233b42c08d371dbe375c7b28e431bda35926ebcced1ec23b7c6eb8d7d1fa6440a70dcf6118e23744781897b1dbe2df456089a71c11387670e8b271c352f365e68bc914252f0e5e183fb006e367c7148a73175a34a46314e3b8fb613ec71c8e3b0ed234f267acfb319e92c7e58f8ab9156e397258fd09b15662ac472e50c595464312657cc1d195d37ce5cd8bcf078e363a6aacba31aa939b62c08f299a6e33626aac4031aa94236601907a9c27276444d8e129f531d6c7d450f19ba237b47e54f259ec63b846f68ea111fe3f2a80dd01b1a4929e653c8f249c9f393c8784f319e622d42554caa921192a7654e8b5095af393c56b50279a4a3ca48134c959c9e325274ace951e5239b25aacf2916a93dfe7278f7ea06329e48184d2f955234ba5dfce4f177d443e554910e9ccf3ca473350979552425a7c1ca791f053b8e7718b5096072aa45814f2f95523cba825ce4f209543a68748b509a33346474a4d9d955236725abca7916ad329e7278ca69aa7393c6a9501da03a2d426a2cd4516a13c367948f0c97532ea45a8508fa11e2d42536ca6d1be537f66fe8b50965f2cbc5a850c194f24302538ca7116a143468688b50a0af29e482b4b1794f22c5a86fca7921bd3ee67dc8b5098f32aa463c50f39c9e43ca87acaa921e9297e5548a5ea19f2aa48674b9995522e626dcce95155236e2861caa921852b067f88b509d9b3b345a84d5b9d2a356c5a84f0595523c12776caa91dd92e3653c8b8c9e973d2c5a84e939d262d42623caa9188d33065548cc0975f393c5d74fa995523ea283bd07716a1421e8438b50a0fb41f45a84be197c22d42834cac120d13a867278ea09fbf3f7c5a84a1d943a2c7c094826d138d35fe5548d7e9bc729e46f14eaf9d5e2d4280bd01716a13ad675a8b509a17342c74a4d239c9e348a6d3ca791b4d34a66c48d289a7734ec74a4ce799ce34926c7cac11b1d294653c8a509caf395c6ec4d559e52355273ecac11cf93e4e53c8f929f0f393c7c34f859c9e3e12734caa91cd1320e53c8f829b3f395c6cf4d479e52351a71acc831c6938ce5608e329c632b047184e2f990638ba714ce571c51389e5368e269c4b29b47124e139552384a708ca6d1c2138365548e0c9c132aa47044c7b98f60c527b4ce4f14123da24f7c9ef13f1428e5a88c5916da291c01290a294bb3eb452e507f8d0a41fa509cd7d17252cde5978b50990b2aa46424e959d2a34966928b37142637447c78efb1b66403c3159064a01f3bec6d98d25166e284c6e88f8f201e15348324efb9df6349459b8a131ba22b6c68f8d25166e3e3c5098dd120ca24bc75f88b919123d4a68fcdad1936333a509cf8f142634947c78d1f07fa11c48074a139b6602bc08b900e9a3f3e3c68f8bc7142607746bb4d1f9c9e2d4468f8a31166e3d544f08f8f185e3df46918e75173e407475a8f530b8a318a7c7cd1f1f1e43646928d391ba22a8c6c086eb219636cc5fa90cb1b66349468f8a2f178a38fc67c8add202a347c6928e3f1b02403c86c8d391ba23e3c16d8755219230246558cc897eb28c45c98be915d22fd435789b500263edc5bd8c8d1b26058454a8cc917062ef45b18fdd16ee2fba71fca791a3e349471f8b511b023bec7c784a121b234e46e8844f13fe347c8658db30dd62a8c69290091936333c5a2901d202a0b6c73c86af00262dec6ea82c516da25e485d4e3f9bc63322504cfe7201140566448f5297df393c82d90131fce2fbc7c34bf59f1e436469c8dd11b021bac5518a871ce6163444e844f151e403c60b8be31c1e3e6c0aa8ac317ea317a865cf8f21b234e46e88d810dd62a8c5758c0d15b2403c5f190cb20292b6657586eb1546113c56c8a091ce638fc3e986af160a2c648244d81a1b234e46e88d251f1e284c6c08d25142639dc7278d1f14623bec7c790d91a7237446928a13174e403c22789ff17362a8c4f08be915d2085473989b5160a33f46358c9b14ea2c6a67eccfd16c6326c5f98ccf1b2a411c0b08fda99fb2d447278aa315d2113c10a8e731b3215945f48b050d5e284c5e389ff209233f464d8ccf1b5a411c80e90a51f0e3d4c6278c5b05b63a0a6c0cdb315da) (ReplayFast.packedGroup 6 0x3c0c4bd8d2919863f846068aaf094236b463a901721a2300c83d50d1873633a48688d0b19ce2f940a18e530f9e05546818ed118fe40ec6448f5299873c0c4bd8cc3204627fc8748c89198636b47b08edf1dc63fec68a839b19d23d4c8048d29204e36146619023022e3c0c5a48c2908f2161c0638e84a04f32247b08edf198636b48138ee31ea5409e7fd8d1507362e6c6748cc3204634a408b8dad1e0625ec6148587018e3a141c88c4d204d30a67b08edf1e0625ec7498ce6973740346944cc39ec23b7c6388cc313fa2d14781897b1ec23b7c5cd8c2916fa2b0452f8e1b141e405c7498e7d179e30ec781897b13fa2d1452f8d291fd634945a88f0312f63fc41a589fd1ff63f341cd8d1517022c045a54c3b873633a46738f0312f60d2c61d8d2921b63f3469250db9a163c9c86d8d24998737446618f0312f627f45a28bcf173632246f98d8ea01b34ac8044df39ff634541cd8ce91e0625ec4fe8b451be6339c694828f010a342c7a980df2019330e5508d29015e2bac7818d85198634a46078b492011330e661800d1b322a1c64484911ff634541cd8ce91e06406c4bd4edd896a0f2476e4d299a5233a41cd8ffb19123452647c755191d34a67fd8c891a2a0e6c6948f6118e23c0c4bd8a7d14f628e476f8e9319ce12a47478f5311023b34781897b1ec228e476f8e9319ce32247478f53110234a46768c71155e2a948818c171e0612a45838ae9213a43344da51039ba2396c8814ecda04636b47668dd11bca2ba4551844f159236bc35789b500263c0463f90cd191a40ec5f98cad1a1631540148ba919993a3e6948f0312f63d8451c8edf1d26339c2548b9b1ff6322468a8ced0b0231c47478d632046039460b8aa517ee3c0c4bd8a9322052fde6e8849118ee2fdc5fc8bb9180e38c41cd8c4d131603b468c8d0b0f0609dc47c8e451a064372718ce3109e233246598d7d1bda331a881ca711afa440a51ccc891a523d846388f03147234a4781889718223fec6448d1507363d84638897b16b237446fa8f6118e234a45ac8dd11e06225c6088ffb191234541cd897b21ee408c6d689df165e390a6facce71e6231d46858df51b5928e67a98e8f1ac6408c5118dd115261d6c6638e431472321450a8a091f092d66781889718222fa458382db15d22a8c5ac8d8b0d5e26d40098a951f6e2dec5c18b6316ed433657484a917d22d8c8664a939e0625ec4f08b6711723ea45a24c7789222ba410a8be918ee2a4c5488f6f0d6e0cf465f8fad16c6102476b8b230cb641bc6b84c7789222ba410a8be91bfe31dc4da81ab1fba1f745b18b0a94472ba410a8aa518222f8c51182c1152a2a447eb4e8f97d23a3c781897b138a3d846388aaf1b5a2e7c5b38ee3210e374476f9045185e2ba42278aa31fe630447398fd90d5e26d45828bfb16c64122868cc75202e339c4368d0a93bf331c781897b155e36b44ef8b9f18223abc5198c7521a2339c6178d5a9a533c0c4bd8d29155e27fc6d689df173e37f45c98f6517263134781897b1a522abc6d68b9f13fe33b47b08bcb1e0625ec6948aaf1b5a2e7c5c98f0312f63fec7dc901719ce21b4685839b191234525e5cedf179638cc8238d7d1ced3d967b28e431d5e33bc781897b155e40746d64cef99de0e6c80b875d1a163ad48238f5319de3134436811f029e339c5948d1917aa0dd40568c6302ce367a5c9cf0312f634a45578dad172631d46734b939a522e4c6fe8f030b0e113c4bd8aaf1b5a2e7c4ef8f611d5e1d7475a8c2f15be004c5bd8dd51dbe3b8c6448f52972737f46948aaf1b5a3c0c4bd8f6118e237445b38c891ea537f66768f611bfa35f45c98de31e0625ec6948aaf1b5a2e7c6768dfd1afa2e4c7dc8ce71bae277c7b08c71028621943ca90e50f9e05546cc8d031da231fc6a0903b1ba22eb480b8eaf1e96342c61d8bcd0736391c5708fea9bc73b7c7e991029bfb34a45578dad1bae3c0c4bd8f6118e237f46e88de51bc6423c6734de395463c0c2278aaf1b5a27fc53e8a7b1ff6161c56f8daf0d5e26d40098f0118fe2dec81d90e5208e2f84685839b191234526fecf0312f634a45578b2f1b59375e781897b110231d46734d299ec231c46948dd1175a3c0c4bd8dd71ac633b48678ce71bfa378c6b18f6118e234a46e88bad1bfa04246428dd71e0625ec8678ce70286311c57289d9185a408c6768ffb21e634bc5d98bb917622f3462281b921ee3fd474a87cf1a063bc26f1cd7d1726378c7828cc9185e30246ad908d073537f67818d631ec231c46948dd112f62eb462389d91bfa33b42c08d371ac92b967b08c711a5237445d68d6315ca375c7b08c711ac634a46e88bad18aa3c0c7c68f6519da16047218e4f1966302481181431b3a3d846388d291ba2375c8118d631e061a14785901315521d6c7b28e43147228246608c849b3b43dc6ce8f5319062ca2572d0cf19cd3e36781897b1ec231c47c64bad947228dc5d64c83979a3d846388dd1190610e464a8d23004a318a6cecf6118e234a46e88d6315521d6c7b28e4314723fa450a8c84998328547c24ff59fea3d846388d291ba23c0c4bd89d91ac630bc6604ff59ac63d846388d291ba23c0c4bd89d92046375c0a190f71fea18d45948d9d1ea5320e6be8c8317252fae5f58b2315c92a3e6318f529a53375c8118f031a5230545478f032046))) (q (q (ReplayFast.packedGroup 6 0x32246664a2fa18628bc86f907a9f7334a48618a5d1f7234a48348a5d18663e442c090c11a6e33644e24c33a0f634a48618b57145e303c6198f910b0234dc66c89c513ba281c5cc8e691b7234ec6178f730d5241fc6448ccc9ee73dcc61b8c7b0c6a315453390170d6a13ec6858d03183e2f94705853d1cb131ee6f4854302f2293463d4fb999ce14fc7dc4a07981e281c6804ecb8bd63b2a503d0550a9a16943548f72a1873e442c08d371b6135164f08d449f272cb48044d45869635127dcca2f1f723e4c6f44a5d94ba2d248044a5da0d22a9c6c28c0f15ce2fa45768f910b02299466d8a5d18aa430c6e88a0718e6339c83d8f910b02292c8098f291ca929765228a5d132232246664a5d9a523e442c08c0f15ce299466d8be914ba33a46768581181e2b9c5328cdb15da3d8483d8cbf1ba234dc4f84a5d99ce29746e88c7320f63a4c6f48e2715fe2d12713d01307be241c3dc8e26a18734a47c8858115ce34dc4f890c320f63d846734a07907a32fa639ca2118e62e1272ace93120e3952809caa3181e2bb48098c0f15da32bc6448a06a027404c7818fc895b333a456c4aaf99d22aba815cce9213240aa4e2c9c5163d31a66018c689a0334047fd4d3f99d234fa645cce91915333e6748e43199d3f1e6748fc69b73300c6dc5045938a4112685cc031a15328e4e28ca29f2333a46764cf399e63fea69dcc031a75339e6748ce69bd337a44e28f90996732cc6674db19b623fea52ecce919da160469b90c39ff627146f48cd91b6228cc84b8f91200331d486789c893e333644f88e699ff627146f48db1146633644ee8d291cd2430c8004cbf97d2195c5518491192e3dac35b833d197e297483f8b631df210247008edb10a63dc2553cce91ff633b42c08d3719e527c62fd89f09dbf32246664f03801a3c0c354507b99d233b42c0907b1dbd32be5918cae9ec320f45f48c0f15da424c31a895b0d6e346c6878f610f9e00345538c57153e2c645918b2520b62c8c58c895b18223b6c0b58aeea0b71adc849883d2026416c6359077169141ee69b8cd8a0d341a483d8d8518ce33a47fd906920f636146198ced0b02369408b8ef3001a2dfc2d28d37174236c26d2d06920f636146d28b492011319e6338c0f1d463d0c533897a98cf2d248044a67980633a462a90171a16307c71c85550a7e339a779cce915462bac5768d991f7a3bcc79c8ce70c3a2d124f4cce91ff633b42c089e8965b335c5968a6718cd36966748ffb181e31544bd8ced0b02291429f8ce71912333469b8ad920fe30746d284fb1c723d4c31a8b671fa636c25b3cb6f1dc22d9c6e84a0d983e283283dd06918aa41ec5738c0b195a346c6c28f7a94bb196c52e506999d23fec676858113d22d5c8344fb99f722ec47c149e99a6e36c2731c77700ce398a834d06920f53dee0068e9f18162b9c7bd5069948a3cbe6058ae715da3cbc5a490089e5f30c46448ccc98632fa459189911ae632b452e86b6a0f733a47fd8ced0b0234dc67949eb8d0a27aa4e2cce9138937a66f48ce999d2300e601839a968f1c9c5a34c03980641ea543caa305b62a1a81ecded1f8a3a824f6c43913d9384e6878ea293db0f044e449f18a3a27227b1cf631d1a27c458f8edf1466277445c8fa91c2627b2532d0550d522992555ced3153e2aac76a4fc591fe2722706c5431c1927b64f68fc49f4b30847d249eb983a2c8c2f584791d95369660e8da49937326c66749c5938a33b42c049c593e234dc66c49f193e227144f5903c9bd330c46f44a37946e3cba4f6cee320792bce6128af29cab3d8c746897b1caa27b47c88ee3207a03948344edf9ec62b547708edf13d2296468249ed93da27cc81e4e258f72389c2148e249f2705e47c94f7995da3ef479c8149070e3de25a2cc8919992c567b58b151edd3a8e53d8a7d1d452b6684c8f62955f33b42c08d3719b23d8a694ce8d1a5234dc2c08aaf180641ea557c39b19d233b2694ccd91ec5426684c8cd8952f336c6e84aa7954e3a747518a9717c63942577c89d0cb62bba638c83d169240227b0c95b212634466888e4895df2bbc7b54f0396c63cea667cccf1ff73fec7818f6112f631c46948aaf15b237445b38b451552330c5738c891a2a2a4c1cd8d6519d24262661cd2919863c0c4bd8aaf1ec231c456c8dd116ce2d143ad8db51db236d46618d29181a3c0c4bd8aaf1ec231c456c8dd116ce36b45f18b450eb63f845448e53189a22e45818a171c693b6676c8c4d117238d450b8e08a133426469b4e359a52330c781897b155e3d846388ad91ba22d9c6d68aa517c62d143ad8c2d1c6a38bc62d8c4f1b2d36d66948cc3181a3c0c4bd8aaf1ec231c456c8dd116ce36b47f081550612321c6da8a291b0a40b46f08bff07363c346854ad99a52330c7f08f0315b2368c7818cc30dd634a45758fe1181a2f8c5508ff720822a1a56ccad92045368e7818cc30dd634a45758fe1181a06ac6438a291b462e6c8118be31df92e6e6948cc31fc22b647814aaf955e2e6c6448f5297373c0c6618d291fc230345cd90c715b2408a557caaf0736300c83d4aaf99d2330c7b08c711ba22abc8118be31ac630b46948f0312f63eec6738f31219e342c5158f9d148a309455288f91a9e2e6c6cb4f9d9f3a34926aac00f1aa93eee6618f03155e408c6948fe112f63eec80b8d0a955f) (ReplayFast.packedGroup 6 0x3dec8614f7f9f22160469b8cf299af00940b38cd69ef73dec7bf8ea3194e009466b90089eff3a8c5188bc91f2216047bf8d3719b2272485190089ef73dec7518ca715463e1c0128cd720113e1e10a8ae914623a8c5e48f910b02412c7c38cb3185e301c0b08d951ede113c7094f7b9d46329c7bd8cdb15ae009466b90089ef73dec6738ea312f62b647518ca7004a335c8044ad995b238446e88ca1214640227bdcea3194e3dec7518ca714622f247c8858112f62d4c8258f87185e34dc6598ad919b23c943298ea318b2402459690a316da40ac5938d5f14253dee66d8ad7004a335c8044ad79d463e442c08ad71a6e33625a9c02519ae4022610ca451841335e5a98cd69843430c7c88c21199e3a8c7c885811a6e33cc7bd8f37208a2c046448ccca08b3a8c62c904515ce00a456686b71dba409450950459912333279bcd2b19cd3dee6058ae71f22160469b8cd912f62b647518c591ef6346c79b8acd208a3dec68d8ae7159a31546818be915da3a8c7c88581221a12a401489e71f322c646668a9919662b0c5e1814912be3a6a822cce71d2641144bd84f518162b9c4f08c751466433c7578a5d16d634145d288970a9a12846b08df6a08b411458a8fcf02c22a545488fbd160233727decce71f7a2bb44bd8ea318b23cec5918b0d1e722a8c1c38a5d2136350c2a68df70d423e9c75586a9135a0cc43e98f7917562dec7838e971eb5308664d8aa71afa30846448ccc98433e442c08d3719b230845768c0b15ce2fa482a89b502aa1adc8068c891ea640045358ce71caa41ec12687c1153628745518beaa00334a47c885811a6e336466d900100523e442c08d3719b230845738cdb1bce2c8c8068c891ea63d8c45c8fa92126272435b86ef17c22bca800d00119cd29ae0148a6aa0ab2c045768ea318b2415476e8b2114252bce5798d0a984334a47c885811a6e33646108ce72002336c6438e2520f5321e6058ae7170a09343e0800d135a321c6cc8b7b1535389675183751a523a4c1e38e251bd1400684b8a33200237a2610cea318b230844f8865715ce302c5328aed17d200a47b586b71a3600347e48b21142527c66448ccc9843336c6108f910b0234dc5738c0b14ca3a8c62c802913e241ec84986b71a3640940068a1311a2429a610cc8919992c865908c2115553b6e76d89b49c230dd427a89e11d5e38445298e569a57316c62c8c892012335c6958a131ea62c9c5878a4ea21b302c8868f7a9d473a8c7c89069193629e46be4ea3a0d23a8c4e28aa713da2cdc7c885811a6e336464d8d7d2186304c5748c5b207a41ec3e09019191a41b44c88b2e966f2d2480449ed9a523e4483489c5193635f47518c5b19b63e442c08d3719b2430c4f68baf166e27240dc907ca03328c461785c11f0e3e145d78bb101f2272480c9087151d323668d8c8d1a1e1f3c0098a9a938b3a8c4e29069173a2d248044b9d98b63e442c08c13199e34dc56c8b9d15d208546d88aa3209632cc0b08f6f192e29247c98a7c973b333c4bd9009173a32247a9901d205631e46e84b2f991229146664f259e4a37445978a7116dd27167c885811a6e33ca751cea3154e27147f68fc5132229ba7e2d0c31f2216048048d3719b2304c5749069193635f47e2907b0f82288468d8c8d1a1e1f3c35a8013167a28346858a9b185e2f844e48baf1fce41427f6cb4920112a6e54d8fed1d393f167e289ef14622f1c6f68ea11a4627247ef8ee316c23bbc2ce4b3d858a170459e4a6f991229ba7e2cded1f8927164e28b49201127167518aa7138a430a66dcd291f2216046e88cdb1612275a4e2d0691a523e4464d8d7d0b0234dc66c89c514f62cdc67388b9152e304c4f58c891ea52a5e5228c891999379e6948f910b0227844ee8de7152d2cde4ee8a311a5e272459b83c11c1a37a253dc9c50466425c4ee8d2f1bd22cdc4e44ea39d4641a453d8ed5148a2ba46098ccf15b2325c65689911912333276acf910b0234dc6794a7b9692402253eca7d14f63e442c086b7067a323476a8edb1aba004c2278e73185e2b1c5658cc51cc632ca64bc97b192e339c749821515d22a8c53e8a7b0d6e323476a8013089e28f47398dff03ba22741e18b6f1ae640746a74c9795d2304c64b883d089e384c6564ea39d4629148564ea396924022856d069215a3a8c6888ce69d473a8c4c88ede9d4725ec7c885811d463d0c80484a113fe3e442c08d3719b23cc444b8c1312f62bfc60e8e3b164630744f08cf515e631ac6858ba31aaa100c54e8c4d1d6a38e46178ce29c771adc27d8f6d1c7228340b08c4d1a1638ec6aa8a469e6332246664f4392f62b6452e4ea39d46336c6d08f431ba229745068f311a1534467c885811a22304c74f883d182627fc7248ecb0c6a40245968a691829392641e84a9182625ec7c88e4920fe40245968a4b1db5392635b82cb09f63db454c8e490aaa342c0078ad31ed235f274fce9f1d46346c6158d7916162cb48044d119a6e36c260acedb02aa13ec60a4a69895229a41578d109ed33e442c08d3719b23da260ac897094230527b4cc89199a307471c84791ea640747b48ffc9c2313d41198e1094bb3a4c63a8b6ea15b3e442c08d3719e5305660a8635107a42b2765cb23183a305431a86851d9541a68348b49201141a66c28a4520d2303c52e8aed1f722bac5178b85195e)) (q (ReplayFast.packedGroup 5 0x2ac67518ab11566292c7c88f2b218639b46f6907b191e2a9c42089f51462413c35a8b5d1a7e34a44ee843921e604246978ce71f0a443c7f48bb317622f244d381b918e2316c5068e949f233e442c08cf3182e3a8c52589fd21e20854511897b1f2216045528d3719b236c4644904b14963a8c60b9009165a43c410a8ae919ae29cc5a483fd186a2a1c6098c311db5412e8258cb3180e058463b8c3519ce3d4c7498d531ff933ce69b8cf29db71f7476d50f192f63e442c08d3719b236c48788a4b13fa40245968f910b0234dc6d88a3119b2304444b901f14963a8c66b8a7316920b145da501fa09632cc0b0901f1f96292c7c88581209632cc0b0889718222cb4518884115ba2efc3e781551692346c5f88f6c9f973f2c6e890730f9e346c7b68b6d17e205525b6ca4b16da2c9c50950739d46292c3298be312f641cc7288c2f1dda325467386351691407e7518be3125e407c6474e6d93fa3e4473689c89a53292c6948a7b1f2239b269fcab11a7e328c2c08da11d19323e7518be3191d29ce5398a4a95bb3a8c525884114622f8c7c8858115ba2ef46599073185e29cc5d74add94962b7471450f193fa292c7c885811b4243c47708ffd21ea3742878ca4b13fa29c48784a4b9d46292c667904f1da6322c00689b515aa18ac5f18aa51f360eec8618c4f15d62e148628a291b0a0bc45bc8b1719cd313e6278aaf1d19313e5598ea31562333c8278ad517c6322c3158aa51f361d546278b87185a2d745258b6913ba3f1c7518ccf209e322c56a862b170e405c6854fc79f8e37a40bc9097206235fc7c08bb3176222e44d38e9495ab2b545578e8c95ab2b548618ccf149637a45c6907a95ab2acc4fe8ea31562333c6458b5d209e292c7c885811b423a3456a8d451d26405c6858c69170e309461780af0e4e353c51b8b68999f292c6679057181e25ec7518a4513d2405c5ab8da71a1631547938b2917ce23e413b8ccd1ece437282bcce720ae27a2607c97b1d46303c4f4901716ae342c60f8c5518f9361662c8d84983f369c6c24c7d91f22f9c13b8555183e31f2645cea319164202525cea315662ac45258f9119362b346738ccf12f629147888f2f18b240248178d2b1d3a305c7518c0b15ce2fa45528b2315863e940068b4714253a766448ccc9e233e442c08d3719e5326e64d8aa71e223a747958d7d143a3a8c60b8aa515ce2fac7538b191d5140be7518b49189e23e46858441066a40ba566cf910b02291469b8ccf19e62b346448ccc959b3a8c60b8aa517d22b9c5918029159a1adc7d68ed693fb27f47514ab195623a8a60bcc171d452ace5598ea3a1863a8c6d38c211efe) (ReplayFast.packedGroup 1 0xbc51d4629447518a3514952f167518bc514953a8e5258ea31f223b4c4da90c3154e413c5528e6d1bda41ec5f18ab115d20b043e090c51f35))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040040000000000010480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040040000000000010480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  exact peel_all [8,34,58,66,77,103,106,112,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b56,b81,b87,b93,b102,b120,b121]) rfl
