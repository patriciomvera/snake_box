import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 119310501748873)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 87421711769627)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4260199)) (leaf 4358509)) (.fork (leaf 4325697) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 26)) (leaf 53332690001951)) (.fork (leaf 647) (leaf 53746059))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 62125695688749)) (leaf 846815668756404478836625424406)) (.fork (leaf 130) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 123709085573325)) (leaf 4407703)) (.fork (.fork (leaf 4473317) (leaf 140204577906811)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292893) (leaf 85221748859011)) (leaf 990414901474535384244131266576)) (.fork (leaf 931005867408065628105368862776) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 69827243663455)) (leaf 4342049)) (.fork (leaf 66526426865689) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4571561) (leaf 464584073995)) (leaf 58384669)) (.fork (leaf 100615985488007) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1158785629216065251710269030484)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 120407060602907) (leaf 106115288703129)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 455724622579) (leaf 16084304263614980227)) (leaf 48933703852103)) (.fork (leaf 121509793800269) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 131403384938543)) (leaf 87420906365063)) (.fork (leaf 1049843277800734667185862017064) (leaf 4342097))) (.fork (.fork (.fork (leaf 43756789853) (leaf 118211393151111)) (leaf 67626341195803)) (.fork (leaf 1163737994057491022556762914902) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 39058595863)) (leaf 4587977)) (.fork (leaf 1010214688548219814063071363096) (leaf 4342113))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1049843277800703140339202981928)) (leaf 18144022437905)) (.fork (leaf 101716972740661) (leaf 4456937)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 107212249784323)) (leaf 58384685)) (.fork (leaf 641) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 110512261243017)) (leaf 4391281)) (.fork (leaf 132507057627309) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292929)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 67626206978075) (leaf 931005867666333557036501762104)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 54139323) (leaf 53221707)) (leaf 931005867666333555936184696888)) (.fork (leaf 4424133) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 40266702889)) (leaf 4309253)) (.fork (leaf 140203907735727) (leaf 4473289))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4366867)) (leaf 123710025162911)) (.fork (leaf 4276533) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 132506789388489)) (leaf 4506061)) (.fork (leaf 53330676293661) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4358521) (leaf 4522395)) (leaf 4596271)) (.fork (leaf 458543538941) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1138976170440675999679115264076)) (leaf 120407194820635)) (.fork (leaf 443643552467) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4342109) (leaf 836910939368709853920291733522)) (leaf 56630151028807)) (.fork (leaf 1228113899115955198964373258352) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 53385567)) (leaf 70926621122649)) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 585)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 96211495673871)) (leaf 134705544077493)) (.fork (leaf 76425118900227) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 35738356146207)) (leaf 4587989)) (.fork (leaf 99516339658901) (leaf 42414448713))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 57629541)) (leaf 125909315919971)) (.fork (leaf 665) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 881482221023039860632889884708)) (leaf 128104447402121)) (.fork (leaf 100617059377319) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4243781)) (leaf 119309428007063)) (.fork (leaf 46734143692805) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 46574649350)) (leaf 629)) (.fork (leaf 4522497) (leaf 39192829977))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 141303419248833)) (leaf 4506089)) (.fork (leaf 732911281978543928618877485064) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4407683)) (leaf 55401045)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 1188490447982663666200514658400)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 460020114175) (leaf 625)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 58384693) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 124807791796355)) (leaf 35736342749201)) (.fork (leaf 575) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 812149115899509319876720754696)) (leaf 455590388467)) (.fork (leaf 55530505150469) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 48934106603545)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 623) (leaf 58384767)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4563499) (leaf 99509359386645)) (leaf 250)) (.fork (leaf 53332287348809) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 55630449)) (leaf 136904298930377)) (.fork (leaf 1208302022488926717672722595944) (leaf 4227345))) (.fork (.fork (.fork (leaf 49796268086) (leaf 125909316690019)) (leaf 4268551)) (.fork (leaf 123710025162959) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4211039)) (leaf 5014110)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53975463)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 673482905652448238364382052364)) (leaf 4456927)) (.fork (leaf 4210951) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 57730333745221)) (leaf 53331750412361)) (.fork (leaf 70926889607261) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53762445)) (leaf 4227357)) (.fork (leaf 136905372803273) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 51132727140421)) (leaf 54876693)) (.fork (leaf 70927023349823) (leaf 475322802985))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 97318389293101)) (leaf 1163737994057491022557568221270)) (.fork (leaf 56908557) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1218209169838954549289179250796)) (leaf 51944013910)) (.fork (leaf 69827109511271) (leaf 442032743119))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4292941)) (leaf 35737416605713)) (.fork (leaf 80814775779332) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 137997233135739)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332287348761)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4538837) (leaf 62126769446957)) (leaf 66526426882133)) (.fork (leaf 95117218521101) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 911196409186092210183895384112)) (leaf 128106595147973)) (.fork (leaf 48051224604) (leaf 4358465))) (.fork (.fork (.fork (leaf 4374809) (leaf 124806046703747)) (leaf 52232238784583)) (.fork (leaf 37934560485379) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 95118293082253)) (leaf 68725718556749)) (.fork (leaf 4210971) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 133606435217507)) (leaf 103915996749877)) (.fork (leaf 4211023) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 97318390276241)) (leaf 4588001)) (.fork (leaf 96214716899371) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 62129454243913)) (leaf 1178595087991454503742496538716)) (.fork (leaf 123709622493385) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 138004750229731)) (leaf 4301323)) (.fork (.fork (leaf 4276503) (leaf 56924943)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 48933166964805)) (leaf 30238650343447)) (.fork (leaf 4538777) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 57990033)) (leaf 53332690018385)) (.fork (leaf 911196409186092210184164016208) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 450892194535) (leaf 4465183)) (leaf 54680061)) (.fork (leaf 4424149) (leaf 30239992635415))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 51133264076869)) (leaf 124808194449539)) (.fork (leaf 4391295) (leaf 4211015))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 121510330736797)) (leaf 671)) (.fork (leaf 64327403610181) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 72019286745091)) (leaf 53330676293649)) (.fork (leaf 4456905) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4587973) (leaf 51129505521691)) (leaf 5218911)) (.fork (leaf 72019286728707) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 132504104607917)) (leaf 4309317)) (.fork (.fork (leaf 42682916941) (leaf 4260113)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 454113813233)) (leaf 4473241)) (.fork (leaf 4358441) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4358523)) (leaf 965653078595662189055595044870)) (.fork (leaf 4587981) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456857) (leaf 86322064891931)) (leaf 118211393167559)) (.fork (leaf 140204713140347) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53331750363153)) (leaf 4456887)) (.fork (.fork (leaf 42334217707533) (leaf 4555257)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 827006209981051255601953849414)) (leaf 4456953)) (.fork (leaf 100617059360903) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 807196750615330164414538596358)) (leaf 4530727)) (.fork (leaf 4407767) (leaf 4571545))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 47380054034)) (leaf 97318390243373)) (.fork (leaf 635) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 56629748359175)) (leaf 139100905971885)) (.fork (.fork (leaf 4374801) (leaf 657)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4424089)) (leaf 101717107974313)) (.fork (leaf 1228113899115946189564484649072) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1163730740281207899548793618518)) (leaf 1143928535060736335292688089166)) (.fork (leaf 44) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 643)) (leaf 136903762026697)) (.fork (leaf 85214231748619) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 708149458509379421723259224078)) (leaf 464718308107)) (.fork (leaf 673482905652448238364382035976) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 72018481422339)) (leaf 96218475782191)) (.fork (leaf 4210975) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 61029808201775)) (leaf 121510330736837)) (.fork (leaf 122609976598687) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 713101823203226734181224775704)) (leaf 57269049)) (.fork (leaf 56531679) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4309289)) (leaf 434515632827)) (.fork (.fork (leaf 123709622493337) (leaf 7129)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4506029) (leaf 822053844696854088489839919116)) (leaf 58383297)) (.fork (leaf 52212482138) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 52642485)) (leaf 66526426865737)) (.fork (leaf 464852542219) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 443777786579)) (leaf 53582199)) (.fork (leaf 4342047) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 101717107974297)) (leaf 138005018599603)) (.fork (leaf 62125695672361) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 1109271653573455062323789299776)) (leaf 4571537)) (.fork (leaf 112711552868493) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 61029271347279)) (leaf 46843117578)) (.fork (leaf 58022805) (leaf 478410187567))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 130304812884013)) (leaf 24740957888517)) (.fork (leaf 4342105) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 55] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 648721082183211673325238550535)) (leaf 99517413531813)) (.fork (.fork (leaf 130303739125805) (leaf 109410601984131)) (leaf 172))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4342041)) (leaf 4596271)) (.fork (leaf 4260169) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 443375084243)) (leaf 693292364427837485998026178568)) (.fork (leaf 53008689) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4588033)) (leaf 792339655980340863884071403552)) (.fork (leaf 56628003266567) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 990405230067978467210733617168)) (leaf 98)) (.fork (leaf 4334095) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440501)) (leaf 136901614280857)) (.fork (leaf 55073325) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4227369)) (leaf 110512261111943)) (.fork (leaf 136904298930329) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 4440533) (leaf 119311441666201)) (leaf 673482905652448238364382052360)) (.fork (leaf 831958574674898568059919368208) (leaf 1005271996146404661023355322390))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 56695539)) (leaf 4522421)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 732911281978543932467369508872)) (leaf 55827081))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1178586625400023222798062420060)) (leaf 445254361817)) (.fork (leaf 1158785629363652716749034520660) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 50064736314)) (leaf 4522397)) (.fork (leaf 4530727) (leaf 4440451))) (.fork (.fork (.fork (leaf 54352341) (leaf 1010224360840251973481320742936)) (leaf 1084509830362490931463398277174)) (.fork (leaf 101716973494325) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 85214097530899)) (leaf 53778831)) (.fork (leaf 92918464454791) (leaf 53002939))) (.fork (.fork (.fork (leaf 4260137) (leaf 34636696870927)) (leaf 139105067163771)) (.fork (leaf 85214097530891) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 66524279136309)) (leaf 4325661)) (.fork (leaf 45636067449) (leaf 54483429))) (.fork (.fork (.fork (leaf 4538769) (leaf 132506252353737)) (leaf 1119161876109595754168954421316)) (.fork (leaf 68727329169461) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4440541)) (leaf 54303183)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 103916265447477)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 53598585) (leaf 445120127705)) (leaf 53942691)) (.fork (leaf 141303956250817) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56154801)) (leaf 4555181)) (.fork (leaf 61029808365639) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4571523) (leaf 69827109511223)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 47830836387863)) (leaf 48934106603603)) (.fork (leaf 444985893593) (leaf 105015240155183))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 48934106112023)) (leaf 85218258313243)) (.fork (leaf 4424129) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 14844950634499)) (leaf 87421443301511)) (.fork (leaf 132503030833297) (leaf 57826173))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 4309255)) (leaf 4243821)) (.fork (leaf 4424161) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 72019286777859)) (leaf 35737416605737)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 85218258296859)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 128107668906181)) (leaf 70927023743073)) (.fork (leaf 110511187435657) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 57072417)) (leaf 56171187)) (.fork (leaf 137997233119323) (leaf 4374825))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4211031)) (leaf 470758843163)) (.fork (leaf 48934106505241) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 62129856716879)) (leaf 4497955)) (.fork (leaf 812149115309177476872504115208) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 55040553)) (leaf 123709890928845)) (.fork (leaf 861672762837928402911926845516) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 1267728283084220674327277469824)) (leaf 114912724066449)) (.fork (leaf 1005271995260933923337441165334) (leaf 55990941))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 633)) (leaf 435857973953)) (.fork (leaf 1129071441495703231432567619656) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 673482904471784551806394269704)) (leaf 62129453998121)) (.fork (.fork (leaf 51407077454) (leaf 4489665)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4571575)) (leaf 42336097181701)) (.fork (leaf 105015642808479) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1257824460501553204927940493436)) (leaf 35737953542169)) (.fork (leaf 57105189) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4506057)) (leaf 4301323)) (.fork (leaf 66527500755017) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1049828770395719859609753681960)) (leaf 98416693764227)) (.fork (leaf 457201197817) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4325659) (leaf 35736342732825)) (leaf 74225826193411)) (.fork (leaf 4424105) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4358445)) (leaf 851768033450251791294591041608)) (.fork (leaf 464449839883) (leaf 4243813))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 62129856897071)) (leaf 4506063)) (.fork (leaf 940910596906454227163330347068) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4555249)) (leaf 56631493189671)) (.fork (.fork (leaf 53332690051161) (leaf 56515293)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 43435608825863)) (leaf 138004616012003)) (.fork (leaf 129207986053219) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 841863304062557166928214507588)) (leaf 40669405231)) (.fork (leaf 55528894341157) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4588009) (leaf 4473303)) (leaf 4473301)) (.fork (leaf 4555177) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 931005867666333557035696324664)) (leaf 457066963705)) (.fork (.fork (leaf 453979579121) (leaf 841863304062557166928214392852)) (leaf 4424117))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 30239724216359)) (leaf 55056939)) (.fork (leaf 62127843385361) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53286355050)) (leaf 1138976170883411369896697167948)) (.fork (leaf 35737416622125) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 29139004465157)) (leaf 72018749874179)) (.fork (leaf 455456154355) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4358503)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 56548065) (leaf 871577492225609516479219892256)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4555241)) (leaf 55958169)) (.fork (leaf 68727597867061) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 66526963769429)) (leaf 443509318355)) (.fork (leaf 58384725) (leaf 58384695))) (.fork (.fork (.fork (leaf 4407775) (leaf 119311441272983)) (leaf 4358451)) (.fork (leaf 70926889525345) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 762606125262424593148619816980)) (leaf 1015176725534081272640691126410)) (.fork (leaf 461496689413) (leaf 681))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58384737)) (leaf 911196409186092209084383756336)) (.fork (leaf 83022322917507) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4243741)) (leaf 1158785629363639204299945443412)) (.fork (leaf 31339638497305) (leaf 44025258081))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 437468783299)) (leaf 122606218076311)) (.fork (leaf 86322065793051) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 54712833)) (leaf 139103053652125)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 127005338427527)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53328528744465)) (leaf 62128917192777)) (.fork (leaf 4391271) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 109411541508227)) (leaf 105015105675311)) (.fork (leaf 4440475) (leaf 56711925))) (.fork (.fork (.fork (leaf 476933612333) (leaf 46173003905)) (leaf 970605442699177659059233914888)) (.fork (leaf 138003407855771) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 55974555)) (leaf 66528440279095)) (.fork (leaf 851768033450251791294590943256) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 58384681) (leaf 56875785)) (leaf 61029942616163)) (.fork (leaf 655) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4243829)) (leaf 45631544647683)) (.fork (leaf 44535523123217) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 40132468775) (leaf 58384705)) (leaf 55433817)) (.fork (leaf 106114751783085) (leaf 119311039013063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1025081454921766890906921844766)) (leaf 53331750395977)) (.fork (.fork (leaf 58384665) (leaf 138003542139035)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4506097) (leaf 70927023808609)) (leaf 99513654485013)) (.fork (leaf 18143888236565) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 123710025179345)) (leaf 69827243532351)) (.fork (leaf 1079557465668652625655670014100) (leaf 4325687))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 53332555702301)) (leaf 46440415236)) (.fork (leaf 35738356211759) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 133605898084451)) (leaf 58384717)) (.fork (leaf 58203051) (leaf 4235779))) (.fork (.fork (.fork (leaf 57285435) (leaf 117110136348821)) (leaf 56138415)) (.fork (leaf 133605897822307) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 4538849)) (leaf 4210999)) (.fork (leaf 99509359501333) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 99517815234611)) (leaf 56351433)) (.fork (leaf 114912858284177) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4342045)) (leaf 24740152582149)) (.fork (.fork (leaf 53565813) (leaf 54499815)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 673) (leaf 767577834835439091427274276902)) (leaf 1188499817268446144018875940960)) (.fork (leaf 130303739076653) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 65427989127267)) (leaf 911196408632676376074215096368)) (.fork (leaf 99509896388629) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1208304440598833875863278780520)) (leaf 25839664226311)) (.fork (leaf 4506001) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70927023743041)) (leaf 4505993)) (.fork (leaf 1178595087991454503741959667804) (leaf 4473223))) (.fork (.fork (.fork (leaf 54696447) (leaf 4563499)) (leaf 841863303177095435342177665044)) (.fork (leaf 70927023611969) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1084509830141125496230477217846)) (leaf 955748349207967563039883952259)) (.fork (leaf 56187573) (leaf 133))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 54843921)) (leaf 4325655)) (.fork (leaf 437603017411) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 42280214599)) (leaf 96217938911367)) (.fork (.fork (leaf 54663675) (leaf 30239724199943)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 2163392811492445440261135065858036871672676356)) (leaf 111610833232003)) (.fork (leaf 4506031) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 136904835670185)) (leaf 58006419)) (.fork (leaf 117111747322053) (leaf 4440517))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 4440525)) (leaf 1129071441495734758279361364040)) (.fork (leaf 101715094462601) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 466060649233)) (leaf 132505178546321)) (.fork (leaf 113811198697607) (leaf 4243715))) (.fork (.fork (.fork (leaf 435992208065) (leaf 68727732084829)) (leaf 70926889394241)) (.fork (leaf 30238247673863) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 87421577420827)) (leaf 47833655336967)) (.fork (leaf 4588017) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 44964896879) (leaf 1228113899115955198962762645616)) (leaf 119311441764553)) (.fork (leaf 792339658304644129070137081888) (leaf 96210421899279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 58384687)) (leaf 66526426767385)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 70926889590881)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4292891)) (leaf 96214716899343)) (.fork (leaf 631) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 4440477)) (leaf 119307280490633)) (.fork (leaf 990414902064898750246514917392) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4268551)) (leaf 4456945)) (.fork (leaf 105015105871919) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 441898509007)) (leaf 99509627953173)) (.fork (leaf 4227437) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 51809779796) (leaf 990414902064898750246649167888)) (leaf 599)) (.fork (leaf 99517816021045) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 67626072694811)) (leaf 4276521)) (.fork (leaf 127007083520135) (leaf 4407751))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 118207768879239)) (leaf 110510650499207)) (.fork (leaf 80823433846787) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 4522393)) (leaf 4227353)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 47832447000599)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 44535522664463)) (leaf 1109271653573455062324326301760)) (.fork (leaf 53331750035473) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 76424849481731)) (leaf 639)) (.fork (leaf 4571549) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4424185) (leaf 18144022454287)) (leaf 732911280207620468745741565960)) (.fork (leaf 4538821) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473337)) (leaf 57731273482279)) (.fork (leaf 4276505) (leaf 55777923))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 53025075)) (leaf 54122937)) (.fork (leaf 4497955) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 103915728511021)) (leaf 122608365592731)) (.fork (leaf 120406926319643) (leaf 4456897))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 1129071441495734758279226654792)) (leaf 54335955)) (.fork (leaf 52232775721031) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 123709622395033)) (leaf 4424085)) (.fork (.fork (leaf 31339772813353) (leaf 1105924)) (leaf 4325657))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 42334217674757)) (leaf 140200686117039)) (.fork (leaf 123709085556881) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 688339999733990172990103502854)) (leaf 52822711)) (.fork (leaf 57662313) (leaf 4555265))) (.fork (.fork (.fork (leaf 56367819) (leaf 128107668906183)) (leaf 57731273269289)) (.fork (leaf 4555201) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 478275953455)) (leaf 645)) (.fork (.fork (leaf 4571573) (leaf 4473257)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4227393) (leaf 577)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58399683) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 118209782145159)) (leaf 106114751766673)) (.fork (leaf 68727060930605) (leaf 56498907))) (.fork (.fork (.fork (leaf 4571585) (leaf 4374849)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 100615985504407)) (leaf 124801482793059)) (.fork (.fork (leaf 7194383321030331514884) (leaf 33538661785629)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 42817151055) (leaf 461630923525)) (leaf 653)) (.fork (leaf 4407711) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 70926621089889)) (leaf 70926621139049)) (.fork (leaf 95115071037453) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 53926305) (leaf 66524279119897)) (leaf 89620063739907)) (.fork (leaf 48933703852101) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4506059)) (leaf 46732801122309)) (.fork (leaf 106115691372719) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 138005018534011)) (leaf 53332287332425)) (.fork (leaf 59928820162629) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4211019)) (leaf 4309351)) (.fork (leaf 128106594902153) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 66528305913909)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4309265) (leaf 846815668756404478836625522758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 132506252353741)) (leaf 35736342732817)) (.fork (.fork (leaf 107211712913411) (leaf 105015105872015)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 21442020302851)) (leaf 105015105904687)) (.fork (leaf 118208171548823) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 35736342749209)) (leaf 70926620958785)) (.fork (leaf 99515801968661) (leaf 47245819920))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53331750412305)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1223161534459014884902752075886) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 43891023967)) (leaf 57645927)) (.fork (leaf 123709622509781) (leaf 4456919))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 46734412161093)) (leaf 452368769771)) (.fork (leaf 53959077) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4489713)) (leaf 4260161)) (.fork (leaf 4235779) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4407791) (leaf 1158785629363652716749034913876)) (leaf 41877512257)) (.fork (leaf 4243763) (leaf 1208304440340565946931072008296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 141303956250849)) (leaf 58186665)) (.fork (.fork (leaf 4292909) (leaf 62129722695761)) (leaf 4325717))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 15971647750865510403)) (leaf 56892171)) (.fork (leaf 138004481728715) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1143928535577249675704961974350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 53330676293663) (leaf 53401953))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 99509896421429)) (leaf 4522465)) (.fork (leaf 1059748007188411278803332268172) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 451026428647)) (leaf 140204578857083)) (.fork (leaf 141304358985951) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 5021876)) (leaf 871577492225609516479488393296)) (.fork (leaf 935920755438411884356153589818) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 123709085556937)) (leaf 436126442177)) (.fork (leaf 4432411) (leaf 4587979))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 89619258433539)) (leaf 106115691372703)) (.fork (leaf 58384647) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 29139004497941)) (leaf 615)) (.fork (.fork (leaf 132503030849709) (leaf 123709085573321)) (leaf 4555191))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 92919001325703)) (leaf 114912858317001)) (.fork (leaf 70927023825015) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 85222151577731)) (leaf 57088803)) (.fork (leaf 1134023806189555049689116655690) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 106115557138605)) (leaf 31339772813337)) (.fork (leaf 4325725) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 16084238292916330507)) (leaf 29140078370853)) (.fork (leaf 53205321) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4407755)) (leaf 95115071070253)) (.fork (leaf 16079734143533146123) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 438945358537)) (leaf 4440557)) (.fork (leaf 69823216672815) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 137997098901595)) (leaf 4211047)) (.fork (leaf 4342093) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 92919001391241)) (leaf 4407759)) (.fork (.fork (leaf 123709085573265) (leaf 4243805)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4325665) (leaf 53331750395921)) (leaf 56628003282983)) (.fork (leaf 123709622509721) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 45099130993)) (leaf 846815667870933741150711365654)) (.fork (leaf 50601672770) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4440523) (leaf 138005287166179)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1109252612881106658073752371264)) (leaf 1247920940039705215139034103928)) (.fork (leaf 44535388905489) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 65427854876743)) (leaf 132506789159081)) (.fork (leaf 48856629288) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 127008827564131)) (leaf 866625127531766708720460546126)) (.fork (leaf 53332555767837) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4276569)) (leaf 812149115899509319876720771140)) (.fork (leaf 54532587) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 95118829920301)) (leaf 68726792233005)) (.fork (.fork (leaf 130307497500845) (leaf 458677773053)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4292973)) (leaf 85214231765019)) (.fork (leaf 437334549187) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4243717)) (leaf 45501833335)) (.fork (leaf 1247920940039705221736103870584) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 693292363247137775041065943048)) (leaf 106114751766697)) (.fork (leaf 4432411) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 57809787)) (leaf 52229017165851)) (.fork (leaf 4473321) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55450203) (leaf 1247920940039705221737177874552)) (leaf 91819355463811)) (.fork (leaf 583) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 119311307448473)) (leaf 4260177)) (.fork (leaf 25840603750407) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4358455)) (leaf 35736342700049)) (.fork (leaf 69826572574767) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1188499817268455151218130681952)) (leaf 54494462076)) (.fork (.fork (leaf 47834058006599) (leaf 4456849)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 649)) (leaf 129207851311203)) (.fork (leaf 132505178595533) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4522453)) (leaf 439079592649)) (.fork (leaf 4374789) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 122) (leaf 120406926254107)) (leaf 831958574674898568059919368264)) (.fork (leaf 52883652708) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 58384753)) (leaf 55253571)) (.fork (leaf 4522423) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4309357) (leaf 53332287234073)) (leaf 4440493)) (.fork (leaf 58384761) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4342039)) (leaf 123709622509769)) (.fork (leaf 29138736029701) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 55614063) (leaf 4309321)) (leaf 62128917192781)) (.fork (leaf 4210967) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f8a61acbe513e62f8a619cbe505060a92618cbe50f0e0a9254fca9f17c930be5f2829717c530b62338be49857031c5f24c2993862f92613c69517c9309617f8be49847203c5f24c218d96076a60fc9a50cfa034a60ec67b0a4615cc3b28263115a056c42988df088601da5f8cbf10259306e3fb82ae9833003c60bc37b0a0930263e88be515862afc5f34c0786ae2c6c58b8b11180e1e144e2859514aa2fdc35b8c0909a930565fd8bf50a5a216c4d480bb0b2a278c5f04ba3974617946084c138bca2e94608c7c7181f2b341df4c0d9352302e2ca89e29813244420a4c0797ea0d5c05d87850dd2165431589e3169a30161278c009807251c310829a980325ec6008a4b149a23c426a8085090d30065eb889501da1efc04288f114a213525f4cbd9142a09cc0c986d517bd2ffe5fd8bf517fe14b44d4859510b602ec5f089e3049e02145f484d514ea2d1c14c4be98d0214b44d485950176216c5f44bff97ea2fec42d852d017629e453f8bfd85322d0c3154bfb8d022fd61058bf99062093c4bd8bf717f229345288bf497f32fe415a874d10620c7c12789c5010a2c4c26a4bf981da121c44a8bd7149623c45858b0d09aa2714326831f0e992fde5278a5317eb281c5eb88f117e71efc44a4bf1889a0d5c0888769141616e4066895d01c622325f7c44d169e2d24514802f0c2e2fb63158a7505312fae20a84d497d318ac5f08b4d13c61354127808497cf09440314be392ee2f8a5f2c64717c71d9c2144be197c229d453e8299168a27125f0c62b16862d2c14c8a7713892f7e5e48bcd17bb10fc576877897b72ea44614bd9942a0d1a5ebc6cb0b652f5613b854897a700dc2a44bd18a92259c0df4bcf8a921eb40df4bcd8a9211dc0df4bcb8a9215340df4bc98a9207140df4bc78a920e140df4bc58a9211543d44bc38a9202fc3d44bc18a9226bc3d44bbf8a921a0c3d44bbd8b5a18d25ddc21f0c692ee61f08634976f1ea43618548976b1ea419b854897671ea441c854897631ea42818548975f1ea41b98474975b1ea4439847497571ea429f847497531ea44ac8474974f1ea43cf8474974b1ea4065847497471ea44e4847497431ea434d8474973f1ea41818474973b15240ea80d8973715241c980d89733152400a80d8972f152451980d8972b1ea423c838097271ea406d838097231ea44448380971f263c31a4b8d85da18d25c5c8050c692e262638634970f04dc31a4b8591b218d25c1c59f0c692e06107863496ff1c6431a4b7d87a618d25bdc0510c692de61db863496ef18d401a82a496eb18d44ea82a496e718d435282a496e318d418582a496df18d440f82a496db18d40aa82a496d718d447d82a496d318d42e282a496cf18d411a82a496cb18d439782a496c70e0405187a896c30e044cc87a896bf0e0433387a896bb13ec06c4b5b82e203625acc5e301b12d5e00d80d896ab118c06c4b5381b226fc4404b5181b20bec4404b4f81b213444404b4d81b223ac4404b4b81b216bc4404b4981b208844404b4781b20f8c4404b4581b2016c4404b4381b228044404b4181b21ecc1c04b3f81b211f41c04b3d81b203841c04b3b81b2223c1c04b398dce18d259bc3550c692cd642c863496670e0429580d896630e040d280d8965f0e044a080d8965b0e0430a80d8965703ac1c04b2991260e02593c55f07012c9600b8380964728d41c04b218dea0e0258fc36307012c761c0813f00012c6e1c088e100012c661c085a700012c5e1c0821700012c561c0871f00012c4e1c083db00012c461c0805500012c3e1c089f700012c361c086bf00012c2e1c0833100012c2625981be960f23040df4b0583ee06fa581c6a9037d2c0618781be95ff01cc0df4afd92d606fa57dc2a9037d2be63d781be95ef06fc520854895eb06fc382854895e70ddc0df4af1837e0a742a44aef837e273c2a44aed837e20642a44aeb883e0a92574c65b05492b9e16382a495cb1f541524ae3880611d2570c96f08e92b7e156847495bb11ec23a4adb81ba11d256cc88b08e92b5e2a9847495ab06cc23a4ad38c5211d2568c47511de1ea2567c4750b621ea2566c475084e1ea2565c1bf02722202564c1bf11b62202563c1bf0b422202562c1bf04222202561ca2705492b060bc82a4957f24641524abd8bd20a9255dc25505492ae63ab82a4956f10741524ab593020a92559c65505492ac616182a4955f1f3c1524aad854a01c431a4aab854a25a431a4aa98c720a92553c2a5054e18d2552c2a50a9e18d2551c2a50e0618d2550c2a5019e18d254fc44f05492a764a6888095371e5c4404a9988be220254bc0c311012a564dd888095271a3c4404a9193f22202547c6c111012a361998880951722043ad80d89513220404880d8950f22044c280d8950b19644404a839102041406c4a81910215b406c4a7f91020e9406c4a7d9102008406c4a7b9102287406c4a7991020d3406c4a779102213406c4a759102147c06c4a739102134c0004a71910223b40004a6f854a0c6431a4a6d82c20a92535c907054929a62ea82a494cf09141524a658e820a92531c40b0549298648b800094bf1d540004a5d8732000252dc00111760e0252cc0010afa0e0252bc1f100012956000881d0701294e00088f90701294600085c30701293e00083f907012936000806d0701292e00089650701) (q (ReplayFast.packedGroup 6 0x31b43008bf697c711a45f1836e9b7332f46dc4dc7873e02ca6e2cc7311be197a6e1cc6914852f7625584370c06211c5ee4dc1999208726dfc807131936f63b281089b770b5c0048af29b6f2e3c6db4bb397662edc2f34db9904e1fea6dbccc110dd35465ef84570b3a3542607cba519e6303a6daccd1148536ce29a81c69b6317cc3ec823c9b0336044614daf93e2142a68ecd1d0c4d36b644687b50a852f66056843f17b219a26d5c743191d36a6423843697bf145437684ab086e180c4238bde9b4f36142f2848f06d211945e88314980f143c6b5c4c316ee04c26abc5571aad35560dc8d5497d32fa430e4c1584da30526bdcd7b052933ce67986509b27364c45c4d2783fe174c23f83750f42204c1f7850d1a4e35ac168873f0b2a16241578d1717f6301a6cbcd9713f5369600184c50e11368e1578da18b121cfa6cfcbbf17860c326cec37b0b05366e41d8d99898a000a6cbc4611a9e25826cac8530885364e3bc88470ee136460a483829a4f349c60a4d8f890617e41024d8d86f61a426c5c37b130536165e48d851aa12f6e5ed8bc91b0b16746c2843e9b131e343f94d2985a21ba26bac6dd1ae934c660a8d3117f234a43ce4d87851a26f26c2c60308ae12ac3764d838e2e1d4a6c0c4570b393496692895c994b329445e4d2997ee34a41b74bf798f22fda6bfc39f058935f6168814b00ce17ea5f1c14b00ce24b25f2ccbd17c92c264e08a02960b2c145848be588221d1c5f2813b17c535ee51c82bd19e705cc679828717d300cc5f482d49ae302c44298d71115935e636e877c9ad335a42fd4d778be61272608cc1110d600f26bac27d00ed35ce4a588029ae317cc493849d02b61b746b6827d055601da6b7c5350d8935b64eb8c8d0d4d35ae4d4852d094624b46b4c067111a052c3da854308d1359e234814b00cd35961cf81749a4f349c1364d6381f2254a6b0c95d1abf1da406685b9141535763e3853699e704d46794d5b97660e5a6accce10915355e3178d55939608ac366842d1829354e50388f09aa32ea44614d4f8a6a07026a6cc311976315456eca0d15ba16ea6a5ccbb0a5e31542dd4d49998e14f42e8875e9a770ef469d4d4786f6235a6a2c4c50265346659b8d18968331e40de4b3f96762cfc5a08c8f10421d0c0a481189a87099c6a0c88d03921ed443b4d359a6a292c478848717fe128c3b48a0b0b7203344ae80e3111934fe57a83fc9a7b226455282b89a770dfc06b806915c2024a69cc54716420a8269bc189152a099269acbd7112a03b45ff84a30ed2282c2dc80cd12ba038c4464d3397f62712698c9a90a5a128c697c769111a282c07185b912ba0332684ccc1171e28fc1c589b9051a15fc0058d089a5b2c2c26a4d2b8b2a1e1414c4d2984da349e50585b9019a2574692c0e3111933fe67f8a469a47334415588df18e6055a690c3831a2a06da68fc0b3073e0df268ec387029223ca5fbcc9d10f92fae52a8beb17ed2f861ab86b7079616544d487850dd22f82687ccc116fe343a68dc60110f9346634f81b69a2f2c4458b8c009a2b252c0e64d1386f6291a688c7e91355343e0c5886e9a1b076444d89b90e52142a685c39f085d3426437851716f1341e4a583869a0b14d42aa4d038fd207d2680c69119ff0dec0074cfd871613140054cfb948e0dec51e4c0796362c5c4e28a5514fa2fdc26a8c07082a2f8448886e919f21ada606ca7514ee18ac4e286e9181933e64d4859499ef04441ab8bf50f0a14b43748595094618ac0da8a7d161e27146008bfb93c6093a60ac57b182a22d40d38bfa982b30540da824f19eb2c3c58a8c00982317946084cf39752230a678cced0ef133be2558603087d33b650a86d497b32f640c94ceb90b62fea5fac0bb17e92fe64678bf899d31b2c4954ce7813e264a672c6630599338e3ed849e99c3042c4574cdf8af207aa66ec3b10051336e51286e299b30d4c42b4cd78a4e068266ac93f0c21334e140878099a3111c05b4ccf934a19f2666c2e10ff9332e25d812699930f140224cc793ba1ac2662c31b1055330e2788162998324242eb4cbf84921d1265ec40f010132ee07388909973156c0e94cb794621bc265ac35f10c132ce4a3862099630a243c84caf8a622f8a656c6cb0b9932ae365823a99531b2c39a4ca78d961002652cbe3084a18d2651cbe3013618d25c7cb8f17c532862ba8be2993f079c5f14c9d875a2f8a64dc02717c532665108be2992f1b7c5f14c9590aa2f8a649c52517c532460ce8be2991f0acc5f14c8d97c61edc5f24c8b97c603945f24c8997c615645f24c8797c6073c5f24c8597c60e345f24c8397c600445f24c8197c628b45f24c7f97c61bbc5f24c7d97c60d6c5f24c7b97c61dbc31a4c7997c610d431a4c778d9601f263ac97317c531ce31f8be298e30ac45f14c6f8d96164a636c6cb09960e02635c71317c931a61e68be498cf279c5f24c6586462f92631cbe500560a92561cac317c931865f286e50549317e4d38be498bb19fc5f24c5b85c62f9262cc7ff17c9315e25e8be498ab04a45f24c53919a2f92628c58f17c9313e1038be4989b0f1c5f24c4b97c61bcc5f24c4997c60d845f24c4790c62f92622cbe50a662f8a621cbe512922f8a620cbe505162f8a61fcbe50f262f8a61ecbe308b62f9261dcbe5136e2f8a61ccbe50d122f8a61bcbe505e6) (ReplayFast.packedGroup 6 0x3b2e66884e29d93328c0ec4ec799ca1e9a762ccd110413b0e66881569d8333441864ebf99b620fa75eccb708453aee65b80969d73336c2854eb799b6282275accd311493ace66983a09d63334c2b44eaf99a60402756ccd303bd3aae66383dc9d53331c4fd4ea7998e086a752ccc700ad3a8e65b865e9d43331c2d54a5994b2121274fcce514212b4656887369d3b32f40b24e9b99ca18c274ccce501a93a5e66d8a229d2b32dc08d4e9399b607a2748ccdb0aed3a3e66d83ae9d1b33440e14e8b99ca0d02744cce50da13a1e66380929d0b331c2104e83998e2622740ccc704b939fe67080f09cfb33842b14e7b99ce237273cccdb0dc139de65982649ceb331c2f74e73998e1d7a738cce10f8539be56788709cdb32cc4944e6b94b220d2734ca8910c9399e65985f49ccb32cc0c44af795ee1fb2731cccb0c35398666589449cbf332c3c54e5d98f601ea72dccc70e413966670804c9caf32cc0db4be198c22f8272acb9719ae24326e9ca8909da3264215818b1a3a20cc6e9836c99db2e3c6764e53973233643c14cf7998233da606cb891819394655c8adc9c5b2b0c7164e19997638626dbcc991b6d37866608de0960b32f45824d4d957235325fbccbb17ed367e6688d9e981333046044d6d99a235b26f8cce51be134fe65b8e2a98ef2cec63b4c2198623082631cc631a7d37fe6728dfe9c2b32dc70a4e4f99a2220c622854a9a7b338469e4d0f971e343a701caaf0a5e380a6f9cb851be5393664c8d1c9c7738ec1f44e4b99a22b145648371185a152a724cb8f193233b2723cce1064939160ad89271159381e26285fc9afb33444ab849514852f86660806304d216d25f7ccdd0fad345e65e87fa963b32f425b4d619ac21cfc44681ff0b12174c58e8d1717de1ed4127812d0a862f842348d7d0369346e63c8cbb049a346a5f7c88d17de1ed470387e09c8728f4720c37b0efd296e4588ab11bd534b627488ad0e4a1d926a9c70114a331b41cf88089c23193415a84871c2229445268d529c2334b47084ddb8f42204c1f78dda9aaf355c4464bfb86d211926b0c88d1ac230125ebc6c717ff026458dc5731af7148c6fdc67b1817302c2048dfa9747057c5e88ba31c1e35ea605c0410e7e0f0c6054d359a6a1cfc2c48b1b055d36866d08b0d17fd34d66d08b0d1a69368658c81b49817302c1574d179a2e0aba58bcb171b422f5a58bcb17055d2c5658a8b0b17ff38442518bfe97af2c545858d34962b2c540da4bf397e62f5a5fece3f17fa165271fce3f17f6296c5268e3c9c7f295471d89c49c7b281c6004b1d963a0aba605cb1d181538ee71d8e3d01b224841c04e3d9c7a220442780d89c7b000449b83809c7738ec71e80010c120e0271ec881069e036271dc0d903020e0271cccbd059e242a71bc60704ea205471acaaf19762a7c4a18c4f0b7538ce672829e97d7345c1278b1b162e1adc4f1891117d62712588cb111c222ffc58e84a303692f6e66e898a99db33043134c138fbe18046faccbb18f232cc6fa88749c2719041ba4aa5954e2a940a9806b18622b7461e8c209c1f2bc45778e0e99d7293c52686c905ae09645424bf597ea0a625f6ccb704c133de630810d156208a2698cce50a222b643684d2796220abc2c4873f196e2c3c0da8d271a62243c1b74c0582220d5c226812d16a6301458781b516a62d445a78b49094633dc6758bec980b2f846024c0f963a0abc607812115de2bc43be8e1318262f343bc8ced17b5384e70986dc9aab038c6aa4e3199ca311461e8a109c5f2cdc5dc8b8d0d3e06dc1928d73039938b654382189c571d8c642898c9c53278c2ee4e2793361cc45544e2580c20fa45038ce89c4723d426d82d708720964408822900c62a5c5478a849c4316f426d4e1f89b616f44084e1d901a280a70dc7651159386654f822c9c2f1b2c1044e15896a30f433a4df3997637ca5feca7914fe2ff40888769141616e4066895d01c622325d1c5e5091e0da40628223030e0b2c012860d11921fdc3be82af0dba2e8c709c49d0a6e17cc34983e49c2303b4243889511e2292c5eb4e0f9b0a38365e68cf0981f2c7460782af06d204843be86dd093a17cc1f2846517a20c52705c75107cd38262c482429c0f150c6b3cd670bf5381666389fb164616aa5fec35713521e143748bfc95bb32ec54f8adc9c0732ec54f81fb18ba08b2700cb8f198221ba605cb111a6a06d2606cb8f198225525f0cb5316a22d3c5a4835717c23034488829917d61e1460589c49bff01a461f88429bfb32cc09187c1107935860718d609bf7355c4464df9898a0e2a6fbca650c9e20f26faccff10f937ce4178bf697cf2b0c6608ab118b2125c5f34df188de321c4af4deb998231846f54def8fde18ec08d4ded99c22ee4148808d13d537ae44b8c570b6937a663c887d19fe300a68ac3871a2a300a6f3ccb31566162c0c44de5920a1ec26f1c2730cd137865c78627028a21ba6efcae90831377665a87f49bb706344ca4dd996fa33045c78a3d11ae14ec3e589ea9baf33045c7886e98370dec43d4d7b862a35ec1118187059600943068bad183537561f387510601351e6a3887a9ba70e7c1934dd19b0e20ea68ecb7d031636da6d7ccc1171e27c468e8dae9b9f128c675862a9b9b09846e5cc17147937265c18b4b169a062c6db836d147a0bdc22e8809148e))) (q (q (ReplayFast.packedGroup 6 0x2d1c5a28d331c79365e6638c791b2d34ee6638d3a9a1b2a1c6518d0c99d3281c0308ce89bd7177c6598abd1bd6375441e4de9970a32ec6f44daf9716336c6d74dc99976325c6e44f0980c2135447889c507963c225f9c06109aa23c434b804917e540666308cc1076616d261acc350b7a1c6c35e4e6f986a26442d186bc9d932a1c2a882bb1d9130ce61985c90dfa39ba80bcc350b920f5c35e4ee997621fa42678ee8994b2a1c3f4889b1d912bd657a80a51949405654387c51d91404e54380f71d914046543848d1d9138ae65b874b09da38aa690cb851976327c59b8c7919661ad426e88ab1a420a826a5ca9f156e352a807cb3d196a0b726eecb3d1bb9403659e8cb5023d2e4e6628b930335402e54f8cbb07e1402654f8cbb0e55401e66288c4a00b330c06f4dc195963702801cac519ae0d72800ccd9158e13ba7ffccd7172e1762538ccb514e2221a7fecc611982018a7fdcc6119820faa7fcca9f197628327fbca9f197616ea7facc61198208a27f9cc61198216d27f8ccc1171e14ea66fccc1171e25526adccdf1ab53fbe66c8b990c253fb666c8b9908913fae63c8cbb10f92d0665d8b409a7332ec63c8d389fd332ec63c82a09fcf32ec63c85469a332e346598d189fcb335c5cb824a973b335c5cb816699932e5c66b8748972b2e546648b9d0f3129ce5ca8cc9173a0a3a667cccf14e627427f1c06109aa23c435b8f08972330bc3f4873d18ed307e5398c1e9953330c5c88ca8995b330c5c88cac994f330c5c88ca69957330c5c88caa9fc32ab43a8817f0eb93f7e55689910a021d727eecaad0b9217b43ae4fdb955a247c3ae4e5d955a096c3ae4c4b98961724469820c959f2b3c1bd82411cb9384e56787e90e7639726aac88d1aaa07225d1c88d1746384a60ac36f182a03342dc4d29836a34a43154dcf9b9e06d26edcddb03693f660da82d106ad3f5e0da84a30a593f5614c879d0c2e12fa5fcc2990f3a1e145fc4e098532185c0964cf3877e00f43e3886a97f70efc18a8cf317f536f61df803d19e61be26aecd5d077d358e6b183be97ff0c542748bff13820172584cb0906292f5e5eb82fd06292c6e58d826302b535ee11e8dbd1af5355e15787b11c12355a6bcc2af1af204827e9c62b02221ba27e8c02f0c553f3e21f80ad0c061f926c9cd93087d36a605687791b521f926f1cde301593f3639284e89f971ce403b8c0b143e110a7e4c739143e02c26fdcdfb06a21ce26cac0771b2a302a5f4c8c30fe62fa42ce4d839b06230a7e3c03d091e1be27e2c03d113a21aa554c7510b8e2aa2735c75113da39aa610c751092230827e1c75108093f063a889fe9f7f1d4440a4c478b7a0e446234fbd8b7a03ec6104fbb8b7a27ba7dcc5bd00f13ede2de827a9f6b16f411c4dab829236aa5bcc149095a2de27d9c1490d0d3ec60a48a449f5f05244914fad8292183a7d5c4c5022a2de2636c4c50f2a31b27d4c4c501e93e9e26285f09f4b13144334fa3898a00e27d0c4c506553e7e262844a9f3b13142284c8f86f601fc6474a5986f6192c52c4f9b86f6097a7ccc37b01713e5e06482bf18413e5606489c69f27032434e4f91819206627c7c0c904492bce4c8888515e53e364c8882315a13e2e4c888fd15513e264c889de9f0f26440a84f8593221a627c1c99106093e062a88247191d3dfe2a881ad18d93df62a8893c9db30e7c1938ed896ab0e7c3cd8b549ef70e7c3de8a589ef30e7c0eb4f77873e068a7bac39f129d3dce1cf86da9ee30e7c2204f6f8ce6173c5684e698ce60d947344a858ce609645424f6d8ce60ca47354f6b8ce620a27b4c67313393d9e33983589ecb19cc4734f638ce619e27b0c67307fd3d7e33987a49ebb19cc2794f5b8b92004c6234a578b9219ac52b4e2d8b92238c7164f598b92227c6104f578b9228ba7aac5c90f553d4e2e489709ea31e7422684be9e9f1e744d48bf89c23271434b83cb02d538a64e286971c5238427a6c7e912ea323a7a5c7e90afe2de27a4c7e905262d527a3c7e90d1a31b27a2c7e910593d0e3f481ae9e831fa43554af784f22bda79fca4915ed318e3868c629e7b0c4c5684f3b92022b4279cc309188d3cde11b8aa89e6b13845544f33872a39a2798c1411c593cbe2668e2c9e5b202c7164f2b8b5238b2794c5c11c593c9e48d8a849e4b05f45424f2387ee39aa790c7c918413c7e0358c209e3b190c6474f1b881a323a78cc04f1db13c5e3128b549e2b25445aa4f1381062962788c85f13613c3e42980b09e1b04441ab4f0b889a04b260aca0b18292fce27b8bf29e1324445f9c41517e53c1e6788d849bb333846ec4d0996fa34226e6c9f119c22ee440b8dd89b7f32dc6df4b3f99a22cfa6a4c1ef1a9135f66338d7c9a3b32dc6468c871b9a34726f7ccb71bdd37de6598df69a6f32cc69b4ded970237b26e2ccb71b89370e6688dc299a7334c2574f0599a61f9a781ccd30b013c0666880049dff33844f54efd99c21ae277dcce107a13be667382129def336c0324ccb9996129277acccb116d3bce65b899e9de332cc2a04eef9966256a776ccb30c593bae65988749dd32ab44744ee799ba1972772cccd0b7d3b8e66683f49dc333741644edf99aa13f276eccd504a53b6e65e81249db32a244194ed7996620f276accbd11953b4e65e82009da332f42c64ecf996e1fba766cce50a21) (ReplayFast.packedGroup 6 0x33f47765133971219947268cfd1ddd44c663e8d16a25f32647268dcb1b8944b64178fe89a2b2e24724831d1a2944ae727823f199d44a655785871c31449e62d8abb087a3fe287ecc9121f9449662d8ff6a2472aec0558ff8a24320bc6f985651dd5447e62e87771ff144760458e94a23725fc74a511998423cba88bc36d1c014456652870aa227053c2b78e46a223329417c510f905e37d2886cd9d001d442e62b8ff2a2131e3c6158e2c99ff33fc7f55107905e37a2882ccf11bc5440e0f0884b1b75366e6cd8bf6a2032adc62a8be09a1b1eec59c8d0ca1b3319486c50ff990a329287ec2671c0143366bb90cd1e1d43ee6fc8eeaa1f3305c81a50f79db20db287acec90961318e3428aeb1436319463150f395d2187c876cc6521d9437e86f8d40988729b45588ac313a6187c5758f29188630f479a81171fe543c667e8cdea1df418c0538ff2a1db1b6463150eb92ae370a874cc1b1c65439e7f990e592623b5a871ca6704de39da870cc9719d9437e71a8be2a1bb2acc86dc1231dad43660608ae718c5435e28e83a3215943560468177065a2bb2869cab118ae3ff2868cbb92109433e2c58df6a19b36c42548d74a197308c8594e439c863b42864cc25218f29ac84f50c5836238525e3cbc71ffd430e66b855d1e5230ac72250c183c242b285fc7231cfd42f65748d58a173187c85c50bb83ca3a62634c45918d2318a85ccc2314da3ca285bcaeb18c542d66948a7520b92bb65ec8de315da33c2859ca6d13663ca2858cab111623fea857c56b069642b66788ceea1572ba473e50a99afe0ee2733c1231ccd2fce7088a4f14a629545f950a7801a4112852cc25213d428e7ec8dad1acd428655d843d1cf9427e29e8f1ea13b329451f8eeaa1372b346ae50999de63edc408509784e23f9a77bc55d10823bda84acb4d16963d1a849cc271d9d424664f8fe6a11f1cb45598f350fd6399280fca2b1d39351e5a38b4518d9406e7a8901b17f1368653d8a811a522fd258ac3b31fe92c465888b151b423d1a6a9cd5f182a2c4458a8da1193a20bc6098de918062d7c6a94e999d32351c723508d9e1a42345898cf91ea23f4c4be901ea11b3f5c6e78f4f168625f45fa508b959a2f445fd508985d233c2843cb810c463962842c6231dfd38364258e0c986b09344878f511c512bce6ca8e1b0d262c241f28d611aee35d2841cc17202541ce6948bf4a0eb15741558bc31ad9302e7eb8dcf16862fd260ecc1d181542063578191121e32745bd907f067a4202830cb171b462ff46ab9061209a34d46998c011c7a2c4c83a8d251abd41d65318da31fae41d47eb8a631b4641cc7eb902914c630c46308a75082e30a46e790830e4e28147c28e2d1ff6043408b8f8b15fe2bca841c42b1852105c3008b7b1976298c6188c611dae39dc498851b0ee61fac7fd81470602135c4088f9518422aa47ab8e2d1f6e2b5457f8fe10da628dc80188790e0e41b47a78c9d121e349c276906b06fa33146e39083186a36ec30c8f3ca1073d6c6268d55067a3b446718f3ca0e72fd45a18dcf091222c40918ffb0602382c76b5075a0ea298c24488b102463fec8398300a0eb373c5a18bf5082e349460a8c551ffa0c047df9074a1032fdc63e837d1b8e345a83fcb7b0c0232744878feb20fb366c5f650379fb240da83bcfb71d2a311c1bc9076a0f731547fb50799c3635ec08e8d94a0ef0e9c80250759c163fdc3b98ed6a0e7382c76b5071900e08547228d94a0df2e546b5506d98ae3a52835cd2709da41a67bd837ca0cf162c78450659dae1dcc831cc551fed41866928d5f19f22ebc7eb505f83523fda82ecfd91a55416e76b89311ff541666bb8f0f1f92415c8228e44a0af35dc7878fc9001a3912828cfd920a141565bd8c9f1a71414e6e78fd714ea2fd2828cbf920923d3a827cb7f193e346a704cf0b14523f4453a8e08a09b293c529904b940e3f8a824ca751a512f5e70e8bd71c363c3c6b0504793fa1ab4738504594d630b478f50438f1e29b420c4bdd8a2a2f72820cf011b8611b4667503fa0522a0c81f8be297572eac6c08d2517be305481fc1531c6940f678690399a4a357a589cb0f1c7e2c4c5278a531fc52e965d285e5159a33ca6b1cbab174a360c6b1500d97da403481a4d63959a358a75ac7f11d6940ee5d08ba91b06358a541caf115de3c445e48bcd1b2540c68188a2915062a0453d903b20722c4a81dcfd9150229ec81b50399ea23f545a18fd0a05732bc03a855d1d8540965658ac5204a3f2281bcf4f17f22d0c694502995062a04814903714f62d0c5fa8b4b15063f5c814902aa06f2c4c6e7503598e23a8a5f5ca7b17ea40c45418a811fa234ac5f58b131af234a42e98d68a06740c45408fd11e9e3d446948beb205f359c6bc902e951740c45408a7b15161c2c6898d99001e20ec7768c03165e2cd43328fd11e922fe459d8b3d17d92c4e58c902aa04340846944e299c522c4c34b86b702d52c4e5868b13180140c65d187e11bb6359c607cc0f205f174c6d6502d894213b47758c1917d940ae6998cf4a05333e45408a7b1e1a407c7e95027992e3faa806c9a3201940960b78aa71229408e64b8b7b04e2099c67dcfeb19f63802810cfd9203f2d0c6954ce9844e33a280ed01d15062a0453d8fd91a522d345a58b431c7a34ac699501d950629ec67c8bf52037)) (q (ReplayFast.packedGroup 6 0x34946af8a651ac2450c5848bfd1a6a2c3c50384ed1fae30a467c9131140e0d145908d5517da38d4639814d22ca2c6a898d14b2262062c2158e4d00163e845be8bb322862c2464c8a3d182e39046e98a0716be13b40a98e351aaa2f146dc4b5f97be13b465d8fa71a8a2f5c5af915f1dc61c9c7c18e351aaa2f146dc4ee3985229945598b091cca1fe43b98d7b05ca2ffc2c38ee296bf281c276914316be1c9c7c18e351aaa2f146dc4b5f985229945598b0917ae3c1473287f90ee635ec1728bff0b0e3b8a5b0cc6d1c2e2d845af8d6316c635545d58e3502a605347c18bdf0e4e419c546874f174a3e5458d91651e12379c66682d3068635ec6c48bb913e2421268ed1331c9a002c6d18d251a6a2c5c60a8d53175e31b26d4ce4d001634d458b8da922862bcc7268db3136a0db47bb8a3d1c82305c37d8f4500163e9c7d28d871f4235147ce8d0703162df464c8d2514ca35845848bd716862c5c8a08a0709da10ac0b48dd31aa630c46148dbf1a3a34fc5f6912f19b2305466a8c1d13ea1a2c63e8db91aaa38d40a9814d1f062f7c7ac87270cc2330c0e58f1314262cac5678bb517962f3c7ff8c071fdd2b3e6c08acf0bca339c5ea8fef0a1e396c7478cf310a22f2473d4acf96fa36042f28acf199a2f1c7bb8b7d199a396c8ae8d7b1fde02846f64bc79cb6360c8ae8fc5132e35ea567ca6515862acc7328e770ff21fac3a78d7b1c4e33cc287915d155a2b3a789cbb31e2604743e98b951fde2f1c6b54da9975e31b278ccb4322a639546af4e8f8e9e0bbc7474ded9bda36228aed0d117423b9a77eca071e113e5663982151d45457e6638ccd108a0b4c1a18fc51af6457c5be8bb90c4639641968ba1174e2fba8b2c3711eb13b8e804814d1f063d6402c8371163631cc0ae8ebd19aa3a1a782cccd108a0b4c1a18fc51af643448afcd891b0544fe3fc913ea0cf3b5c73b8cb112760d0c2f38d7b0c463622899cda314ca29dc6b091431612355c20b91331aae105c5328a771566368c5fe8d3520ce2acc8308d571b4634946af8bfd1a6a457c8a58cf9175e3f5a8afcd25182a105c5598b171c7a30048af915721023552899caf31566368c5fe8d3520ce2ebc6928c1516f627846af8ab317fa34d458b8fd719f2452c60084ed08561804835907922661fe46aa8ed71baa455a833d065140e3c242c581a91dae419c83150659566419449880a71dae41ec833ce2100bd2d8e19e8b6295f3299453b8ab30e5a2be48338ed6a2af313480c515f98522994559830109ae382c6108f571c5a39dc1b88afb108a400a57ccc29186229945618ab30e5a3ca478f8ed71cee2bec1b886ff0fd621141a190031e6a3f841c74db9868a345a5b1cb6316be36e2898cab31ac22c2458b8e3d1802298c6e9812b1af61fe41698e650d923d947b38dc12261354e587890f1b9140ee566903aa0cb298c62a8ab31fe60c047df8e0b20c944ce4f08b7b17ee0df46e38c9d067a2f1468b4d9b921e2dec27686011b3634fa898cb0919b204ac2c88d7b17fe1fe4169823f1cc5458e5f88da3228e458c6928d5f1e1a45846d18d251abe450459b866516fe35848a18b0917ae2ff45a18d35162e44c46d18d251abe2b0c8a08b370cca2dfc6b0914316120c1c77791331aa628fc0078d57153e2abc62a8c17175e2c445038e2b185229a4403821515e62c6c1b88c211eb23ef4180814d20c63fe40f980a7087a19dc79b8af91fe944c65d78fd719f2452c71e8c01185229a4276874b2292453c7758c150e0228fc0e68d111e8a341c6b98e4d1aae3154898915f22622dfc332874b1dd6003c60b8d25229e30548a484ed14d230a48a18b0922ae0c047df8c211c6a0dc46aa8b1b192a31cc816515798aa2abc5348c291fe63fd41288c55155e33548a18b0922ae2c6c639817b17da2ffc64a8d55128638d447a8f831ebe3da488180590d42307c0ae858703563a1c7828f6f11aa3b8a8afcaf3183a137446f868b22be45944e983011f0a3e547df8efd04a20bbc7964efd97be360426e8b3716fe199477581cd1ae628fc68887011eea2abc6fc8fc51dfa45746c18ce71ef63c4465c839b1c323c6456c8ad703f633645ea8af71b51459662a8aaf1fe63fd41288bd71f8a339c7ba8d831a96054c47a8bdf1b0217948ae8f7b11422b34679910317763bfc6c451639686454c72a8d5ea2c33d3c7a88b131fad2f665ef82a30dda36d46e18c6717922f628afcbb517622f2c7ff85969dfb3f147ba8aaf1b0636048ae8f7b1972228470c8cdd00763bf46c4515d8bca04740838b95159a23445dd8cf2a2b70b6c7bd513196fe19943a58eeb0e02371c2768cbf0766355464a8345226240b28acc19719e12be657c8fdaa2af0dc47ac814d15b945567ea8b13206d454e5fa8f0d1fae34ac589510f993a443a8a8c70f1fe9453e3a58b7f193a304a8a6cb7f1892315468d8be2a297413469951498e9638ac60c8eea97e3368c5f851479a6a2c5c6d18bfd228a451c67c8a771a4a38446af8c01161e3f5a8a3cda317fa45145a18d2b1e1a39546af5145a09a38a28a1cd2f2051450634983e51aee37ec7e48e1b1ac22c248148d5f1b46349272acda31a492bd60238c8d18e6395457a513f85a63992822c00d208944f66d8913b8ff2399289cc51b1cc944de1778f28a26b340c6b64cfd8cca2e2464b86b51a1e) (ReplayFast.packedGroup 6 0x2acc6128d610ac243743938a0500be3e0c7ac8fb7184a301c6aa8c9104ce2df487e8a3d1c8245c458f8bc51b7145c66038d5522e2330c5be914318b6394c7fc8def1de6355466e88a919aa25b487e8af317fe002c3f88bb0a2e3408c8b0516f9b9e34946af516d9d9e3a148b5ccb5198a3dea83ac3d920e945a65f19167849a325c6094af78c022cdc5bf84dd0bb6395c0078d131a42364c5a04ded9d2a3bcc4b68a709b2715bc5e48bcd207633c47888cef1f9e364c37689d31b12040c7fa515d992e37d25e3caf320f213d483490269d1f00647ee4e5b977e323a76ecc5b1ff222a46f74c0798a214e47794bb19b0e3aaa5eaca631bd6373c6928d5e9bd7048c4588dea9fdb3fb42838bd519bd3da659c8c7512f23292729cc5b1c6a14e47c189351de5333e66a8b0919ae25e458d884917fe333c3f88f0119863a9a792ca5917fd2d8e44b85392131296626e87f11cae2964007509998ae42647f95163a2c62d8c6d18cd296c7458c81e8b63175e368c8a08f2516fa32645fe8d611a6a2c5c8a190391ac62c246388b39228a452c71e8c010e961f7c5af9065213a3bac8b08d5519ae1eec20989790e0228fc00781cd1286313c58d8f751a163ddc6888c171a0e35cc7d98c2d17da3a8c7008e491bc232d44ed8b2919aa32fc3e58e531ed22bcc1b88bb09e4b368c8a08d5717fa358469a8b17228640e46b18b0918e22ce48a2914b16fe38f4600874b0fbe453c84e8eeb22c2335c4bc800f1636305c792903918aa2ff46b1904d22862ac46038c951aaa0ecc4a18e3511ea05347c18e211eba2a1440891571fea1c3c5498e9d17ca30e41ea8f5512f22c6c6168edc980f25e458d8c2d18aa31c48a18ab117da32d43578d550766250c71a88f5029a3e0c7108f5d1eaa0f544088e9d17ca455c7fa8c390e1e3b728afd15f1dd53f6e62a8aaf1c6a387c80c4cd394ea42146928b131abe3f4c67c4c1f966e0c1c601515f9bf232640058e009bc733bc00f8de29e0b137460150fba1f6002a7b4c4dd0d163bd473d8bb91cb224744688bb51729410646f82ab1c09388e2b88b291d493c966168c5517fa358c826903922862ac463083711e4a32546aa83b3128638d447a814d1c423d747af8a851eaa3d644088e2322ae2a4c74e8be518722c048208dba9e4b3154638903517da335465a86af1aaa0ecc4a18bb19c6a23d40a68f5d1eaa3a7461c8db4a07b368c7718b13207a3d42771cee31e9d2d8e8b18b63210a368c53a8b1319f23f4c6928d5e96c7458c5d78da316c645045fe8b7d19322acc6b08d35162e450c6b19039161241348a58c71167238f46008a6316be45845d8903916be45845318c7122862c245be8c9915663c946928d5f1b9e2a6454b8a931ed22d7c8b08a63167231c48a18bd716fa32645598ca50f7625e458d8c2d06e2459478f814d140a2f7c71a8d371aaa0b4c13383451af63804135800b1a8a3e847d38bb322be3c127b4c1850df638041338d551c6a250c62788f5029a3e0c7ae8f5f1ed21c9c74e8d37186e45947ac8b1b183e0e9c3058cd317fe05ec4ed8ebc9e4b298c81c8b3917fa358c826914316fa3c9465286fb1c02099c6aa8e3511ea3e0c542872721b92ec6579816920ca355471a8943189e23d40a68f831eba2a147aa872707aa43743e08a97152634dc5f28e9d199a30e461b8f5919863b746528ec9030a1bec3b585290dee0a145f68ea31c0237843888d6b13b62c9459488070f962ec45ca8e531de93ee656a8aff05de1b4c8028fb91fb52be620b89d30e5a299453c8ab315f2416a7ffcb1f1d792f3e5328ab31dae39dc3f58845159f30a46188ac31eae38b48b28e271e272bfc801508594ea368c8994f098a5e00ec8044ba5908a399a546c6af1b71419e61691649dbb3d7c66b8979163606ac2298edd199e3a32832cb7d1932099c3578e011757372c5f64f2594c625e458d8c2d06e245946108a0521ba3c925afcc7116fa32645c78c790c0234746cc8da896c72d8c6d18d5717fa34d458b8b5f140e298c5878bab16f6458483284891b9e34946af4baba07231c45038a6322862bcc0b48ab317562c3c2448dcf1a4a357a5d5d065175645843938c9d0c023e1468e91571b32355441d86af17d92eae5038a63161e43746e78d251abd2d7e600914b175e358a6d4cbbf178a3c6a889cbb92225364608e826b1ef540e681c915296c72d8c6ab8da31ac245048a18b091b2236a45af8a0714c62c3c83284891b9e34946af4d919aae368c559906119ce36445038a63161e419424491329b234584487860116f62fdc6cc8b7b0c0232746d18d611a6a2c5c41d8f15167231c45038a63121e2fdc6c88bab17be40544bc8f0d16352eae6518b3918f2243c5fb870b176e353c1758d9118e2450c5eb8a0714c63c1480a903512f2335458d8c2d06e2459419a8e8315b63a025b1cda31a6a2ff458b8c0122962ebc6b1ccf91dc740e47eb4b5fa2c244c65bd8b61921e18045fb4d1d921e2fda6d4cd611a6a2c5c3858d991e9231c459c87bb202144ce6978dcea2c3349460a4f0d985a3c661b88f1e976f2edc5d88f4aa2c72fc46d191631e3234946af8f0d22c2368c8998da9198e44cc7268a3d1c82305c0058fa11f3e35140c58b7d1932299453b8ab3196635846d1914316122f5c5fe8d35162e450468e8cbb16c2393451e8c171932)))) (q (q (ReplayFast.packedGroup 6 0x3e0c7fb511998a20dac779515da0be3e0c3938aaf219d359639682331e3e334e73b83a71d2931be6379026a01f325c8074bc7a282368c6928d5f1fae33e453c8d3522962f1c8a28b3716fe334c58b8c01085638f45348c3118462b0c53d8d611aca1804126915d1aae315c4be8ab122322ac41268601166e2dfc26e8e57001e344c68d8c931aaa0ecc84c8cb514763c9288ccaf3223225fc83689350c0e1dd47c28c211c5a30247f986ff01823f745685119a23235541e08b7f1aaa0cf46498d1b06fa371c5e28db89acb368c6928d5f1fae33e453c8d3522962f1c8a28cd3162e30042158e3d14d2308c53d9141182a2abc62d8d651b46349460a8c5b1abe3f5c67c8a791a6a452c5e39145162e38f45348c0119a6358453d8b0917ae308c8a08f57010e2ffc71a815311ea05347c18bdf1eca3d9c7ac89351b82330c680818b171e2cdc5bf842b09ba176c7778701147e003c0e68d8d1a0e343c66f8c83176e36047478cb516523d4c7674e8f9a223dd42158b171db22e84608812b03da41ba680caf322ca1bfc58d8d01196a07f47478ece9a03062c59b8b7f0856340459b8b7f0856002c1b68df91db23bbc66c8ccd0d9e35ec2e888e51cc134066878cdf190a321c68083070aba3bbc3808a3f1db2340c0878ec29a032f7c6808b9f1aa23042680cd810bca2e846794bff83162dfc6aa83c1192243f451e8e41178a36e27abcd25182a316c5578b7f085629a46188c23158629ec8a08f5703162dfc1e08c9121fa28f47208bc51b713d5e6aa8e35128605347c18f931eae38b47ac893519863bcc74a8a3b19aa21e45ff8d0115e625fc49c88a9159e400c16c8afd1eb6192479e4d659aae25f47ed8d55067a0f041a28d6515e63de48b2901712fe41b449a8f831f0a43ba568c1171c4d44666118ab112fa315c5348c3115860ecc8ab90990602135c4088c211eae38b48b28acf1f6e400c16c81f31d2a2bf449c88a922321d442738ad0a23319247ad4f79955e053426b90eea02f29a46188a7715863d5c716900315fa405c7ad4d65966e2dfc26e85db1cae1c0451f8d651eea3de48ad8d911a222ecc5ca911916ce2ee42f38bcd1ab5446653488d10b2e330c66b91189d1f0e745ff4f5399aa3a9a8adca1322b5340659b84dd0bb61fc47778d011d4d2f1e6d18cd3162e300471e8d2522e230545e38c4918ae31446ab8d550782062c3008b7b21fa28f47208bc11da12f1e6d18d25162e38f48b88c151566193c5348c31149630046698d6114f62c246118ac3178e18045bd842b0316325c7a98b1f19f52f1e6ab9061178e3b5c73b89310fd6442c18084d7155230847168ad515fe3a3a5e3c72717aa3e148ab4f538c022dec559864f14d230c46118ac314f63d4c3fc87eb178e397c5348c23140a017c88d8ace9cbf39dc5e788450eea3a541d387cd1e4230847c5838f1e263cba7a9cf530c022dec559864f14d2308c53c8ac314f63b5c3648727140a017c7b28f671c5a3d647db8dc11de63a544b68fbb018202d44bf82031b76397c5e34f538c022dec559864f14d2292c6118a7514f62f5476b87f9178e2f3c3ba87331bd9446e7db911a9cbf050c72f4fbb986221e47dd8f571ea63e1c8018afd15f62bfc6238e270c921ee416c8f5f115224e47c64f5fa00a3b7c5698e9ea2e32acc3278a691862308c5618c5b22e238d40a68f831ea638b47ac8727126a3b5c5e78e950fd621e46fa8e26a2e3316c559864f14d2292c6118a7517aa3b5c3b98ff711ea3e0c7b089351bd937d656a900497ab308c53a86c900be3d847db8deca2df368c5d7916ea0bf2abc62d905ea03f31441b5901ea1ff1eec87f500fa01e409a72acfeb201f0b9c7f350ff980637a487f8a3e9a2f2c7468b80af201d45be8b78b4317ea3f5c72a8d5ea2df2ff48b18d35162e358c8a58e3d180245bc58b8d3517fa358c8a58c011c7a450481c91431ac22f5458b8d3517fa358c8a58c010fbe2dfc71e8c25228240e46fa91711562315c52d83011f7e2b728b8cdcf1a4a357a6fad1610c0209345588b391bea324c6aa83b316c6373c6928d5e97ab355c5ea824d0bb62c8c58f916115e645c462d8b390fbe2dfc612914316123d7c62d8b7f184a2ce458489431c6a38dc29c87dd11ea37bc7ae8cd50f9a0e745f28b1b17fe338c7b48a3f0df6195c2948eef1d660c1c3678fec9ebf35541338c9121fa002c37d8a3d1a0e37e47b48e411dde2c6c6dc8ccd0d9e1f341b88c7d1af637bc80a843b0c0e1dd466b8f5f1f823d548958e80a2e3373c6928d5e97ab40e458b8d3517fa358c8a58c010fbe2dfc71e914116723584775800f1a262f548a1903916722dfc3ef8eeb039a341c87e8d55184a2ff46b1904d1c6a23d45428b7f16721f7c77581cd1a0e43f46aa8e351f0624d462d9143161228fc7b48b1b1ca637bc8b884dd18b62ce45bf87df1dd6003c6c68a3f22862a5c5498d09190a32446528d55128638d447a814d1f063d747af8f55126a3a746f78c39199d34260778a93152e13746638c5b155e2ce45bf87df1dd60734683800f1b1a32cc8a18bd71c0233b41338ce71aaa250c71a815311ea05347c18f9317be3d747af8f55126a1a842f08e9d1bde30e4667909d191634245568bb92076362401d8e7d1ce221746668230a2e31f345794bd5a2c21804813516fa28a45bc5ea8d5714c6) (q (ReplayFast.packedGroup 6 0x40a47078b3716fe3c3c70d8e1d19aa3f043e68e4522da2ac462b8add02a63b728b6cbe3049a304c7758c85147e340c5d08d9f0aba30427e0cc572052357c1f28d771af2174c6d68af115de3c3c70d8e1d1aea2bdc5f18f0f1c36387476e81531a953f767ee8c572052357c1f28d771af2174c6d68af115de386c70e8af717c6386c70e8edd02a6352a7eecd751fba386c70e8153150640ea7eecadd17c631e4300824d18263bac6408c930e0228fc0078bb71a823dd46888d13168233747ee8c2506e2392c31b806f1f823e448b64fdd9c8a3f746668edd0466035c767916b1d0d3f767ee823301ae3b3c65a8a3b1ef63f3466289a11d0a2e546618d6b11a215745dd8c109fbb2a0c81d4bbda28241bc34983e51aee35e42e98c2522c63c3c70d8c091c3a2ef46f28fdd1cb62ac462b8c25149a2d245a78b5116a630145fa914b1abe36b46008d671a52296c458830116c63efc6a08add1e49396e5848e5b149a36b46b38f572052357c5408ab1166e386c70e839d1b822ac462b8c2514963f6c84c8a7122d223fa6e0cbe31b8209345bf8c93182537066a0915713a63b7272dd06d04662a0c81d4fdd8d260f946bb8d7922c63c3c70d8c09177a37945588c5720de174c6128a4d1c3a45046ba8bd116122bbc57890291b5a357c6b38f5715ee2f8c7ee85db0fbe2cdc5bf8fdb2132350465a896d068a29647e64fdda0da45a449a4fcf977601d43884cdf8bb62cdc4638a589bc33784260516796fe459a788cf1116122a046d68d6720413c465a48d6920b93c965f18c931e4945a67c18adc95ef13745bf87df166e176c72b800f1a262ac457b8d1b0766324c6a04bbda28241bc34983e51aee35e42e98a4d22c63c3c5de8dad1ace3d5c8148b3716fe386c70e8edd1d6a45a25ded1631e1e386c5e88b089bc33e0c56e4f57976636845a68b4b1ead2ece5a38b451eaf452c6004b978c02403a837d06f22c63c3c70d8a7b17a22c225ccc6070eea382c5e7506f8d260f946bb8d790ba630946188a4d1496458c7878e1b181241bc34983e51aee35e42e98c25149a458c787914116fa2e6463c8c97172e2a046d68d67204245145318f5712262ecc8148d5f1c1e2bc45778c9718f22df45c78a4d1c3638746bb8d0117d62d1c5a28b392296300430084f5201e408c3858d131a823da451e8c511c8a38046768de10a2e339c6788f4b17762ef481d8f1115060dfc60886bb19be3f3a5d9cd7517662e3c6128b391fba3c7c1b88e4518ea25e48098bc51cb53f7670d8e1d150640ea5d9cda1169a2d2c0c5914b1c023004005836d085618047ce8d991f423e948138bb3163e3b647ee872d1e3e330c37f83711c8a370470785e51c3638745d08cf29fbb386c70e8a8320753d5e5318ab307ca35dc6bc85d31b5a359c8148d5f15de325c5be8c25186229347878f5714c62acc8148d5f15de325c6bb8d790ba630946188a4d1e1e2d1c5a28b39229630043008fdd0c02298c5598b7d184a13d4807837d1a9e118472e872d04663c7c73b8ed7198633343fc8db1023a36447538cb519aa385272ece1b1c3a2a0c81d4fdd9aea3f7439682331aca3c7c73b8ed71876314466186ff06e233340f1860b074e0d0c28d87730fd63cd46a08d431c8a38545568e5d12f232d47b7871119c60a147be8ed09fbb3c3c70d8e1d150640ea7abcda1169a2d2c0c5914b180218047c78d751eae1cb46b28f1f1cee3b5c61d8c510dfe078c30583430a361dcc3f58f351a823f741e08f3b19c63b446e3836d1bad3d5e70d8e1d150640ea5ccc69307ca35dc6bc85d322c63c3c70d8b9916120f946bb8d790ba636b48148f5717c541be6f28c6118ae2ac48378a4d16922d3c5fa8dad1ace4174694914514c637aa837cb0915022bbc6d68d67204245142ef8a6320de3a54779896d1ea639dc76b89310a361dcc3f5910b0ff2051c18084d710223d847b18fc318422aa45688a71200e2b547ee9077146e19247b74f5395621b243938f611f0a40645384e8f9562439e39689d321cd41be55889350c0e3e1470590e69b832d34559812b1b8215748374cdf98ce0b046984d01992e2df45a68b4b0316452c7008c0118ff002c3008d99201d3e3e300818b192e2df48078d13147a3802749c8451cee3a4c7c7809ca2cb0dc47258b9b9f2e01ba5cbcc9716fa30945268e1b0d260f945848b49169e2d445a98b97173630145fa8d5f1b5a359c82e8d29228a452c8b78a630ac23004502805f1eb218047db8cc3180e35046a18bc71a2639046ce9027201e2c7c5798db922ca31fc63e8ecb1c8937066668841227940868108cf89ecb2abc0a98adc97ff33546818f0f1c360f947e68bc3109239142ae8d709eaf3c3c70d8e1d1d6a3b72568ca631cee0e9c7ac4eb598b62abc0a98adc9dbb2a0c81d50f7a1ee375a5cccb7d184a29347878e1b07ca35dc5a48b4f16a22d4c5cc8b9b180a2fd46af8dad1ace2f8c694905d155e316c8a59145180245bc53185610e4e281402f8e531f063d647db8d411a863b746f78ef3192235d466a896d196a2f1c7e68d8b1d6930268a18b091a5e3012792c24d166e2dfc6094bc7947a38028b7cab314c6048c2b08ed6a1b72acc53190daa2c7458c8b78baf178d3b0e59b84dd0d6a33fc72b8c85190e28fc6818ec299ff2cdc26e86b519fe395a84ccab118ae426477980a7126a) (ReplayFast.packedGroup 6 0x2c2470d8f0f1a6a2c5c81e8da31ac62ff4692914b228a357c71e916f1b9d3f065758f349edf32547b750f399aa1a2c6da8c6715d938367498d5117d238346c28bbf17922f148798aed19422fb46d583389c1b35444e98cf11c1a33da749cba922d13d867b08ba917d13d860f08e0d19dd3b763a58c71202232946fc81851de22c965928bec9cbb007c8564f6f8d5e2fb284cca3f1a062f0c76551698dda360257bcd8f22c72ebc8b14bdd97ba21fc86b851315ed44e65598e7d1a7a2a9c89c516d97ba21fc36990d715ef27f469e4a81989e2a02686cc711a1937860a98d4c9503250c70c516397a2458a837c489082e41ca89fcab3227d44f65598ccd0a1e44f280ec52f0b0e40228b1d1631e1e386c34983e51aee2c24837901c9a2f35046a18f711b8e345a849c7cd212540c674a896d1de53d5e5be8c991a82350c87e9141947a305c7208ebd18fa2a32837d1631e1e386c34983e51aee35e42e98f1120de30248a08b09149a0f946bb8d790ba636b46b38f57206240a46af8a8114f63c3c70d8de1149a0f946bb8d790ba636b46b38f57206240a45628ac71e1e386c70e8ab314c62bdc8b68a6315660f946bb8d790ba636b46b39031205233548b48de521323dbc1f28d771b5a359c8188cd521322acc8148e1b1c3a243c5f18e5d1db945b68b68f61108a3a4c27c8de51f822f8c7b1872d02a639943b9858720113d866bb8d790ba636b46b3903114c63d8472282151c1e179470d8e1d1dba459461e8f1f0dfe2e8467951659aee35e42e98dad1ace40c4639902922ca2acc70d8e1d1cba3b728b2cbe3193a2dec48786011fd641fc38584ed1ed22faa8b6ca6315660f946bb8d790ba645a46f2916d156636b48148e1b1c3a243c5f18c551cba3b728b6d16d2052357c6d68c49187a3154626916517c635047228b7b0c023fac3578c731ea545b61f28d771af2174c6d68f6f20512bde5318a4d07ca35dc6bc85d31b5a359c7ab90311c1e17947878e1b1c3a35d457b916d02d240a46af83e51aee35e42e98dad19aa2d8c6f28f6507ca35dc6bc85d31b5a40a46af8e1b1c3a3c9464e8c951a8240fc81d4f2599aa3c9470d8e1d150640ea8b6d16d1b5a359c818816914c62b145648e1b1c3a330464c8b63100e237c7228c2d1b820cec8b58c3f1d1a0a8c541903aa2d7298c8148ac5158e45ac5be8ab30e5a054c4b18e651d221dcc6738ff719da31fc5f1516b9c363874541903a9b8330b470785e5150229ec4f2812f1b8230828b6cde509f245b440388df1c8a3b746168dc11e3d45b66bb8d790ba636b48148d5f1c36387484c916d193a32546a0903f207545b670d8e1d1e4a2a0c81d4af7949a35dc6bc85d31b5a359c7ab8e1b1c3a2bdc66a88df1c8a45b46168ac5159230fc74682a31db945b65318d7722da386c70e8a8320752bde5268d771af2174c6d68d671eae05a45318ab320522bdc396916d1cee3b5c6248c3d199a1fe478f8db11986047475384611a9e36cc6b7916b1bca315472d4af79c363874541903a9bc345145bf8b370e961f7c6f083e51aee35e42e98dad1ace29347ab87df0e962cdc5bf8e1b1c3a2bdc26e8aaf1cae003c60b8ad119aa237c7228c2d158a2b2476e815305463a3461f8adc9bc33bac8a78d750e02003c5f18dc7182e344c5578ad119aa37845bf8b371dd607346838a3f2052357c6bb915f1c9a350c5f58e351ed205347228f551c9537866f2914d1bc23de40258e1f1a8232543578bed18fa31c4546833d1b413de68148d5f1ef23f6c7aa8d411c9632543579006a2a30ecc8a89018a00f39146398bec9c3f3f6c3878aaf076638d470f8ff495a31d2c8148d5f0ba638741f28d771c562fac81a8c951a8238d40a98f63950640ea7b0cc2d22c93d4e6cc883b1d753dbe7b78ab31c36387472e8edc9edf2f8c64e8b7b0c023fac6cd8d9917d620ec81a4e5d82a62b72780ccd51c360f941a485671f9a39144ed8c731d7545a66d68d6720522b145648b63121e2c7c5f19169193231cc75e818506723da46838e4d1b4145a67228371185a45a46108c3f0c6e3c028b4d067029a2b7284cd0291abe36b47b24dc183962e846794f6598aa31345f18d411b361abc5f58c7120fd3c966b3902902a63c940b49035107636647b28e5a9e4b36846cd8d4b17c543e659c87bb21f12d8e8148d5f1b5a386c70e8d771f222fac6388b5f20ca350481f903a9cb72f8c5bd86011fd545ae726903517d53e462768e4d1b9634fa87ccc7121f2404a8b6cab31af2174c6d690290e5a054c7478ed71bca1dcc7fb8be31f83354c5af8bea9b731a4c1f28d77203a2c245a88b531c7a452c7888d790ba53f766bc85d2a297452c52a8d32a03b40746b38dad1af2174a837d1631e1e386c8378a7b17a22c2257bcb7f0ba62bbc57890291b5a357c6b38be31eae18043ef8cff1892325c57b8de49e2333e47888a7b14ea36b45848d67169e34a25decaaf1ff1447e557911ea0df45048378b3716fe1a4c1f28d771af2174c6128a4d22c63c3c70d8c091c3a3c445de8bd11612383c8148dad1abe359c7ab8b0b0fbe3f741f28d771af2174c6d68b371e1e386c70e91671b7240fc81d4db987ca35dc6bc85d320522cdc3ef8d5f16fe35046a18c9121fa002c51e8df91c823bac58f8bc51b713f766f28c57156205b47ee87df07ca35dc6bc85d31b5a))) (q (q (ReplayFast.packedGroup 6 0x3bac0078c171ede355471a8e1f11ea3e4c7e28b9f0bc2440c6c14f258ce237728b2c7df1cad42fe5d08c10973f2e7c60851039562333423583f31b1235ec5749103217d3c1e59a91669f8340f47e08da3162e34d46f5914b1802458c7718f0720722cd48b29039184a450c5358aaf15ea2bcc29e8f59029a37528b2d16722c13c1e6ab8897211a34946af4e538fbe3bb276fc1911926395257acaf50bb6331c62d8b35184a03bc54b8a9321f6355471a894311ea05347c18f5d20f224d41ea8be51bde114c0d58ede9f8330946d19143162e34d46f5914b1802458c5358ee320722cd47df8af30a7a3d6426b8fc11aae394c6128a6b0a7a3d640a68aaf1ba9394e8b391609f7f368c81c8c251ac2450c5849163149e29347df8b3522ce394c8b04fbf9aae2ac47e081470602135c4088fbf20f23edc58d8dd522c22e147838c0715093c1e63c8c75194635546498191187e39527e0ca5b1a5e373a706c3011f7e2b72729caf50bb62cd46128e5321f6355257acdcf1a4a357a87dcb890fbe43ec87e4ee39dc62bd45e58f0e95eb42147714d23985229b453d8a051a46187c7164bcb9c3629ec5e88b08a1c714f48718fbd00bd3d860a68adca08705a44038d3e97ab325c8078d13178d43ce5598c29186229b4561864f18b643cc62d8a4b0e4e2f547c18e34a1e73b5c3b987eb1fee3cde79b8e5b9eb20532771cee31cb63c3c70d8e1d150640ea72dcee31e1e386c5e88b08991332543578d8499d729ac7ac814d1a953d8e83c814d1a9537b68ab8dec953b38d46f64dd1869615ac6dd4dd598b62b72771cb171a6a37ac8a58e3d1dc6368c6b08a4d228a30048b1902d1aae450c5848dd522c23274487860116f63fac6cc883b1ba22bcc54e853d14d61c9c5028f851eb230f47b18cea953b3a4c6e78d251abd39b64978e6c9a471b243938f8517c236ea87acb3918e225e487a8d22a2672a748994dd19ba23a4c6e78d251abd374650290791b8a2c6a83cca6b001a30b47ac4dd59baa373c6928d5e9b0b05a46c8892517d944ee5598113227540b681c8b7d193231c4651902d1566450c5848a6b1b0a41e4579853d1ba22d8c6e78d251abd36165be8c99228636146aa826721fa28f47208bc5151940b68b08c79121e18047f58d991b5137463938a051f063d6461e8e50a0f340e464c8ab318e2450c5358a4f149a331c0b490651aaa313c4a18e3511ea3e0c7ae8a850e4e1f745498d371d3a33340898c3720f23c84661800d163630746e28dd11d4d36165278a4d1c6a23d47c18a850e4e436a621c80721f13a4e24490da9ec72acc45884891fe5375662a8ab3116212247f98dd521b537ae6d18d629dc7368c7718a4d15ee45146f58d5f1b4634926f5cb171a6a2bdc8a58c011b46450c612916314d6373c8b785611bd6281402f8d571eb23edc29e8c0715e635547b1916109ea408a6e1c53d184130fe6cc8da8a1732f0c7654f37956639dc76b83670ee63cdc7108ff69ec745bc3938f8318b6394257bcda31ac5383e7078bd11612386c7878af71ec6368c6928d5f1fae2f347078bd11612386c7878b171a6a33e48a58c011c7a2d0c6d18d251abe454c5fe91631aa242e461f91451d1a355c55884ed1aa20a8c4e986a3168634946af91531852383c5e88b091b8630c45368d5115861d2c5bf84ed054610ac6148b431c1e2f445848c551d26310c5488d8519ce427c579902d190a322c6448c731636003472d8b7721e635442398ccd08d6410c7b08ae917962fa2879ceed001e341460b8e2b1b7e2bd48794e5ba2921a2c72d502d9aa231540a9902d192a38d46aa502d8e9613b45f6902d107638346fc8c7e9b0b35444e98cf71fea33c408b8fc11b09310e6a889d32202310c7834dc3982a42046cd907f1aaa335463983b322ae313458d8ff5152200346da8dc3187236146788b01006238e285ccd5113a62d0c7078bd11612386c7878da31a4a357c8a98b171a6a33e48a58e3d22c62ff45448f4f21922bcc8b58c151a02355c62b8ab1211a42e45f08f069ec72f347b18b7f1c1e2f445848e1b1e1e35440a986a313a642148b28da31ac62ff469290391abe328c5d98b351b9e1f7c3a5914f1dd6458451f800f155e305c7b28d57116231547fa8ff315263c946418ca1192a2edc6aa916912862a045f284a71602441272dc74b22923bac66a8c1d147e2f645db8d8098ff11ac7764e0d96e62dbc7498e0d17963d82746c74b09da458c64c8e4d147a305c5f68c73208a2c6a7f7caf313ea0fcc7f74c3f9852458c5368e1b1e1e2acc8228f1f213e2c6c5798169207e105c8978d56a07f1cb4536903ea2d7054c5578c5b15b937063968c2914da193c5598f1f207f3ca44348e769e4b31c45f686af1c6a35527b2cc7120ca38d46aa516593a6054c7b18b7f1c1e2f445848e1b1e1e34d458b9163210a40f46d18d6317fa349481c914b1abe2ecc59a8e3d1b9e1f7c8648a5b15e6355c2ed91671dd645840e68e351a0e43f46aa4f639aa23d8c7078bd11612386c78790851b46358c5fe9039228a328c6388bb322ca458463c8c9d0c022dec6938d991b512d8e533826f1a6d45967078bd11612386c78790851b4634946af8dcf1566458c5338b171a6a358c8a58e3d17fa40e45d98c7102a61cb469b90db1c6a09bc2448d5515e6355c0b490649ec735443968e0f17a2) (ReplayFast.packedGroup 6 0x38046068d55190a321c54e8f9315e6330c0068b1b21322f4c7f283d917863b127e2c08713663cc25cfcb9f1b063f12710cc5b1c422b727b0c5db1ec2365283cd02d1b462d0c8a98d251abd34be6978fd697e3309478f4f379b4640b45a58b4d1e6e40b45f891471566368c604914322c629ac83c8ac31852349487984ed21c6355c20b8d2322762b446bd8af320f6358460a5079a05a368c5a191531a4a357a79bcc01229633e46978fd69ac318046b0507b94d62acc76b87eb0ee630c462a8f3720f5348e6148a6b140a348c83c8f591892315458d853d182a31cc5798c1d121e18045bd8f531ca9438e2768d251852302470d916314d632646a98e4d0316305451e8c171c82438c0a68a051c6a44ec6aa8d7b068a2a3463e8d851eca3652871ca6b20f23d6458d853d18e6307475e50f39b4634946af8fd719f230a45618ab32286458c5358c31149a2d0c6f58f4f21e630548718af31a02355c62b8d231dae24c43f5910b0602135c5548c2101e638b2871ca6b21c53d96535853d15663c847c1901c97972f045e28eda96a3325c5c18e0121ee002c5938d99204d37ae7eb91530c9e3d3a816d02d1b72386c7878b171a6a38f46f5914a95a329ac56851579562455a87acf69030a05a487a8c871b8940b634983e51aee35e42e9902d1e2229345a88bcb1eca3b8c5e88c9d170a1d2c34983e51aee2c245f58b35182539765768c591ffa2f8472e4ee397962934816869307ca35dc6bc85d31e222d447b28ee316fe1f7c5a48beb17a22c225a4c74b0ba6054c5a48b3518e22c247759029001e36b46af8c1717c63dbc71a8d409ecb1a4c1f28d771af2174c8168f11149a45145598c091b46458c5358ee308e61cb46c78f6522c6363c34983e51aee35e42e9902d1e2229348a28bcb16a230246d18ee302d2301464e8b7b0c022fdc6cc883b1b8a4162602cd8f1e1e29ac0a9872d0d260f946bb8c0514d6054c396869307ca2d246388b09205236b46af8be31c6a44ec6a090331b6130165f58b09180a357c6d68be31c6a44ec82c8d411b6231cc8194f659aea09bc29e8b63204a3c7c5848c2916922fd46d68d671a5140ce64a86af068a36125e5d02d1812293434983e51aee35e42e98f1116a238747718bcb17a22c245778af120522fac819869307ca35dc6d19163219235d459a8d5f1af2174c6d6910302a62dfc3ef8eeb001e344c7b28de518ae2ac475a8be31dbe44141d98d409ecb357c6d6916721f62f8c71a8d40979730246d18f0f0d260f946bb8d790ba63c44526872d228a2f2c7b28c091b463c3c526869307ca35dc6bc85d31e222d4470e916314d61cb47078b49161240a48198c252192429c6ba8e4522763c7c6d883891566174c4e9872d21ca04746128f1f198631d46af8dad194608cc2f28b7d22d22f8c63c84f50c022e5c64b837d1a9e36647b88d9108c232d48118d41178a37746288f1b0bd63b3c7798caf1d4e02a45078cf2a1cb37942ef90e522153d965fa8dad1ace41448b78d28a2d32acc0a98dd4a05b40b470d8f0f22d240f458b8d35210a2bdc8a58c011b4640e48a18ee322c63d946ab8d151906458268ac1531a953d965c48f651a2a2bca816ce1b1e1e421457b8a4d228a368c81c9169207a31c48a18b171a6a452c600916314d63b8c35181530e5a2acc8168d5715ea2bcc1378e65213e30dc61e8d4b22c244cc3b9907f196a1abc74e8d5495eb274c0a9872d156631c457a8ab314d6418c71a913b197235546448d7a95eb458483f86af1aaa455c2448d2f1b9d2b461378e769ac305a45bd8d9106fa3472816ce1b1e1e358481651699c363c3c57b8da31dc629348b4914513a62b448428da32286458c77190c915e62c5c69a8af72296300481c8f0722c22bd47df4ad19aae296c6e78d251abd44162ed8b7f0fbe3bac0078d130c02413c6c98b40a2d3386c7878da30e5a45bc6e78d251abd3b8e7718db91c363c3c58b8d351bd63b768a58e3c953b29ac29e8f929dc73b8c54e8a7b17a22c2254ecee31c363c3c8424fb59c423edc7da8a4b18b62a7267dcb7f049a180464b8cfaa1432ba43b690a09f27396c71a4ee39dc63c3c70d8f931dc63c3c70d8e1d150640ea7c9cbd11611440e12685db17c635d47b0c53d184a29ac5578c5b1eb23d825a9d0251f2e1c525a8c69307ca35dc5d98beb16122d445a98fc1a29630026e1cc2514d6370a771cee3162e34d46f5914b18023f046d1914322063f046d190391dc62c5c69a8deb229630046b0914316122f7c707916319063e4c8b0510395e62dfc8814b9d95d217fc73f51039b4640e46b0914316122f5c70791631eca355c59a874b0fbe3bac8a7910322c13d9629e8b350e9629ac3ef915f1dd632fc0078c171eca459c8b04f65993231c45f68cb51ede35547b288f5029a3d747ac8943189e30dc74e4d15966a1d2c64c8d15193231c459a874b09ba03443ef8eeb213a28fc00781cd1e8a305c6838dc51c922f4c5ce4d159a2a394c76e8bd3147e003c7a28c17206a37144038d8f1739320e59a914e9f2731c459a874b17ae368c7c98cc71712326459a874b0fbe43ec7758d55001e38d460b814d206a41e460e4f939aae440c5bf874b1f26394a841cc7120861eec841510398aa31c451f800f194a305c7b78d551c6a387c0a69079163603a485f4f9398aa1d2c5eb80d10fbe)) (q (ReplayFast.packedGroup 6 0x3244721502d966a1d2c84e5167966a459a79bcf37205a3c3c6dc8e1aa05b40b45a58b4d1e6e38f48a58da31ac53cde816869307ca35dc6bc85d31e6e3c3c70d8f11149a2b2c8a28b4f161236b45a68b4b229630048148c0922c62ac45578de519f62f8a8b1d1631b1e40b434983e51aee35e42e98f371e1e386c7888a4d159645145bf8b4f161236b46b38b4d1696452c600902914f6302470e8ba31bb628a45448b431c1e45548b1902d0d260f946bb8f371e1e386c5a78b091c3a29ac852869307ca35dc8b18f37205a2d345a58d790ba63c3c70d8f11229630045a78b091b5a40a45268acb228a440c5bf8d5f15e22bbc6048e1d1c1e393c5f1860119f6379462b90bf0d260f946bb8d79205a3cdc7878e1b18122d345a585d31e22452c6008a4d159645145a78b09205236b48b18e4f17c633ec6f28c57184a363c535816d1f2e1a4c1f28d771af240b479b8f0f1c3630245a68b4b0ba63c448a58c01149a2b2c8a28b4f161240a46d691631c9e2f8c67d8de502da315c6308c2515de38746188a4f14962a240068389207608cc4e990311d2a3bcc8a88a71011623fc3998c4b1cde3ce281dca8320753e5e7cb8fbd18421c544088607204a434c0cf8e94a17f42fc0688e53001e344c8278edf168235041d98d92a14b35d48528a83207545568aa84ed0e962eac3a58d8f16fe174c6d69029158a2b247878d77225e37945458be31ec633ac7228a5d11be38ac41d8df91ca6333481283cf1f06352a675c74b09da363c5bf842b2052357c7878e1b1c3a3154675905711be38ac8a4883b124a2d946fc8fa11f52456c72980d108d60fcc68a8d5b1c3e350419e83450bcd2eae6ba853d175630bc61e8c2d20fe39145f18db71bca41e48128ccd0866394c5cf800f042a305c7154bab9e1e386c70e8a6b213e2a0c81d4db7831636dc64c8baa95171d2c2768b7f0856180464e8df31b360df454587d31ef542fe7878e1b217e3872727cf0f1c36387475a8a8320752b2e559902d1e6e3c3c70d869307ca35dc6bc85d31746376c5148f11159544be7268a3d182e32642768a6b02d244bc7c88bed1c8a3354617800d1c9d391e40b8e4695972d345a5914b18021a4c1f28d771af2174c5a78f0f1c362c246d68d67168629ec8148c091512458c56591631b1e1a4c1f28d771af2174c5a78f0f1c362c246d68d67169a2d2c8a58c01205229ec5358a8916862d4c6c78d771f1e363c6d68d67168629ec5628ac91e1e29ac5448b9b1e1e386c70e9169150640ea5cdd15502d23e448978b9a9f1f35d4137853d204a0f3c7c1901c96a72f8c6a99155184a2d4c5a68b4b22963e3c6004acb9bca2b2c7878e1b1c3a3784541903a95972f8c5658f0f1c3638745358c570bbe439c541903a9597455421584ed0c02243c5bd8d1d06fa3dec6628d8f15962b1c7878a6b1aee398c6d8811d1aea09bc29e902513d23ef4617907e9cc7044c3fc913b1cc63d9c3645079879e3e0c56e4b9f973e2a0c0a98d4a9a2b2e7c68a8a8296a735d4137853d16a52e6e66a8e4520ae30b4727cb9b1c9d3cde8168da31a4a3cdc5a68b4b15ee452c600907915622abc6ab8cfb182941e679b8b7f22c6363c8168da320f234946af8fd718522d345a58af7229630042508c091c36450c5eb8e0f0bca37b44e980d705462bcc65d8601049a33ec6ab90191b2a14f48648f4f09da443c83f90811b3641ac6938b77191a31cc6aa8cd5198a1c2c1be8d13163631348a88f411ee6003c3c78cad1ca636d46668c6b1cea33747098cf3045e0cbc5d38b9295e737b479b8b7f205a368c83c8d251abe3f5c6148b4d16962bdc8a58c0122862f5c8b18a6b1512383c60a909f15e6176c7968da318123a348b58f4e9e5b355c62a8e0d1e5a3d3c2768f2b217d406612686011976274c5bf84a122862f5c80c8f4f09da443c83f90811b3641ac6938b77191a35544038987020e1c2c62691511c26304280cc9d316fe315c4be90191fe6355465f83c119263b7c1be8dc717953cae06890431832394a6f6cf3716fe458c8168da320f234946af8fd7169a2d2c57b914b18021284604914317ae383c6f68bdf16fe368c8a18bd71512458c7958b7f1852450c0c58f611e9e13b43a58c991c9a374c7c8800b147a0db46fc8c171c823ddc7298bed116631f45468d55153a3fba795cd5718aa38347a784ed0e963cb47c28af31e56394c0078c17208642fa6f6cc150c02093467d8d571bda30a470d914314d6292c5448c5712fa3cb46e1824d0c022dfc250914317ae3cac7298701001e341468984d91a362d0476f8c85190e008c6aa8c112032135c8848e2d1636335c84c83d909323adc5ac8f7a9b87370c6ca4ded9e9e42046cd906b1a4e35541be8d13189a3dcc0078f2d1ca63cac85f822f065e2e9c5c94dc39b86172c30383011bd933ee0c58cfa9f0b31546148a6b0a7a3d640a68adc9e57034485f4f2d985229ac12889b31e5a3cac7c28dd11ff9383662a8c2914d625f47068fb522023fcc79880a70c3e44946dd88f49ec3062c5bf8d8f1852302470d914314d62d0c7b08bd31c3630a462d914317ae29ac6c18c291c3629ac8938ae9199a0fcc6bd87231c42022401d8d58a24f365429e8e5b224d360e6c18c2914d603442358e211b123f145cf4d839b2a14f47ac814d15b92f4e7298a3f039a340c7a28d0721fa) (ReplayFast.packedGroup 6 0x323a5cccb9916fa35dc6bc85d31b9e357c5318c2518622acc79b8d251b5a35046a18da31ace2f8c6488271178e35d46948f991a2639045fa9027212e2b0c3278b1f19ba3b446718f210c9e298c55986ff1f6e2f3c76b8e770ee6146c3058f3a9e433d647908c21140a3cbc76b8e77159a1fac1a18d511f154466503904b176644646e78d791abe174c6048dcf1abe36b47cc8be299a72c5c69a8edc973331446bc85d31b9e357c5318c2518622acc6928dad1b46359c6ba8d2917ea2b0c3278b991d2a25fc3e68cd31eb23c846108a05071e3cbc76b90030fd62bfc7c54cd3984a31443278b991d2a25fc8188ef31586298c5598cd30e4e281402f8fbb1c59354657f8fde9f6f1cb46a88fb699a7298c6128cd29cd73a7471f9145156640ac6bb8a750ac2048c7358e3f228a45bc3968d511e6e2b342f28ba11ab939ae503904b176606c481c91531af237946d18d5f0ba635d46d68be31f321f745158e6b0876181c7ae8f6b1eda39a4705890309d62c145d290009cd7301c70a8c37203e1acc7058e6b0a42399a7cccc9716fa35046a18271178e3e646898c6e97ab317c6f74fb78bca2e846ae4e9d9c7e45148158d771d3a3edc74e902b1aee373c6af8c091aee35e42e98dcf1c7e45145318c251862331c5598f3717aa35dc6bc85d31b9e408c65e8fdd1e1e2ce471f8bb3150e2d1c5be8b8f14c630948268f27150a36b47de86c917c6330c89e8c79192e180427a8b970e160df46a78d131e8634445db8f711a16118451e8e0109261f2c61f8b571ad62e5408e8d911dea3c947534fdd9abe368c69250239c7e2ecc6e78d771af2174c6af8dad1a822f8c27a902297ab2f546288fdd158642143278dad1e1e2f8c70d8ee5192e2df42308d8d1a9e3e22772cee50c9e2b0c6288a63184a30c46638ab315ca1cb41198f291dae39dc74a80b50fd621e479a8aff15aa3cca572cd510bca2b345d08d5c9dcb3c7c7ac8f21184214546a88a050eea137c79785e5227a3b5c73b8e95016a1fe43f58ee51b623e2c5728ae71aba369c31e80231d413f767ee8bf49f6f281c8258bb31b9e35e46af85d322322f5460451198b162acc7ee8bf50c9e308c6fb91191f6e017a799d003200a3f0c1c74ea1a0623a547e68cd50b0a3a827c4cbc70736403a5eacdcf1abe36b45ea8be29d3b38fc8a28ab3205635dc53a856102463a7471f91451e6e45bc3968d510bca2b345d08d5c9d3b281c8258bb3036240e48a98d791bca357c2e98dad17c62f5462887dd14563a7421d8f5d1eda2b845f24e9d9c2a301c61b8e9d0d663e24799875101fd3cce7058e6b00863ccc5658e6707f62a8c2cc84b903ba2c1c8004bd596fa35046a1827117a940ae6bb902b1aee2c248148f4f207a3c3c6bc8d2f0ba637948518f511c7e45145fe8f511c7e41347a78fd71abe35dc6bc85d31e6e29d40918c3b17f2406c54b8a9315321f045d98fc702a635442f28acd174235727e3cb3916fa2e3c71a8d431a82324487e834500161bec51e8d071ed239047228fc7185a361c5318b39155e1cb440d86331e3e44f466181cb0a5e402466e8ad715b62b6470281dd19aa2a847818c7b211636f427f8fcc9f8f35442f28fc70f76405463e8bc1163940ae8158d7722e233e48338d7719f23f3c67c8d771e6e2bdc7eb8d791e1e35d46af85d3214634ac5fe4fcf9fba358c53a8a791f9e23d40a68f830e4e24d46bc85d31b5a359c82e8b47168a38f46d18d7514fa2abc52b90a305be06a40d88f6d1e1638442b08e670a4243127e7caaf1ba9419e6048d5f1fad40ae7a7903d1aea35e42e990a31ea238fc8a28fdd1ea238fc8268f0f155e3cdc53a8bf920362ce4531902b02a605347c18d5120ce1c9c2f28e451a6e31d44bc8ccd1d920a145668fcea0572abc80e4fcf9f9e35725ddcf0d1c8934ae6128b7d18b629d46958b391776054c47a814d1f0635447ae89350bca37bc66a87cd12fe39147e38c7512f2404c6528d9d0df640ac87e8d5d1a8219dc37f853912863a747c98c39154e30ca5ddcc5b155e2b728b8ce3f228a41348b88bbb205e316c557915d15b940be5038bb317ea35e42e98bfc977738fc8b88c5b177640bc8b74bbb8246158471f8aaf140e412c5d9905f035206c481c88f51f06368c7b68727126a35d473385211c2931ee63d8bbb1f5530ee5578a75024636b46b38fd92036298c76b872d0e4e28146a88f830bca40bc61d8c3d1eb22a7c5d08d5c953f2abc54f8ad315aa40240f98e26a05f1c9c7c18aaf15b929e653c8a7f205e4082604cd251af237927eecfdd17f940a679b902902a635442f28acd17423572814cc5b155e2b725fecd291b5a359a74ec7dd1d39457647a8f830e4e45bc5425171a2e245748254b099c363c3c81e8e1b1e1e368c5848bfd18b6386c7878d35162e358c6e791452296158471e90db0e4e3e0c7284b099a4a357a79bcbaf1e6d31a65368c29213d2bae5758c6898330c7459a8c7101a2201c6018c191d452d3e59b83071ddd3c1659b8f04a1832afc5f090c11ff92c5666a80fd1ae13cfe4d682cf1e7d3f4e44b90c4a1ff2cd45c290fe96272c4c7e98cf8989b313458a4fd39fa629d48a94acb8ac2437287bcabd14d630a420b903f1e3d4546626915096a32d4458f90f69c1b2ac47064f119a4a3052697cd2f1e9d3cde5e68f369b732cd48a74e43a1fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2a046a0515797be274c8ab511596721eec88a4f0d98e235dc5038a631aea09bc7e48f0d20213b9664c8b7d18e2328c63c86011a3a1c2c5e28bbf1e9940463dd8b391aee35e45878ca5202206147728f0f1c8a08547ff8c9d193237947884ee59aae368c5af8f1097bf2f7c7ae4e1b8fba14e45f24f259d162b847424ea7971a3caa6c8ca3d18363b1a84ecb890bb631d43ef909c9d23368c6924a998a5e386273cce7915323a425abcb8919d93dc65bf874b0fbe2cd47754d0d902e34326decab71cd12c067668b011d152eb66cc902694ab2eb452a4f379b7a3cda74ecbad1d3929e65d68a789c4b2eb47124fe3975a3f8a5d1cbad174534ce5d68d3298132eb4604502b975a40aa57bcbad15ed354e5d68d52a10b2eb48425147975a451a81ecbad207942565d690949a8f2eb46a34f7f975a3dfa528cbad14a135e65d68d7898db2eb46364f47975a3d1a830cbad20c1368e5d68da29aaf2eb46ab4dc9975a37225dbd02d176544f66af8c0a9c5f1f7c7e48d750bb638ba542d0651a81426615590989fbb31d4074909ca0472f147a64c6f899205a465090f89deb22c45588a5b1fea3d3c624816921f132064518e88a05b33e48a287df19f23d3c8169144a22b31c488a8d1c9a172cdc8a74f75966e2dfc2158307169e1c0451f81cd18263dd46858d11190223445bc8b950a2e1b5c0958ed916523bd2782c5db1e09399e3d18e52a2932dfc59b91489cd339a462a8ff8974b13b482150019abe2ed65f48b1295e32e546b54cf5975a425437d8e4ca01b2d0c64c8c7121fa4032782cb7f1e092d765d68b5c97a3105c70550f1856e42c25aecb47168a3dfa824cbad169a2d2c7bf4db789da36da769cbad175e2d345a58a511b8e2f145e0833d068a0f0476950b3985209448594c7f975a12841268a89193a38a468d8d571a2635d40078c7ea1373cdc5d48ba1213538b65f18fd719f238b45d99152a0373f647a88f4f20363b748244b5b97f23d445d94ebf94ee29f47054acd97122b3475f8b5b16ba43c47764acd8b6e1ca46fc8b6d975a42542ed84a11de22db47294aef95de2b345e84b19975a35e2704d145216a38245878b1917e633d2577c6ed15de2bc45e48bcd215935a65a58b451ad242d2665cbb5199536066c08f36960b2f7c7ae4bfb9cd220bc5fd4e2d97c638b47eb8b4d169633e47e04e0ba0422ecc5fa8d2917d32d345a58fc0a0e7281c8108edd176641ca84dcbe9213539a60a98bdf1eb93ffe5d68c711a8e3ffc81a4f6d9fae33e48a24f6b940e3b745d98b129dbb2d345a58edc9ebb3cdc5d08ba91b03360484d4fcd98ba022c6f74a7395de2bc485651658bb6459285cc8bf217134e65d68c85167634e47a34b338f1e30ac6da4d6594c63592721cb7d04ce390a795c74b1e5536de5be8db69a1b336c6864fb9908a21a47dc4c13849a2dfc6094e2f9966338471750d197020cfc8684efd94ca425a8a8cab122a144b664e8b85225938ee71d8efc976b2ed45998a72972b2ed45998b9497d32fa42f24d819b02179258dcfcd163534064bf8e14a1cf2ac48735121970a44826cbccbb1b2d34ee6728d3a9c470eac711509d966a42727c5c9d91f153cbe5be8f2ea1ff0c1c87f502d98e240b2841cb39210533fe5c28cfe9c7f38fc6805149894245228afcb8922bd443e5c2910ea08f2ad48234dfd956637f284bcc2b212d294e5c48cec9f331ab47cc4f2195823c82747c5df1d1d44de6159136a03b2abc80e4b9796f62e5a89dca6722753c2655a8f08a2272e1c88951298a5e44a286cc8a721b1414e62d8adc9a372e1468d4c4d95623132870cb8321c1403e5c1900e97e3298c5f850fd96fa43f280dcfd52035418e55b9062a04f2e0c8134b139626414a7eacfd514a5412e71f904a976738fc5d94e1796f62dfc70b50b5a16a33e26aece2d22a636b45f14e2d94ea36b45f18dcea2332b9c88c4fd19a0615746cf4f37975a3cda5e3c56f178d33de62c819719ed3f567a88a7714fa3f545a18fd09f7744fc6d850eb88b243aa7c5c7e30ba23a1a6a8c76d1cf93cbe0c58b370cca457a610cc591fe92f1e4f08bc69b97372c75e4f3b914639126edc18f1cf92fee7db8be2952b2a545498f22981f2abc29790089c13303c7044bd197a22fea78acbd11e292d565e88b549fa3303c7e84f1797a23c5a7a4cbd11e913f566ed8fd4979f2f44284509f94d6427a7dbcc55156e3fe2891cc5d22453a3e5318c571d1d3c8653183431ced391e5dc8e46a1db2b9c8764daf993236ba671c2671fe12a065578a809da32fcc71e50978e9e44da7ccc60505d237fa68cc7df1a312f1e64e8fe89f7b0ba44998dfe9e4f09c458e504d82da434a5cccc9b0d7633b288ccab50db2411a8a2ce3f228934ce67c8c091abe3f5a714cdcf1fae2d345a58cf914a638a46998cfb180139ae53f8a7514fa3f5c8a98cf91c52459c5d94e2594fe29f43ee8c07186e309480f8e249b7b2e845668dbc94ab2cdc59a8fc91fc742146d1903897472c5c69a8c012296368c6b14ddb9452303e3f08d67181e2e8c6ed4a5394a6293c5038a551fc53a768158d771c7e451474e8e6b223239ac74e902b1aee373c6af8c091aee38fc8a28b991b9e38fc8268a8716722e3c6bb8d790ba6357c5318c251e4e34946d68fbd1b462f8c7878d7518f2325c1b88e4518ea25e48098bc5177e) (q (ReplayFast.packedGroup 6 0x35dc5fd8b89171a2f6c84d85450eda27645888abf1ed92fee5d78bfb175e32848ab8a0717822efc4178b8520ba38cc38480071bf235bc69f912d167a3dfa5fdcca122ae281c57783e51aee43a45ed8709000e15146b78b111806357c6bc8c090ba636b4716858717f52c6658c8b0510fe2f045df8aab1aa22ebc5558a0715de0f946bb8b050e5a1c242a28d471e662c446af8d790ba636b46b38e0914ce09bc69b8e771c16105c5be8c089aa33b1c7198cdd012a339c84d8ae91aa12c6658c8709000e15146a38f331b662c446af8d790ba636b46b38e0914ce09bc5cc8c09157a41bc73b4b19975e2bbc1f28d77160a21fc5e08bbf1d8e38cc66e809519ce1aec84d8ae90eda2afc73e8ac1163245146f28d629edb30246af4c0398062cec7514bdb99422f045df905d1c654286850909a98072ebc6fc8c6d225b2cb45978eeaa0bb2c1443f8ce7106e426c574876d13b22ad473e5157960a455c86350e997822efc8744b6b975e36b46b38bc5177e2e9c5d08ea3107606146fc8d991f4e2da47a68b6b16e6328c8a9905d17c645148968c030f462f6a5b4cbaf18f22da45b78e2d17c63c0c7b65157975e331c57783e51aee35e42e98dad1ace455c6178bc9179a3e145768c2d1c1a3c3c7228b03194243dc82e8ec122a62fd46208baf04de2bbc1f28d771af2174c6d68d670a7a29ac6188b050e5a423c5598b631c1634a45528d9b17c53b065df8bc3174245147608ca117822efc5d38ba1117e12c408c8fa71ade3ec2760cec11d8a3adc792cca117822efc5d38ba103f20eec6b78faf1f633ec47518ec71c6620bc04a8ee0a1ef2ebc0748d9f117e12c46b78ffe9c1b30f45818b0502a6383489490f69f0b30f45818b0502a63e1461e853d160a0ef41bf8c4501ae3c9400e8c2d185e455c6638aef07ca2f045df8bc3174239146968f2b04de35247398db1198a2b841e48e311d5e339c04786571afe3e8c68183ed1d8a3bdc6554f2b987a2c140a99129175e30f429e8b05077a0dfc62280d71e4a00745778d2d07ca30b47228c2f22ae2c0c6bb8d790ba636b46b38cc7177e2f0c5d08f2b01d2454c82e8be3228a32744178ea3107606147d18d031d6e3b127c2cf0f1c1a44a487b4e0d975e2c0c6d18d251abe302c582872d15662d8a75bc55d19553cae58283bd01ae2bbc1f28bc11786367c1dc8d031afe1ca47958ccd03de383475b4f2b9ce633142e88eaf1c1b0f246d851578a7a2f245e68b0506fe035c66a82f515da0ef48ab8c45187a3c928abd0c7160943de5d78b171a6a368c57b914b1e2234948a28c011abe36e48a94b0398d22c12874cb990d7643a451e50bd975e001c6b787091e6613b469f4abf97922f34582887f15d22afc85e8e7d1606378e0f090aca2b32f245e68aed22b2378a778c4ed094234fc41d89251bf22f7c1838b371de12f7e6cd8ed3175e281c57783e51aee35e42e98bdf08e6274c5448b4321ee455c57783e51aee35e42e990dea2af2dfc8a98fd7185229a48ab8b7f140e2bbc1f28d771af22f245e68a7317be2a247068bdf02a638d2706cd551b4637947e490b31c1a3cac5588f849e573cdc7a78d7509da3caa8abcc151e2235046048da322ae45447878fc9211a2a4479b84ed0e963f3c29e90671a7e20ec6fc8e531cce33346ef909a9f9f2bbc1f28d7717be274c6928c091b4645446ba8f2b1e6d419e57783e517422ea46c08cd505ea08545ec8e44a1ef281c57783e51aee35e42e990df175e2bbc1f28d771af2174c5ef81531686454c7eb8cf9228a45c460a8e351aaa368c6f290f71f9145c66a08c09082e455a6f5cbaf18622f7c39691531fae2b0c5348cf9228a37ac5598f350fd63b5a63ec933143642b280acd790ba6437a82bcf0f1aee391482b8fc918ce2cca856ccf119dd3d768568f5c94e729cc7ae4de39bc63d72860d0c11eb9397672e8f5c97bb2f747ae516da2da3d72576caed1eb942be8578f5ca1af435c7ae50d5a1aa3d72677ccef1eb9432e04390ca9be307946f8508b9a823052640cc6719013ff662c8abd1ff94476043911ca16f187c63290b697fb3f9c8078bda961f2f7c3968a07161e3f5c6e78cf917fa3d3a6f4c4dd1bd131ee5bd8ede9ebb1bb47ae4f038fbe3baa714ce6b1c512a86533892f1ced2a6e28c8d2c9f832c5c69a8af71f812a4e5498a9b1dad38165b08db91b322b9254bca971ff92b6e71d8a7920952a5e54b8ff49f8f13947624c3ba16637925fed16f2289428e59a90faa053298c3e090dc976b2ecc5da4ce396fa338a83ecc710e963a8a83fc6af20fd379e533826f1bcd39b653387c11cd945063578267228243f2813c6af121e064483e9026964b31c459a8b8919da002c51e8df9182e2c947754b0997be274c52d4ff797be054c5578ff6a1bf357c5ef815321bd2c1e6bc8fd70ba6357c86fcdad21bd2a8e5ef8153155e31747fb4acb971632645658ced147a39045ef815315023554357826717952b2e7ae8bdf02a61bb470190d4a15b02340bb90ac9d432f7c4e98ab118ae25f47948afb1ff930e65ef8153155e414a71cc2e906fe1a8c0188c531c7230e474f4da7969a2d2c5284f33969a2d2c6364f4b96622cb47a54ae596162c3478a4aef97422bba7c4cc7518e62fe2525ca4b1fae33e47b54ed1940e2d345a58ed095df2bbc7ae50119b5a2f7c0a98d5f17c6) (ReplayFast.packedGroup 6 0x32746ab8dbd1e21396657783e51aee35e42e98c95193a4042809cb3920253e9e5e08bc3062e16447584d1d97922f347928aed18e6455c57783e51aee2c141bf8dff21123b348138f0f1f9234748ab8aef07ca35dc6398bc9179a3c945768b0506fe37fc8448ecd204e3f247d38bc9179a39646788cef22ae2bbc1f28d7718e63c945768b0506fe37fc8448ecd204e3f2462e8c5918922c5c43f82151f8e22fc6ce8d991a8a373488c909a9f4f3cdc5ee909b17722c5c6638d451f4e2f245e68f2515da422469d8b049a3b22fc05e8fc702f634b25b9cbc5177e2dbc5b98f809cb32f245e68f2515da2c141bf82e91bfd373657783e51aee35e45c08bb9102e373472c8de5181222848008d1d18293e9e666908721993f1e5df8bc31f8e367a844cbcd1792422258bcbc9179a3c945768c73160a0dfc5778cdd162e2f245e68f2515da31cc6638aef07ca35dc6bc85d31b5a359c58289d3178a2efc5d38ba1117e12c46fc8d991f4e2fbc63c8c9d22623e048008b8f16e637948ac912116b92c5e58b8cd5042a05ec79b8c7d1bfe02f46968f0f204e42247664b17975e3c946399157198e2bbc1f28d77177e2e9c5e18ba11b3e3b142728cab1f9207e41dd8311162e34d46a78faf14a244c45f7508998ca422467750279b4640046248c5918a631746ab8d55204e3c4263ecbcd179231f2793caef07ca35dc6bc85d3178a2f046a08d431e4d3c965d78c7322ae331c57783e51aee35e42e98dad1ace3f647858bc9179a2f045df8bc31742328409e8e3d1d8e38cc66e8ce7012a426c5ee8ab51e6e43dc35d8f25175e2efc650813d1782331c6398e3d1c662f245e68ec719ba025484d8bdd1e6e43dc6738aef07ca35dc6bc85d31b5a359c582887f0e5a2e9c5d08d991f4e3b845bd8b611e6642d4760834322713c9645f8d9f1d8a15746558fc91e4a41848a38fe29c7b2efc5e18ba10e1215147d18d031b3e3b142728caaa2af331c57783e5179a2f248ab8f371c7a318c5768e832002368c5558f0f19ba2b8a555cbaf1d062f245e691571e6e318c5768ca11c7a10cc6638aef07ca35dc6bc85d31b5a359c582887f178a2f045df8da31e1e3914639813d15563a0c5e48bcd22ae3cdc6318aed1942331c582887f17822efc639813d20163f947198ce7012a4282555d00b1fca38cc71681e519ce31e4555909b15d22afc73e8de515822e3c78d8dab1a8e3ccc19c8e09105e300a800cbaf1ac634945d990009fcb2ebc5e48bbf17861c242a28d471a063d146cf8ec506423f92716cbaf15de0f946bb8d790ba636b47164e839d062f245e691571e6e318c57690b31c7a331c57783e519ba161c60a8d251b462b8c7874e83975e2f245e691571e6e318c57690b315de0f946bb8a071af2174c6d68ca108662c145e08bc31d0633541a4909f182a2f8c6928da31e1e34b478089db16463ab4634808f0eb2454c6b78ffe9e0333545e48bcd22ae3cdc6318aed194238f46638aef07ca2efc5e18ba11c8a3c04639883b1f7a0612741d1571e6e281c29e8433160a035c7414ae39c8a31cc805cca117822efc5e18ba1027a3b1c3848fbd0a89427e29e8b0501ae054c84f8c3d20162b8c7394fbd9f46340c6cf8ec5064232aa631cbc9179a2c141bf8c630ca633bc67883bd1f7942ce8ab8f371556243c64e843317922f34582887f15de2f045e190b319ba079484d8ae921ae2afc73e8ac11d022b7c1a48e751e1e34b478089db107624946cc8d7f1fd62cac7564e75975e243c57b8d57228a3e447024adfa2ae3cdc8598cdd17922f340f2909b21ae281c582887f086634f429e80d715be39d2740d1571e6e335474050b3975e455c79b8aab121e32745038e3d08662c144b18aef07ca2f045df8fe91b321c247638e9b19aa014c09e8ce7163639147878da31a4a357c74089d921360cb46ab90b31816120415b8e969d03281c29e8433160a035c7414aab88662f245e68b0510fe2aac5c3909b15d2435c4ec8e7c9f832ebc7e04e3d92ae455c79b8567160a10cc06b8e3d208a2c1271ece3d104a3a028abcbaf15de0f945e48bcd160a035c8ab8b1919aa0bd410a8aed077a38f452588251abe34946d18f0f1c8a255c7424b19975e455c5038cc715de0f946bb8bc9179a2c1415180d713a6054c58c8aed077a35e42e98dad1d7e32cc71e8a4b104a357c6928da31e1e41247168c9d105e2ccc5df8bc3174231cc7ca883b030a3e8c6818fd119563b12599ce4512ae319c24a8e75166633343b68b6b213630bc6be90eb19ae33bc6d78cf119ee2fca75fcbaf16322bbc1f28d771af2174c6d68d671fb23c2c8ab8a071da22f445f98c99175e455c5e48bcd160a2c645768a0715de0f946bb8d790ba636b46b38fd91e163b445e88bf304de3afc1de80d72096358c53c8d691b4633a478788251ce6255c67a8e45216a31cc87b504b975e455c5828aef07ca35dc6bc85d31b5a359c7ec8f0b1da21cb46f3904aa0930ef462e86eb201538f65d78aef07ca35dc56dcd790ba636b46b38fd91e16281c75f8ada97e72ebc57783e51aee30246998d5f1ed52f465e48bcd15da2c144e9915917a13b465d78a07228a3b446b48e0917e62d1c71e4bd1975e316455e8ffd152e2f425aecbaf16ba4124704906f1ff92c665d79157140e2bbc1f28d77160a1cb46508b19175e455c5038aef07ca))) (q (q (ReplayFast.packedGroup 6 0x41fe00587091c9241fc66e83bd1d8e2bb2883cf4d1b521c2c37d8d471fce39245898e0919ba357c83f8d4099db2ebc77f8d19171e455c5bd8c9d18f22bbc1f28d771af2174c6d68d67178a2efc7f58dc90e16344c7a6800f167631c478b8fe3216a3d2c7e48bb919da426a83fcb0506fe42c484d90d518ce323e24a8c531d9942c643f872d22730d0c89c4c2b96f632745e28bc104e2099c58e8dc706da380277fd15716f6327458b8aef07ca35dc6bc85d31b5a359c58289d3189a3bfc79b8c2b151242c42448c8f04e241fc6af8d251b463f248838baf193a31e45a38ca3168a31c488a8c6d1b51441e7048b37060e441a647cc9d18f22bbc1f28d771af2174c5e28bbf1aaa35046d18d5f1f922c4c6518c710f76323c8094c2b975e3bfc79b8b0513a62c5c8ab8c4d1e4a2bbc1f28d771af2174c6158baf22ae2bbc1f28d771af2174c6d68d6704e237cc5d7915704e2327457783e51aee35e42e98dad1ace3f647858b05178a2f0457c8baf15622c5c57783e51aee35e42e98dad1ace2c144e9872d04fe11146cc9131212a351c705906f14ca416a57ccdfb1daa382c59e8af89be737cc5d78271193a2bbc1f28d771af2174c6d68d67178a2f046fd8b1d1c16124c19e8a871c1229548874c2b9aaa35046d18d5f1e1e3f247eb8dcf1816391467c8c2b1ed62fa41b88beea0ff2ebc7eb8b1319f231c483f8bb29dff2f245e68b0513a62c5c6268ab116f63274792887f21e23bfc1388b951f46211427c827f1cba3fec6cc909103ca065466e8d3d21352e565d78b0513a62c5c8788ab1193a2bbc1f28d771af2174c6d68d6704e237cc7d14eff95de0f946bb8d790ba635546a08da31abe3c3c868cd0d1c8937ce13f84451b3244c46f990951a8e38227d1cbaf15de0f946bb8d790ba636b46b38b0513a62f145e08dfb163a382c65f82511ff534365d78b051fae302c67c82511ed629a489b4d19975e455c5bd8f2515de0f946bb8d791aae30246f28d3317e63c3c7e48d5f20023914898890f06e230b4689800f19da426c5f78f371eb234648a24f59975e30b41b88b051dfa302c5318f59140a37f25f7c60116f62c1488a915314d23c7a6fdcbc517821abc76a4ced962e2f245e68b0510fe27645ee8f37183e27f48a283431a792c5e57783e51aee35e45e68bc917822efc6738b172136435c6de8f3715da0bd46508e330e12001c6cc8db31bc633b45bd9131173237948004ced962e426c6f18bbf17922f346de8aed1942339c5e090d71e6e0bd471980071b663bec5be8cec9bc72f345e4884b1bc52c5e5d78ce71e4a455c6638aef07ca35dc5e48bcd160a2f145e08bbf17422e0458b8f0f1f922ee46fd8bef194243346768efb215e3cdc40b82f51a1a38cc38480071f3a35147d18fa51efa434477f8ca9172a22843e58d6b11a22c745378b37202a3f5c8a98cf91d0e430a5f7cdfb22ae2bbc1f28d77162e3f245c08ce7198e2f345e48aed22b231f479b8bef1b66392477d4bef974e2e840c182eb17de391a743c417228943366508aef07ca3c3c8ab8d771f92331c58280d717822efc0058a3d1a8a306c8688e331d3636c466a82f500a6337479b8d2d219a08fc7434efb95de0f946bb8c0915f630526fdd15715de0f946bb8b171f922ee47928f0f1c8a339c6638bc9179a2c141518ba1193a37ec5c08bc1177e079474d87091b32351477d4dfb95da45646338c7d092a3cdc40b8dfb140e44c41b88c2d0e16353c6da8f411e8634441758cd7195243445784dfb975e327463c8b8115de0f946bb8d79178a2efc8008de5171e376464790e116761bec7a58f469df742444508efa962f339c5e68bc917822efc6d1900115f63c4464e91311b322c5c5d78da320022bec7888601170237ec68e8baf1b4640044878d9b1b920bd48ac8d569a3b44547f14dfb975e368c6928d5f1ac6334c8ab8b811e4a2bbc1f28b051bf639141b88c2d1a3a2ebc57783e51e4a455c6fd8e451b4640045e68bc905ea2bb48ac83bd1602355c6388acb1fc6354c7884d1d9a3a33747344d1d975e368c6b18cd3185a0dc46928d5f19ce2c147348da320022f345e48bc1177e0ef42c38aed1e2232847198da520a92c5e3848f3718fa2bb40f28e9a95f72c140a9901c9cd339a4638915314d23c7a734cda32002339c5e68bc917822efc5808aed194238cc38480071b3236cc8988b991e22355c5578e6896032ebc6d18d6319a630b41b88bc9179a2c141bf82a318ce409c24a8b011b6a33c457d8cee9e4b2ebc8ab8aef07ca35dc5e68bc918e63c945768b17077a3474673915918fa3cdc10a8dbd213643dc6b98fc6a1ef3f246d190f71aae40047f18d9b15963c4268ecbaf17922f347928aed160a054c68e8cd50ca63cdc88f8bc9179a3c945768d1d0ca63cdc00e8cd518e6455c57783e51aee2f145df8f0f1f9234b47e3855d09620ee46ce8d7f1f4e404c5898e591f3e2dc45ba8f809f3f31cc68e8cd522ae2bbc1f28d771f923f1c2588bc9179a3c9457686531e6e00747878d2d077235fc7d3855d1b3a404c5898e5916e6357c6928d6f117e3e7c08c8cc71af2174c58289d31f2a3af459e8b1f007e2d5470b90111a822cc463c8c4d16f22e3c6f2511f9b46400487b8fe31b36447c7884d739c8e35cc08c4dbd979a2f2430286d92159391e5c08e46a1ef368c63990f71932) (ReplayFast.packedGroup 6 0x3b5464a8bc9179a2c140a98e351dfe2bbc1f28d771a4a368c6ba8801155e35e42e98bc517822efc6a18b7d1546371c1b68e0095472c7465c9009154643f466e8d9115d93b566a58c08962f437c5578eff15de0f946bb8d251b4635d45828153192a2c5c65c8ed520122a8c7be80071b66338c86a803b21353b5658b8aef07ca35dc6048cb9160a054c8314ae797922f345828dbd208e2b9c6778cf10d5a38e2823cdbd160a21fc8234c199b7a2c1443f8ae9208d452e58289d322b231325fbcaef07ca35dc58289d317062e1c604909b1bc631325f3ceff15de0f946bb8d251b4635d45f38b7b1b492f9e5d78eff15de0f946bb8d251b4635d46bc85d31b5a359c5e48bcd160a274c5768b7b1a3e2f9c77f8aef07ca35dc6928da31aea27845fb8271175e0df46e3870b1dfe2bbc1f28d771a4a368c6ba8d1f2296306464e8d790ba636b46b38bc517823b5459e8f47168e38245e88c2b18112fde1388bf697cf3cdc63e8c2b18122ac462c8a9717ce382a68fcc9d03223b7c68f8dfaa2972ebc4f08c9d169a2d2c4138dbf1076366476f8c6c98332ebc77f8aef07ca35dc6928da31aea278464e8d790ba62f245e68b0513a62e146d28aed18322ebc77f8aef07ca35dc6928da31aea27846e48bc9179a3bfc57783e51aee34946d18d75170a369457689e1193a31e47878d790ba62c141bf914b171e2f145df883b030a305c6fc8f4d225a2cec6388f16a29737148a58e45100e27d479b8d2d18fa3ccc6158d40a2972ebc5c289e1193a2bbc1f28d771af2174c6d68d67206a34fc85a8b3d2296420400781cd1a26341c5fb839b1c0142065c289e1225a38146004c1998122ac462c915919ee2a5c6268cf11a8233bc60c8baf160a274c5c28aef07ca35dc6bc85d31b5a359c5f38e0b2102381260ccf37100e30645fa8ef1104e36fc6d3892497eb2ebc57783e51aee35e42e98dad1ace2c146948bf5216e3f2452a82711bd13cce6298789190136964f08c9d17822efc34588ab1d8e36947f44f7d955e2f245e68b0502a62f045df900915463374576868b1d8d407658281531c052c5e5e48bcd160a054c58b8c95197a3bfc57783e51aee34946d18d751af2174c5e28bc1177e1a2c80e8c95178a2f0438480071efa35bc58e8dfb04ce2ebc7998aef07ca35dc6bc85d31b5a359c6a390b5197e2abc58289d3181231547f9866d20de300c8a2501d9d8e337454c8c091a862df458e8dc706da380258bce0315d92a665578b0502a6315454c4eff95de0f946bb8d790ba636b458281531dfe2c5c80e8be2962f2ebc58b8eff1e4a2bbc1f28b051fae33e47b58afb1c5a3c443a58da3228a3c3c5318bba962f3bfc58b8aef07ca35dc6bc85d3160a274c8948eff15de0f946bb8d790ba636b4883900d1b022ebc5d48c8b001637e48838bbf19322e3c5e2900d1e9a2dbc77f8f2522ae2bbc1f28d77194a351c68c9065140e3dc47878fc9202a39143dd8fd71e6e33e47ac91449b03360457d8be2a2533bec6269129182a38b46a08345192a33b46fd8c711b8e24947b74ced9dfe44a47168a0715de0f947928c151a4a368c7878e4506e235dc6bc85d31b5a2f8c582915314d230a478f5129960a054c62a91289b032ebc5898db716212ea65d79107177e32645c78bc5201a3d345b78eff162e3c948ab8aef07ca35dc582896317422ea46c0818b04ce33b480a8ca51fae373c5888d1919ae33e45038f0f1f9239143dd8c2d06e23cdc7ac8567228a2f6473c8b25065a144c84d500d975e2df46608eff198e2bbc1f28d77160a1cb451f877b030a1c2c37d8e4d1916099c1cd8ced202a40347eb8dcf140e3dc467c8afb228a349c5598a631bfa34dc7868f3699172df464c8e00a20f2df464c8eff18e233b488391571dfe31c46768b7d19322bbc1f28d77179a2f2468c8fc9191627641de909b15da43548668ff099172ebc6388b3b185e322c5be8b8f1dfe3c9457783e51aee35e42e98dad160a323c6638ba11e4a3d046548d111e8631c459d915716fa32645e48bcd17ba3cdc6eb800b06da37e460f8cf516162d546e98f91025600b44598af099eb2ebc6388b1715de0f946bb8d790ba636b46b38b0519ea42c47044c8fa1362ee47a58f491e8e2a245038afb182a2f8c6928c0b1b4629a47878f191c89441e37d8e0099db2bbc1f28d770316099c80a8b129a33368c57d8f109dff2ebc58b915715de0f946bb8d790ba636b46b38b0510fe2f145df8c79193a2dec77f8d19171e33b43008565073633d45d18fc9220e323c5988f4d16763d1c5968f4b22be2ab45dc8e0921362acc4ec83431cf92cc677f8d1919da32741cd8b7b0df6375a883cbaf18e2351c6d44c8f975e33b42388aef07ca3c9477f8d190c0233d45d18f0f1c8a0e6c6158b8f16f6327463c8b171aee35e42e98bc9179a2c141bf8bc517822efc5898d5f1a82380437d8a3d1e9a306c24d8ec715da319c1de8c8e99db33b45d78eff1a3230ac5c78b7b193a31e458b8f2515de0f946bb8d790ba636b46b38bc5177e243c4178cf517463c3c7229107175e2bbc1f28f2522ae3bfc68c890f19ea2e8c7878e451aee3f244178c2b171e2dec64e8b171af2174c6d68d67179a2f245e08bbf167631c424d8b13216a38246af914b1a8230045988b2d20fe2dec63c8b0510fe1cb46cc8fab1fce2ee466e91392135)) (q (ReplayFast.packedGroup 6 0x34b47878d569b5336646d44a99975e2c5c7eb8cf9176a41c456b909b1dfe2bbc1f28d77160a0dfc589915309da2a645d78b171fae33e45da84ed15ae426c77f8aef07ca35dc5828153171627c4724800b147a366460b8e2b174a34fc8a28d751642349c62e8ab915b92a6654c8ba51d4e20ec0c28925228a35146818bdf20ea3ff46ab8c091e1e34b472280bd18ce37fc7458ce718ba444c60a4ffd99ca2c144e99159082e3ff254ccce515de0f946bb8b0506fe36546ba8d2d1aae02f48ac8dfe9fd73394582837f18b245647664dcb9aaa347c788502799ca2b5c84d8b0506fe409c7668ce722b2355c64c8b8b1b963922838ceff15de0f946bb880720e20cbc6ca8d7518ce34b405e8fc11b46339456b909b160a0dfc6ff8e8b19ce45646248c5318ba409c6ab8d551e22126c5c58e490322002c6cc8fea95af3bfc5e48bcd160a0dfc5778ad715322bb46de8ef119aa37fc5d98baf1de233545e48bcd15322bb456b8b171fae33e465b8b0522da45145bf90ed160a0dfc7cc50ed99e233bc87690d919ae2edc8a94bb39e6e201c1978d95017a34b2778cbaf17922f3454c8aed1b7a2c5c7eb8cf9196e2bbc1f28d771af22c144e98ef11626373c6388bb3158245143a58f3f175e2c5c7788b131fae33e4560914517661d2c6e78bc9179a2a645768dbd19c23bfc65b8aef07ca35dc58289d3174e2e8455a8db916fe1f7c7b8902d1fba28fc00787bb1e82305c6c68f9b194e41f469f8ee7189232645948a971d56376a79fcf3716fe3dc481690f1001e335c60b90ed20fa3dbc6778c9919e2379432283df1e7e35526edcd751aad2b065d78b171fae33e47788b131766373c5e48bcd15322bb46de8ad715de0f946bb8d790ba62c1443f81531582448c6ed916d15ce3cdc8308c991dca45048455061975e2c5c7eb8cf917663bfc57783e51aee2c144e990611aea3f240b48ef51886302464e8c149de32ebc5e48bcd15ae2c5c7eb8cf91de23cdc5a18baf1de22c5c7eb8cf917d22f245e68a9919c238ac19c89251a0e3ecc73d8b5722922f7a5a1d16d22892d5e64c8b569de32ebc58b8fd719f22fa47788baf162e2d0c8a98fd719f22fa42768bc9179a2a645768aef07ca35dc6bc85d3160a274c0a98ac12246366c5738c151e223d5c6f284171cb93bc68a2874b1f223bc26edcac115d2376a54ccad7160a054c54c8abb0a5e40226d2cbaf162e3f5c67c8be919421d2c7788b8921d12a665d78a9919422c5c7eb8cf9178a2efc6d28c7916d22ebc6d28a991c0a3cdc6858ca115ae2c5c7eb8cf91dfe2bbc1f28d7717822efc5f4890f217a3b1c71988ab0d7635d455f8d5696d32c4c6518c7117663d3448781852069369654c8e051e6e342c58b8eff15de0f946bb8c151c5a3c446d18d7502d236947168eff15de0f946bb8f111b4635d40b48a991c0a3cdc6858ae919422b5c6bc85d31b5a2c1443f8bc5177e328c6388ea3156a20ec0c28df91e9a27f45b4818f1ab136965898baf15ae2c5c7eb8cf915de0f946bb8f9118122afe7788abf031e4512685cbaf19422c5c7eb8cf91dfe2bbc1f28d771af2174c6858ca1162e3bfc57783e51aee2dec6d28d751f963f0448790f91b362c4a685cc151c5a3c446858da3228a35d47e4816918de2c4c8a984ed1f2236fc8b88ed3124938165d78a9919422b5c58b8fd719f23bfc57783e51aee2f245e68e0517922f3486b8ad7160a21fc57485ff156a39f2702d16d228a2dfc6858da51aea3f2c7e091491c09342e5bf8b171dfe2bbc1f28d771c5a3c446d18d751f92137459b914922ca2c4c0078c1720f92a6656b8eff15de0f946bb8bc9179a2c1443f868b05ea35d479b8da321ae2a647888d0b158240e436990aa9a172ebc58b8fd719f2451477f8aef07ca35dc3458d751f820bd479b8d0b175e2c5c7eb8cf9228a2e1456b85ff157e2fda685cd0b1f952a667e08da315ae2c140a98bc115022a646aa8d57068a1abc7214ad7975e00ec66e8b171dfe2bbc1f28d77179a2f245e08bbf0d5a2bb46508ad719ce435c74d8f370e12001c2a282f51ade2c447ff8b13217a05a44878d751b463c4256bcbaf17922f343568aed156a328456b803b19ba2c5c7eb8cf915de0f946bb8d790ba62f045df914f175e328458b8fd719f22c1443f8bc1177e2ba45ce8e7f1e6e063c17a91451d8e1c2400385451ade2c447ff8f44a29f453c8a290391d8e1c240038545037636646b78db31622415460a8cc916863b4c726917122a533265d78b171ffe2c4a81cceff15de0f946bb8b050d1604f417a8d951aea391479b8da320c23f0477e8f1116be40e28a7ceff15de0f946bb90230d163f2c6ba8b371b463f048a78f10a0472ebc6508b1717822efc7638709000e15146fc8d6f16223dc47a2ce2b16252fde5d78b171dfe2bbc1f28d771b4a35d47148d5697cf2aec5748b0510fe17fc5ce8ad71cf92c5e5d78eff15de0f946bb8d5f1a4a368c6ba8f0f1af2174c5e68bc9177e2c5c63c8c9d13c22f9c6a08bf71b4a2bb48a58c09171e3724573909b0ade3fa43858d991e8a408c0058b3b18e231cc7a48e451e962ee47e48cc915d6339c8704aeb98ce314c5e48bcd160a0dfc5758cef19e226b46408e891e6e33544e68dae962f2bbc1f28d771abe35e42e98dad17c62c5c57783e51aee35e42e98dad17c6357c582815321be) (ReplayFast.packedGroup 6 0x3c4460a8da31e1e35d45c0880711be27d44008f371c8a34b463e8f3315092e065d78b171b922a1c6058cb71bfe07ec7eb8cf9176a2b5c84d8eff15de0f946bb8d79160a0dfc4e98f0f1aea201c46f89f51e6e39146968c7d1e662e048788de51b95372658b8b13151232dc77f8aef07ca35dc6bc8dc919ca368c6f28f0f1aea201c46f90d11e6d33965d78dc9162e3f5c67c8bb5162613b48a98cb719aa37fc0fd8cdd19ca2b5c84d8f6b1dfe2bbc1f28d7717922f3458282a31e2232745c3890f1fd236646a7883b05e20bac5f68c7320ae2ebc58b8fd719f237fc0fd8f11193a2b5c84d8b87176a243c66e8fe906fa371c5d28ce5160a274c8ac8c4ca0af355c6ba9057100e3be48894dc9975e2c5c5898dff03f63f5c67c8bb51b922ebc58b9153162632dc66a8fd719f23dac77f8aef07ca35dc58282a31e1e35d440388df10023cdc72290571dfa3cbc8a24dc99b463c444878dc8996f2ebc6ff81fb19ba2c5c7eb8cf9176a2b5c84d8eff15de0f946bb8d79160a32dc80e8f111b463c3c6ba8169029e3164589915309da34fc41d8185182e37e46cc8d451b0e2db482091451c8a3bf47fe8f371bca32646e64c59996e37fc0fd8f111b462ebc80e8c591bfe337458b8fd719f22ed456b909b1dfe2bbc1f28d77160a0dfc7878d75029e43d47228c431e6e31f456c8c80988705a459c8c711886420c3dd91111c4540765d78cb7162e3f5c67c8bb515ae426c77f8aef07ca35dc582872d170240747888da319e235d47e4816922623e4441d83391626373c6fc8d071ee239248a289f102462acc7368f36996f2ebc6ff8cdd162e3f5c67c8bb515ae426c64e8b87121e3fa41be8d99107632dc5ef8baf1dfe2bbc1f28d7719ee35d458b8fd719f22ed44878ad721362e1c64e8dff19ba3fa46cc883b196e353c175846105e233945e68bc9029e444c7528ef9165236fa5efcbdf206a2c4a67bcbaf162e3f5c67c8bb5121e2b5c84d8b87193a37fc66e8fe91b3220ec65b837d1b8e32ec6728b0513a6368c5d28d5722b2313265bcbaf1fae33e48988bb49bff2ebc58b8fd719f22ed456b909b1dfe2bbc1f28bc5177e37fc66a8cb718f232745c3890f19ee2e3c898883b030a0ce46cc8f4d1a0e2f1c6398e491b2a39144f888a31e6d33de5d78cf7175e2c5c7eb8cf9176a32dc4878ad721362e1c64e8dff1dfe2bbc1f28d771e1e35d42b78bc70e1636646a78f411076118454d86011b8a15bc66a8aef07ca2e847228ca71146365c4e68f3699ef2b5c84d8cb7170e37fc66a8c5919ca2c5c7eb8cf9176a3bfc57783e51aee2c144e98cf11aae45646268ab119ee355454b8d1f22923f2a54dccd507ca2a6a678cc5919ca2c5c57783e51aee35e458289d31b4637948ac8cef19e12a6e0a790411d4a39143f88a9a996f37fc66a8c5919ca3bfc57783e51aee2c144e98153196e35d46d18f111c322ebc58b8eff15de0f946bb8dff19aa316465b8d751b463f5c67c8f11176a2c140a98c9922822a046aa4e199aae456455b8e19014e308262ccc4918b2314c62e8fac996f32dc58281531c062ebc56b909b17162c5c7eb8cf9176a37fc66a816922620ce46838e49193233045828fad1e22314c6d18f0f1afe31942188e391eb932de6ff8aef07ca35dc6bc8cb7160a054c7014cb79e2237945d78b171fae33e47888da319e233948ac8f0f19aa2ed456b909b196e2bbc1f28b0513a62e048a48a75152e454c55e902d0f7625e479d8f3699df2ac454b9149975e2c5c7eb8cf9176a373c60591491ffa451267bcbaf19ca45645e48bcd160a274c67b4cf1975e33948ac8aef07ca35dc5e48bcd160a274c7e48cf799ee2ac46788a9719de42dc6055131993244c26bfcbaf162e2b5c84d8b8b1bfe33547eb8cf9176a2c141bf8aef17822f0c19c89251a0e35fc7248ce71d3e19bc69689db0fe23ab26ffcbaf162e3f5c67c8bb515de0f946bb8d790ba62c141bf8bc11bfe2ebc6728b171fae33e45da8eff15de0f946bb8b0506fe2f045e190711532276c6c58fa718e2410c4928d7f1d5a1fc46ba8d57204e45647155043975e41c454c8fa718e22c5c7eb8cf9176a276c77f8aef07ca35dc58281531a7e410c75e890f0e9635d462491451b4639447884dff9e6e31f46ff90891fd63b346248c5318ba349c5d78b171fae33e45da8ad721363bfc57783e51aee35e45c3890f175a35d468f8d551bca37245af8b12975b2ebc58b8fd719f22ed44878da31aae35545d28191175a09fa693cf11182a37946a086af068a390a7d6cbaf1f5a2c5c7eb8cf9176a3bfc57783e51aee349c5d78fad162e3f5c67c8bb502d244c2693cd751b46355478886af121e34fa898d0351a7e13b45894fad95ae426c77f8aef07ca35dc6bc85d310760ce46cc8fad1a0e2e946d18de51aea2e2c7008bc71a8630525d2cbaf162e3f5c67c8bb51aaa3c440c88dfa9c5742246ff4fa7975e362c58b8fd719f22ed44ed8eff15de0f946bb8b1322a63e9c3ac8d6f208638ac6ba91451ffa355a6c5cbaf15ae426c58b8c99171627c4724800b147a305c6c58fff1f4e2c4a54ccbaf20e22b5c84d8a99174a32645c589f11c92002c51e8c171ffd2e9654c8b0506fe2bbc5d28baf18e2328c6728b171fae33e45da8aef07ca35dc582815322b230247018c1518f232746d49130974b37fc84480bd1fd6)))) (q (q (ReplayFast.packedGroup 6 0x3cdc60c84f50c020f646cb50cf975e29fc57783e51aee35e42e98dad1ace2c143968adb20e62acc8674a7f975e3dac6598eff15de0f946bb8d790ba636b46b38bc9179a2c144e986a302a608cc3968a73178a2efc544856114fe357c6928da321ba2c14396916ea1bb281c56d905f14b643747128be317e6299c6a08c79192e2e3c7e482711a2e3a7478e8c75216929fe5d78a7f14fa2bbc1f28d771af2174c6d68d671fb23c2c582872d149645bc71d4f6b975e3bfc582872d1ed63c3c6d18d631a5e34946698d5f2062436c5d78f6b1e1e368c77f8d2f1a4a357c8188b0f18b63c4463c8c511aaa31248738d57171e2f145df8c0b1b9e2a1c7698f1d185e101c63b5031975e15843278c0a961f2ebc7b58f0f1b46358c6698b0f160a3bfc6978c2504662bbc8188b1b175e3bfc7878da31a5e2c141198d6319a630947798cb521ce355c53190010e5a2acc6b28ed71d6a36546588f110fe22e5c30084f520d1439e5d78da31ac6334c5318eff1a5e2c1462b85df21cd3dae5d78eff15de0f946bb8d790ba636b46b38b0504661cb47228f6b140e406c6138adb157a3dac5038bc9179a2c140a98b171892325c64d8e2d15da2ae40fd8ff8962f3dac57783e51c8a2ebc56d8a4b1abe3bfc57783e51aee35e42e98dad1ace406c50390011b46309c582815304661cb4559905f219e38b48398b830ac206c46038e151a821f346ba8d4304e22c5c8074abd97e62af462b85df1de606c452f8df71c152b6e5d78aef07ca35dc56d4dbd960a0dfc62f8dbd18ce0b046984f6b95de0f947228baf161e368c6598eff15de0f946bb8d7917922f34582815314e62f045df904520b23dac65d8c391c06303c7848e511a9a3d3c5768cdd213631246f2902b160e435476981bb1d353dae58290451ed630b465e8b05161e368c57783e51aee3c646ba8aef07ca35dc6bc8bc5178241b45d78eff15de0f946bb8d790ba636b46b38b0514ea2a1c76d8d5f17c62dec1388c931caa0df46e38ed31e4e41447478de49db72ebc77f8aef07ca35dc6bc8b051fae373c7a78ed3067a3a3c1b68de519222df4700506da0da37946488b7d04ce375c51e8e411db62c741388b271c5930b65318c2d160a3c7c8228b0f1b462bbc1f28d771e3235d46bc85d3046635046ff8baf160a30b45318eff15de0f946bb8d790ba636b46b382330e5a3bf46fe903718a203f44898e949bff3cdc6ff8a8722e2376c628864f1d2a21e47944dff975e00c45598a6319663bfc57783e51aee35e45e48bcd160a1a8c0a9872d20da37945be8dff152645bc3ee8f4f17ca2c1c2298c9715da13248744dff975e3bfc57783e51aee35e42e98dad1ace2f245e68a731816408481b90df1c7e3a727b5cbaf161e368c57783e51aee2f245e68b051e3235d46598eff1af229cc6af8c151fae33e47a78e8f1d3a38fc6f24c19979a2f24455856f18312c5e6cc800b1c01306684d8c1915d9376e5d78eff15de0f946bb8d790ba636b46b38fd9160a054c7a78f5120a238fc5834c7b9da60df2836cbaf1dfe2bbc1f28d771af2174c6d68d67160a1cb47478e93206d3c666168a631e312c3e5d78c2d14c632cc77f8aef07ca35dc582815304661cb46978d2520022fc46af837122de2c3c5598dd5181630543278b7b1e5221e48368e95189231446aa8ed3067a0df41b68dd718f6376a77fcbaf17922f34582872d15de0f9477f8b171fae33e47b58bb51bfe2bb46508ea31ade05a43a58b211b2a45146fd8baf162e3f5c67c8bb51ade3a8c4878f11160a054c71a4dfb9aaa37ec6e381bb196e04f417a8e451e6e3bf48148c0a9adf2c5c6b78c71162642f45d78b171fae33e45c691451ed635bc638915314d231cc5e48bcd1bfe2bb477f8aef07ca2c1434582f51b2a3cdc84b8e44a17b42f465b4b8d962e35bc6388b13151231cc5e48bcd1bfe2bb477f8aef07ca35dc5c68bc9179a37fc5768ad721361a2c1d49022971b36546ba8e45171a343479b82f51b492e365d78b171ade31c45898fd719f22ed456b909b171a32cc7518bc9179a37fc5768ca11dfe2bbc1f28d7717822efc6ab8c7f21aa343c7888a3d1596306c66e8e9a9ff729a45e48bcd160a274c12890af1e523fec060810d215935be5d78bc9179a37fc5768b171fae33e45da8eff15de0f946bb8d6f0d1604f417a8d951aea3cdc7228db7175e2f245e68dff15da35bc17a8f37162e3f5c67c8f6b160a1cb45438c0b1d762ebc5e48bcd1bfe2bb46b782f51e6e3bfc57783e51aee1a2c6ba8ea3162e3f5c67c8bb515ae426c58289d3171a3dc400781cd182e341c7b78d551c9245446ab4db796262a246868db71aad392686a8e489d7740a48a24d6f975e2f245e68dff15da328458b8fd719f22ed465b8709000e35bc75d84ed1ffe2c4a65bcbc9179a37fc5768ca115ae426c5e08bbf1d8e02547194ea3975e2f245e68dff15da328458b8fd719f22ed456b909b1dfe2bbc1f28d7717822efc6d18d750d1605a41d48ec7000e35bc7518baf15de0f946bb8b1717922f346ff8aed1dfe368c6ba868b1fae33e45da816917822efc6508ad721360ea47638c71217a2c4a6ffcbaf162e3f5c67c8bb51dfe2bbc1f28d771af2174c582837f1bfe07ec65b8dc918e22e045d78dc918e2328c6ff8cdd162e3f5c67c8bb515ae426c63c8c9d170e243c6d48fe89703) (q (ReplayFast.packedGroup 6 0x3f5c8a291670bb62cd487d90dea1472ebc53f8aef07ca35dc6bc85d31fae454c7358cf91c5a30548a28d410bb6428a75cc4531c3538565d78f0f16fa3bfc57783e51aee35e42e98dad1ace2f245e68b0504662f045df8e15175e3c3c5be8a7f15de0f946bb8d790ba636b46b38b050466411472282ab1d7230946a38d5f19362bbc1f28f0f160a41147228d471d72309459f8d5f15122bbc1f28f0f17922f3458290451c8a3ae46128b7d1aee35e42e98dad04662efc6b88f371e0e2f8c6d98fcd20a635045768abb1922426c5dc814f0752435474c5053960a054c8294c9b9c1640848a28b3709ba176c8b28a3f001e07346fc8d031a26341c5cb8be318b6326c66a85eb1d9e34b451d90fb1a81326e5e18d6d1f8e25e46428d0f15c93856503901b15b641cc52581b115122f546138e451ae23cdc0778e1501162bb464d8c07185e3f947638e3311560ea46738be317ce426a603cd5f15de0f946bb8d790ba636b45828233180e3bcc8078c5b17c5309e5e68bc9184e317c07e82c11e6e2bb4891cc9b21d1317e5e48bcd160a08cc70a8def01de312462f8f3721d22bb25eacbc9179a2c141198aef07ca335470a80ef1e6e0f642648e4515da309c5ea4d47975e29fc7eb915319f225e45da909da13a451259fcbc9179a2c141198cd50b4a37bc62f8aec9d732ebc53f8eff15de0f946bb8d790ba636b46b38fd91ea22d6c5fc914512f24272783cbaf14fe3bfc57783e51aee35e42e98dad1ace3f645828233201e36cc7a88b5b17f23c1c8a24db3984a03bc603500f992e2bbc1f28d771af2174c6a08f2704e209fc6cc900e9ae32ebc57783e51e1e39141558cc716fa2e3c53f8d771af2174c6d68d67177e2f0c2ae88f71ae222fc2588d031bf236646d987291d722f8c63c8c97172e403c59f8dd71a8e285c6368e09165a3bba75ccbc9179a2c140a98b991d722bb44f89123213529fe5d78eff14fe3d3c7eb8d2f15de0f946bb8d790ba636b46b3901b160a1cb455990371d2637947b58c971922437a7b5cbaf1ed62bbc1f28d771af2174c6d68d671fb23bfc53f8ab317f240dc80d8a6317922f34582872d1bfa3cdc0748d2f1d26379452e8f1f187a31147c48da31e1e3d3c7eb8d5f06fe2efc5e18ba11d962dcc7644ecb83f212c47658d9f19aa095c0ac871d1a5a35d46558aed15f63da41de8e8b17c611143c48f2695672ebc52e8eff14fe2bbc1f28d771af2174c6d68d672036298c5828c291e3d29765d78eff15de0f946bb8d790ba636b46b38a7f203629746618ab31a5e368c7878a631ed63f64582872d177e30c489d90c71b1e36c46ba903f14ea37f469b8b5b17f23e2479b8ccd031e09ac08e80e92172426c7d28e070c46332a81fcbaf1dfe29fc6978da315de0f946bb8d790ba636b46b3901b14ba2c1461890c71aea2acc81b8ddb207d30c65d78eff15de0f946bb8d790ba636b46b38a7f203629745598d2f1b463c3c5318c311e9e3f5c7b58cd1160a1cb47e48cb30dfe2bec89f8be31b623ee481b8d2915863b5c5d78eff15de0f946bb8d790ba636b46b38fd914fe3d445f4842b16f634bc3a784171e6e3794095818b192e2d4276bced71e5239dc79087eb071e2bfc79a4cb3975e3bfc53f8d2f1b462bbc1f28d771f9235e42e98dad1ace406c7a78fd71ed632cc7ec8bc9179a2c143968a731aea3f0c53a8a891d262d6c5fc902b1bca3da45f1870b172d3f0e5d78eff14fe34bc6d18aef07ca35dc6ba8d790ba636b46b3901b14ba2acc5318c311ed63344582872d206e2b0c6ed8ed71cee1fac1c78f351f8637d257fcaff1fc13ee65d78eff15de0f946bb8d790ba636b46b38a7f19863dac7ec8bbf178629d45fc8f8912f22ce476484b11d95376e5d78eff15de0f946bb8d790ba636b46b38fd914fe3d447a78d2917d240dc5438d2f1782105c6f28ddb068a0f047214e7795862acc3968e771dae3ca43f58f351f723c4a53fcbaf1ed633446598eff160a1cb453f903115de0f946bb8d790ba636b461c8be3175e29fc57783e51aee35e42e98dad1ace3ad43278e0b12263cdc6af85df18122c148678bf1198634946d18f0f1ed61cb464b86011d3a432489d8d751b6230641ec84f5141e365a74ecbaf14fe2bbc1f28d771af2174c6d68d671d6a193c8108e0b12263cdc6af85df1812433c5318d251b463c3c6598eff17922f34582872d14e63f2474e842b1c7e43747dd8d74a063292c8188c0b15b62a1c6118a691e522fc45598dc11cee37ac56a8fb920053ad65d78ab3219e298c6af8d251b463c3c57783e51aee35e42e98dad160a274c3968bc5177e39dc75a8ed7199a2f8c3fc893118f22dec6d8910b18122e3c64b8aa11f92421c6af8d251b462bbc1f28d7715423f245598b0513a6433c531872d1dae24c48858c091e1e1fe46d887eb196235e42e98dad14fe3ad45f18bf1184a30c47b58cd11966336c86e8ac31e523cd456a9002a10f3cdc42286d31aea426c5dc856f210e0bac2cd8d4f1f023d2c69c500395fe400c0e8838f1fbe3f0c7909004a1bb2ebc64b8b7b1dfe2bbc1f28d771af2174c6d68d6717922f345398e0b20423a740c5812b16a12a865d78aef07ca35dc6bc85d31b5a29fc58290cf1d6a2f8c6af8ab313a6298c3968ed71262442c6048c971cee33345f88cc31a4a368c7b58d67219237045508d751c16) (ReplayFast.packedGroup 6 0x2bbc1f28d771abe30245ad8c57227a34946d18d751e1e35e42e98dad1ace2f245e68b0513a608cc5e08a5b21922b6c83981b11fa6225c8498d0119aa106c8608ef31c8a3cdc576909b185e38f441b8df09bab2f8c55b8dd49497292c7eb8c0b22a62b6c67c8f4f184a2ed48a28b351612355c6ba90c91f923bec300824d21fe3cdc4bf8def1892304a52dcbaf1a4a368c53f8aef07ca35dc6bc85d31b5a359c58289d31f92296c7059021228a2cdc6098c93193e452e8a58d40a15f2f245e68b0513a642bc8264b5b975e44f457783e51aee357c6928da31aea417c6048a7f1dfe35e42e98dad1ace3f647a88b5b17f2451481b8b0502a6161c7db503797c640dc5d78a7f15de0f946bb8d790ba636b46b38fd91dfe3f545f18c351ea2451459a87df16fe344c0078eeaa06f346c8278c932296350289ecbaf20be29fc77f8aef07ca35dc6bc85d31b5a359c7ec8b05227a3d3c80d8f511a5e2d6c81b8bf91fae45146d18de519462dfc2ed87df1fea2ebc77f913d1a5e368c7878aef07ca35dc6bc85d31b5a359c7ec8bf914fe3d448a28b3516fe417c6f28f4f1fae40dc5ad901b160a2efc26e9165001e344c8a68cc7208a39147c4897921313fd682c88b115623e247fa8c4918aa45345f18c79187d3fd65e48bcd160a274c7fa90af1fba3cda663ccc715de0f946bb8b0513a622c45588ff519ce45646f1909b075238ba89ecbaf20be29fc57783e51aee35e42e98dad1ace44f459f8de5161241cc7059021181645145bf87df1a96176c5bf8d5f161a2c2c6128aef07ca35dc6bc85d31b5a2c146c78a6b20b23c7c6618c3917c618048a88d411dbe324c1be8d9918263b4c59a8f149a973f2426e8b3722ca003c6898d4b197a452c69090de9a97357c57783e51aee35e42e98dad160a054c6a08edf1a962f8a59fcbaf20be44f453f8aef07ca35dc5828bbf1786358c6929001228a357c5038b7f0bb61f7c6059153184a2cd459f8baf14fe358c8a28b352002176c5bf8a07160a054c11984dd22ca28fc0078d131c6a2ebc8008a07184a29fc6b191450fbe2dfc7878cc7160a08cc5778edf068a3c4466f8c5b1a5a37bc50c8bff1e6d38d66aa8e351b663c4464d8f36967f3f2482c8a6b167e31d478f8cc31d8a22fc6fc8eeaa2a32c144e9915122963cdc64f88ab0b4a03446cb4c9b8c0243fa89ecbaf1b46355c6928b092279417e82f8c9b15ee2ebc7e6905f19362df453f8aef07ca35dc7878fc91a8e3f3457783e51aee3f2482f8c9b1af2174c6d68b0502a62f145e08bbd175e3f3457783e51aee3f2482f8a7f1af2174c6d68d67192e33fc82f8d5f201e38947e68aef07ca35dc7e48f0f19362df45448f070a723cdc5ea8c271ae138965d78fcd15de0f946bb8fc91e1e417c64d8b7d1af2174c6d68d67160a1a8c1198adb20e606c45448e2517aa03bc6138d711e6d33fe70590210c0233fc8a24bbd97c6437c62d8bbd1fee099c648803b03f632e458e909b1c822ee40a790d51bb1351e7eb8c0b1a8e33e47228bb5228a1f7c8b38cb510da14e469690a314b2316c65c8ff694b32cdc2ed8a58a2cf2f546134cff8fbe33fa82fcbaf1f9a2e3c77f8aef07ca35dc6bc85d31b5a359c58286a302a62f145df905f175e29fc77f8aef07ca35dc6bc85d31b5a359c7ec9167175e293c5268fcd14fe2bbc1f28d771af2174c6d68d6717922f345398c2515ee35d47e48afb1cd6382c8108c0b16162c345e79144a2cf3d3c7a88d2f16b62fe47eb91451b46459c59c8d74a0bf281c80d8adb20e64004525905f1b46357c5f18d751f9231e464b8e6b185e30dc78e8dc71e4e1f7480f4b3995f62f8a735cb7d15de0f946bb8d790ba636b458282331cd6357c5f18fc1224637ba735cbaf16fa29fc57783e51aee35e42e98b0504662f047eb91531cd633e459c8e2d182a45148918def18a235041a290fa9f83325c5be8aef07ca35dc6bc85d318a2350c7938dc706da375a5eecbdd1e6d448e5e68bc919aa106c4bf8aed22463cda57bcbaf14fe2c140a98bc11b462bdc7e08d25228a357c60591531cd62cd47888c5b1c6a3fdc6aa8cb921f743ec58f8e429f9b2ebc77f8aef07ca35dc6bc85d31b5a359c5828fcd1d222ebc7e68eff15de0f946bb8d790ba636b46b38b051e462ebc7e68a7f1dfe2bbc1f28d771af2174c6d68d671fb240f45d78b05151229fc57783e51aee43246ba8da31fc62e8c57b914522ce30e4788503d9e9e3d445ad8bf9207a3f5c8a28d7522ce2bec5f14f23940e406c56d8ba3036235d41da882505be3c8a748d03720e6302c8648d5f1aea3a427e6cbaf14fe3bfc7e68baf14fe2bbc1f28d771af2174c6d68d6717922f345398c9b20a6385464d8aef07ca2c1470d905915de0f946bb8d790ba636b45828233184a2cfc61c8a95175e29fc84e8b7d15de0f946bb8d790ba636b45e48bcd160a1a8c6af8be3192e403c87480311d722bb284ecfd722a639ac67c80e9213a38b254acf371b66428c6af8f0717c5386e5d78eff15de0f946bb8d790ba636b46b38b050d46054c119901b15b6292c82f8d5f17c6403c5158e251c362b8454a5053a0e6382c8108c0b149a293c5858b0d228a30e45e74fcd9b4634bc6928d5f181639ac61c8f10979f2f8c67d9167179d326e5d78a7f1dfe2bbc1f28d771af2174c6d68d671fb23d3c7a88b5b17f2))) (q (q (ReplayFast.packedGroup 6 0x432c0438fc91e523a547828cd7221a2c5276ccb4f02563b643804c3998723bfe5d78aef07ca35dc6bc8eff1a5e2c140a98a750ba636b47a78fd717c6359c82f8c551bca357c53f8fd91ea245145439051155e31246278d0f1a823b4c1b64aaf975e2bbc1f28d771af2174c6d68eff160a054c53a8f4f1fae2f8c5578adc98ab315455b8adc94eb2ebc82f8a7514fe2bbc1f28d771af22c141198cfb2036308c7858f37215e021c6048de51a66357c80091451b9e2fcc66a8e951892314468d8c7b1aa92fce5d78b0520be406c7858f37010e308c67d90af17e629a47948cd715de0f946ab8f0f226e391478f8cc31aee35e46f290010c0229fc69991450fbe30ec1198bc31ada0aac5c28ec29adb35b46ba88bf12fe366474a8c491a353c2e5d7905f2036308c61d8cfb1aae3c3c53a8a7f15de0f946bb8d79160a2f0c7858a6d1d4230246f28bf31a66357c8008f1f18d241148a28dcf198635d47228b8509422d3c1ec855d226a28fa785cbaf20be406c6118c3b19f629fc57783e51aee35e42e98dad1ace3f647858bc9179a2c144e98233177e2dec7688baf20be406c6118c3b19f62a1c53f8aef07ca35dc6bc8b0514d23c7c6618ea11bca34cc8009145060e2cdc5bd8c79179a2f245858b0d049a1f7c72b8701001e2d546898f75209e2ab45dc8aed208e426a768ced117e60c1c4be8c571562434c72e8e952182339c64f8cd521362ee485d4ea198462f245e68b0513a63a8280dcbaf1876417c67d8a8714fe3bfc57783e51aee35e42e98dad1ace3f647a7901b1ea234bc8288fd7185245145f48de51abe2e142508ab11ff63cdc5a78701001e344c769904f229530ee5d7905f19f6355c5438a7f1dfe2bbc1f28d771af2174c6d68d671fb22c145bd8c3b1e6e3f24536915120be2bbc1f28d7719f6355c7e48a6d18763cdc6bc8bc9179a2c144e98c231ac63a846f24d63975e417c57783e51aee3f245368b7b14fe2c145df8bc31ac640048a28a07049a1f7c78f8c6920b2330c6ba80d107b23bb451f800f1a06344c7628c851a3545467a7901b1ea234bc8288fd718523c7c6349059228a2fa46f2842b1abe330c6ba824d0c0203448a88eed1a823b4c3804ea192fa315c5588ea117c242b26abcbaf1dfe2f245e68b0513a6368c6ab90851ac634bc4be8c5715623b746118be114d23a848564c3b975e3bfc57783e51aee30ec7e48da31aae42bc6974c3b975e3bfc57783e51aee35e42e98dad1ace2c14865901b187634ba67dcbaf20be2a1c53f8eff15de0f946bb8d790ba636b46b38fd9160a33ec7148d5f1a4a368c7e49117175e33ec57783e51aee29fc7148d5f1a4a368c7e48b83192e2e3c63c905f150e35e42e98dad1ace2f145e48bbf17422d347048f49173207346fc8f4d1a0e2b9459d8a531e8e27c45a54f499706325c5c78c7914fe2bbc1f28d771af2174c6d68d67178a2f245df8ba11c122e647a68b3b1e922cb45978f4b1dde1e8c77451179e6e432c7a89051222e45125a5cee91e952d365d78a7f1c52357c6928da31706325c82f8aef07ca35dc5828b4d1696062c6eb800b1b3231b45038b9717fb31a46ba4b999706325c5d38ba10e161bec3b08dd714a62e641cd89f117f933ee5c18c97171e31e482f8a8714fe2bbc1f28d771af2174c6d68d6719f62e4451f86fb1c02382459b9147175e2bbc1f28cfb20be38048428f0f1c8a2a1c6bb8d790ba636b46b38eff20a2308c53a8dcf1abe2c14119808701fa3f0474a51479e6e375c18384931ddd380682f8a8718f22e3c64b8cfb17221bec5c1818b1c012e4677f8bc5177e2e447a64cfb975e417c53f8aef07ca35dc6bc85d31b5a359c7ec8f0b19f62ebc53f91471b1e2ebc7878f81167630bc5c18c9720be2a1c53b8a7f1dfe2bbc1f28d771af2174c6d68d671fb23c2c5828233178238445d7905f150e3bfc57783e51aee35e42e98dad1ace3f646008f0f1f0230bc7938baf14fe38a46688b83192e2bbc1f28d77179a2f2466a91231aea137435a82ab19fa35c479b808b15da22ac69085651b2d3c9e7e08b0504663a545c18c9715de0f946bb8d790ba63c9c5d7905f010e3cdc1838a8f14fe38a47878cd11706325c57783e51aee2f245e68b0504663f1c8748aed1a8615745828aef178632d41b58a3b15b634b478f8cc31ada3ac445f83c91f3a3e945784eb197862f0475890a91ad9350e767841b1aea33f46b84f279e4e350c6e34c019ea2445c8284e11a28a38247088f51169a3004300842b1f82390c53f8aef07ca35dc6bc85d31b5a359c82f8a871c12062c5c18c97172e36640058e009c8735d48918e951d9e021c65a8f371c862ebc65a8a7f15de0f946bb8d790ba636b46b3905f150e38240c58eff1fb245147a8913d06da28ec76c85911a59390e7218d40a28f357c7144cfb9b4642148008cfb228d445e67d8be89b8f371c88b4fc7960a08cc5778cd504ae3b3c51d8d2c9f032ebc5c18c97171e31e482f8a871dfe2bbc1f28d771af2174c6d68d67160a08cc5e28bbf1f023d3425884450df63f1c66a8f27227a343c8288c2318a23a54767808714763cdc12b8d2ca27b417c5438a7f15de0f946bb8d790ba636b46b38e090316380282fcbaf14fe3bfc57783e51aee2c14119905f227a292c82f8aef07ca35dc6bc85d31b5a2c140a98d5f18122d6c6ea8baf20be) (ReplayFast.packedGroup 4 0xf946bb8d790ba636b461c8be31aba3f5c67c9145181a2ebc77f8a75187238b457783e51aee35e42e9905f150e357460a8a7f1b5a2f8c7eb8cf9228a2e24624909b18462c1411989f121aa447479b4c0d981a2ebc77f8a75187238b457783e51aee35e42e9905f150e357460a8a7f1b5a2f8c7eb8cf9228a2e24624909b094234946d18a07160a002c37d8df91a06399c5d78eff14ea30e47168aef07ca35dc6bc85d320be2a1c6ae8c1514fe36b45f18fd719f245145c48c491a4a368c5038a6918462c141198bc32196021c7e48f291d2a335c4bf8b149ccf3cdc7338b4f0bb62ff47e44c0d83163032624caef07ca35dc6bc85d3189231446a083c10bee371c5e5509b975e426c57783e51aee35e42e9905f150e29d461c8d5d14fe36b45f18fd719f2451471684a1171230546928da31e1e3bfc6118a0717922f3458280d704663c7c63491231f923b3c0c58cb51f1636c476c89d917b93c7e5d7909b14ea30e47168aef07ca35dc6bc85d320be2a1c6ae8a7f1b5a2f8c7eb8cf9228a128460a8d251b463c3c77f8c23140e29a45828f1f198608cc5e18d750bb63c1482f8eff18462f245e68b0504662bbc1f28cd51d2a021c79b83d9099239146de8aec9e0b3c145d78b89174e2e840688eed159a003c35d8d8d1f363b9c7544f059e6e)) (q (ReplayFast.packedGroup 1 0x3bfc6118a7515de0f946bb8d79160a054c11990011c5a379462d897d20c629a47798a6115b529a682f8eff14d23a825d7cbaf14ea417c5438a7f15de) (ReplayFast.packedGroup 0 0x105f175e29d457783e51aee281c5348c091872305282fcbaf20be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000000000040080010000000000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000040080010000000000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b121 : plus l z d 121 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,47,58,66,103,106,114,160,175,186,243] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b87,b93,b121]) rfl
