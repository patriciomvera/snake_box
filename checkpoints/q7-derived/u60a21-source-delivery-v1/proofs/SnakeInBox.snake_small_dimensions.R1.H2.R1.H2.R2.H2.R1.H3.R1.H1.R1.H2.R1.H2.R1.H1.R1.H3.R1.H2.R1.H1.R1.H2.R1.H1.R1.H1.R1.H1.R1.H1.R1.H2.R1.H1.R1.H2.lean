import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 1049843277800703140339202981928)) (leaf 120407194820635)) (.fork (leaf 4276505) (leaf 734096635537178628))) (.fork (.fork (leaf 25840603766799) (leaf 4506089)) (.fork (leaf 4432411) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 112713163448397)) (leaf 4489727)) (.fork (leaf 120406926319643) (leaf 124808731320451))) (.fork (.fork (leaf 95111044505613) (leaf 56711925)) (.fork (leaf 70926621122649) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 43433863536647)) (leaf 85214231765019)) (.fork (leaf 911196409186092210184164016208) (leaf 62127843418185))) (.fork (.fork (leaf 39034206347267) (leaf 5021748)) (.fork (leaf 69826572574767) (leaf 139105067032699)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 138003542139035)) (leaf 136903762026697)) (.fork (leaf 136901614297269) (leaf 42951385169))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 106115288703145)) (.fork (leaf 70926889607285) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 88521357615247)) (leaf 53330676293649)) (.fork (leaf 1247920940039705221736103870584) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4563499) (leaf 136905641074869)) (.fork (leaf 139105067245805) (leaf 861672761804897222335639683100)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 931005867666333557036501762104)) (leaf 4473301)) (.fork (leaf 1228113899115946189564484649072) (leaf 70926084087873))) (.fork (.fork (leaf 44535523156041) (leaf 757673105447744466510940487698)) (.fork (leaf 138005018599603) (leaf 123709085556937))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 29139004465157)) (leaf 55056939)) (.fork (leaf 1005271995260933923337441165334) (leaf 139104933028021))) (.fork (.fork (leaf 43756789853) (leaf 62128917192783)) (.fork (leaf 615) (leaf 57072417)))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 58384669)) (.fork (leaf 133605897822307) (leaf 132506252353741))) (.fork (.fork (leaf 4571573) (leaf 139105066262651)) (.fork (leaf 4555181) (leaf 4571575))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 117110136348821)) (leaf 4522491)) (.fork (leaf 575) (leaf 4260119))) (.fork (.fork (leaf 132503030833321) (leaf 141304358985919)) (.fork (leaf 871577492225609516479488393248) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 131403519221807) (leaf 1129071441495734758279226654792)) (leaf 671)) (.fork (leaf 58384693) (leaf 53328528793617))) (.fork (.fork (leaf 4407791) (leaf 70927023825007)) (.fork (leaf 4407703) (leaf 4243741))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 123705863938201)) (leaf 99513654485013)) (.fork (leaf 44535523123217) (leaf 55810695))) (.fork (.fork (leaf 62127843418129) (leaf 141304358969537)) (.fork (leaf 114912858284177) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 58384767)) (leaf 46440415236)) (.fork (leaf 4210975) (leaf 123709622395033))) (.fork (.fork (leaf 58384665) (leaf 39192829977)) (.fork (leaf 911196408632676376074215096368) (leaf 58219437))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(endC h 62 true (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4366867)) (leaf 985462536780692576485103419406)) (.fork (leaf 50601672770) (leaf 26941055115281))) (.fork (.fork (leaf 51809779796) (leaf 127008828055651)) (.fork (leaf 437603017411) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 33538661785629)) (leaf 53582199)) (.fork (leaf 931005867408065628105368862776) (leaf 4571565))) (.fork (.fork (leaf 42682916941) (leaf 54483429)) (.fork (leaf 46732801122309) (leaf 454113813233))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 130304812884013)) (leaf 61029942616163)) (.fork (leaf 88521223381137) (leaf 47782756376))) (.fork (.fork (leaf 129207851573347) (leaf 66524279119913)) (.fork (leaf 66526426767385) (leaf 35738356146207)))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 24740957888517)) (.fork (leaf 4243835) (leaf 42280214599))) (.fork (.fork (leaf 461496689413) (leaf 470624609051)) (.fork (leaf 439079592649) (leaf 34636696870927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 97318389293101)) (leaf 4276521)) (.fork (leaf 53795217) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 113811198828687)) (.fork (leaf 4506055) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 141303419248833)) (leaf 132506789159081)) (.fork (leaf 129207986053219) (leaf 134702322327605))) (.fork (.fork (leaf 4538769) (leaf 132505178579089)) (.fork (leaf 4301323) (leaf 4489713))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53762445)) (leaf 111610833232003)) (.fork (leaf 4407767) (leaf 4358527))) (.fork (.fork (leaf 4309357) (leaf 18143888220177)) (.fork (leaf 4309265) (leaf 688339999733990172990103502854)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4456849)) (leaf 69826438291503)) (.fork (leaf 473577759523) (leaf 4555249))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 112711552966797)) (.fork (leaf 40669405231) (leaf 445120127705))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4473303)) (leaf 128106595131529)) (.fork (leaf 140204578660475) (leaf 87421577519247))) (.fork (.fork (leaf 58384681) (leaf 38655893521)) (.fork (leaf 635) (leaf 70926084202577)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 85218258296859)) (leaf 455590388467)) (.fork (leaf 138004481728715) (leaf 679))) (.fork (.fork (leaf 69827243728991) (leaf 56498907)) (.fork (leaf 99509627953173) (leaf 4440571))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 54843921)) (leaf 250)) (.fork (leaf 128106594902153) (leaf 38521659407))) (.fork (.fork (leaf 4440523) (leaf 4235779)) (.fork (leaf 35736342732817) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 4571533) (leaf 4268551)) (.fork (leaf 58384761) (leaf 4555259))) (.fork (.fork (leaf 4358513) (leaf 437737251523)) (.fork (leaf 53332690018385) (leaf 123708011454617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 121510330736797)) (leaf 51944013910)) (.fork (leaf 4440475) (leaf 55417431))) (.fork (.fork (leaf 4292893) (leaf 43488321625)) (.fork (leaf 56628003266567) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4260113)) (leaf 53331750412365)) (.fork (leaf 95117218521101) (leaf 131404458745903))) (.fork (.fork (leaf 136905372803241) (leaf 110512261177481)) (.fork (leaf 4505993) (leaf 127008827564131))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4465183)) (leaf 30238650343447)) (.fork (leaf 4235779) (leaf 440556167885))) (.fork (.fork (leaf 118211661586583) (leaf 44532435656717)) (.fork (leaf 4210967) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 4276485) (leaf 732911280207620468745741565960)) (.fork (leaf 30238247673863) (leaf 29139004497941))) (.fork (.fork (leaf 4276503) (leaf 466194883345)) (.fork (leaf 70926620958785) (leaf 4342041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 124806046703747)) (leaf 4407799)) (.fork (leaf 53332689936415) (leaf 4456937))) (.fork (.fork (leaf 767577832769376733023948816406) (leaf 18144022437911)) (.fork (leaf 106114751783085) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1030033818471898054197563752480)) (leaf 470758843163)) (.fork (leaf 70927023611969) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 88521357598865) (leaf 4522487)) (.fork (leaf 58384717) (leaf 53221707))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 62129454243913)) (leaf 911196409186092209084383756336)) (.fork (leaf 99509359501333) (leaf 226))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 106113677893785)) (.fork (leaf 124801482793059) (leaf 4489645)))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 57269049)) (.fork (leaf 593) (leaf 4489647))) (.fork (.fork (leaf 444985893593) (leaf 51129237069837)) (.fork (leaf 106114751766673) (leaf 46734412161093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(monoC true 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 72018481422339)) (leaf 4260161)) (.fork (leaf 4522423) (leaf 4456929))) (.fork (.fork (leaf 35737953542185) (leaf 673482905652448238364382052360)) (.fork (leaf 70926889525345) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 57432909)) (leaf 70926889394241)) (.fork (leaf 29138736029701) (leaf 116008879808643))) (.fork (.fork (leaf 4292987) (leaf 47245819920)) (.fork (leaf 99517413531813) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66524279119897)) (leaf 101717107974313)) (.fork (leaf 141304358969569) (leaf 141304358985967))) (.fork (.fork (leaf 141304224686273) (leaf 139103053717709)) (.fork (leaf 86322065793051) (leaf 119311441764563)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 47832447000599)) (leaf 4227357)) (.fork (leaf 53959077) (leaf 53614971))) (.fork (.fork (leaf 120407060602907) (leaf 44025258081)) (.fork (leaf 57731273482279) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(monoC true 5 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 141304358904033)) (leaf 851768033450251791294591041608)) (.fork (leaf 58384725) (leaf 53328528777233))) (.fork (.fork (leaf 4260137) (leaf 472369652513)) (.fork (leaf 52883652708) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1262776220732490710621275799678)) (leaf 57731273269289)) (.fork (leaf 141303956250817) (leaf 1208304440340565946931072008296))) (.fork (.fork (leaf 96210421899303) (leaf 18143888236557)) (.fork (leaf 57645927) (leaf 58384671))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4374849)) (leaf 1049843277800734667185996464168)) (.fork (leaf 641) (leaf 472235418401))) (.fork (.fork (leaf 139104664330421) (leaf 475322802985)) (.fork (leaf 139103053652125) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 673) (leaf 4407803)) (.fork (leaf 4497955) (leaf 58384687))) (.fork (.fork (leaf 53205321) (leaf 4456873)) (.fork (leaf 693292364427837485998026178568) (leaf 85221748859011))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(endC h 14 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4440501)) (leaf 4358525)) (.fork (leaf 1134023806189555049689116655690) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 99509627953203) (leaf 1124119076506712518494186946630)) (.fork (leaf 35738356211759) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 87421711769627)) (leaf 4505997)) (.fork (leaf 70927023825015) (leaf 112706183602245))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 66528037642343)) (.fork (leaf 4456887) (leaf 87421577420827))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 53332555702301)) (leaf 4571547)) (.fork (leaf 124805644050563) (leaf 43354087511))) (.fork (.fork (leaf 476933612333) (leaf 698225385127853240133640929290)) (.fork (leaf 138004481663099) (leaf 134702859460661)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4522465)) (.fork (leaf 88521223397517) (leaf 4489709))) (.fork (.fork (leaf 4292909) (leaf 4587979)) (.fork (leaf 105015105675311) (leaf 96211495673871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 69823216607263)) (leaf 931005867666333555936184696888)) (.fork (leaf 14844279480323) (leaf 120406925860891))) (.fork (.fork (leaf 42334217805837) (leaf 172)) (.fork (leaf 1228113899115955198964373258352) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53975463)) (leaf 4456945)) (.fork (leaf 4473335) (leaf 96210421899279))) (.fork (.fork (leaf 53565813) (leaf 931005867666333557036501631032)) (.fork (leaf 132505178546321) (leaf 625))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1158785629363652716749034913876)) (leaf 123709890928845)) (.fork (leaf 132503030833297) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 450892194535) (leaf 53746059)) (.fork (leaf 68726792233005) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4506029) (leaf 435857973953)) (.fork (leaf 101716973494325) (leaf 53385567))) (.fork (.fork (leaf 106115691372719) (leaf 136904298930389)) (.fork (leaf 4530727) (leaf 4522395))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 48934106112023)) (leaf 58384685)) (.fork (leaf 106113677861009) (leaf 58384657))) (.fork (.fork (leaf 106113677910161) (leaf 62128917192781)) (.fork (leaf 136905372803273) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 89619258433539)) (leaf 136901614280857)) (.fork (leaf 123709085556881) (leaf 123709890863261))) (.fork (.fork (leaf 138003407790235) (leaf 141304224768245)) (.fork (leaf 62129453998121) (leaf 97318390276241))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 69827109511223)) (leaf 56628003282983)) (.fork (leaf 45636067449) (leaf 66527500509225))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 467805692693)) (.fork (leaf 792339658304644129070137081888) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 841863304062557166928214392852)) (leaf 87421577486363)) (.fork (leaf 583) (leaf 132504104607917))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1030033819615609698666218192928)) (.fork (leaf 52822711) (leaf 53331750395921))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 1208304440598833875863278780520)) (leaf 673482905652376172523805573128)) (.fork (leaf 70926889607261) (leaf 12645390409731))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4489627)) (.fork (leaf 123710025162959) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 871577492225609516479219892256)) (leaf 31339772813337)) (.fork (leaf 105015642808479) (leaf 54155709))) (.fork (.fork (leaf 17043571204103) (leaf 140200551833775)) (.fork (leaf 1015176725534081272640691126410) (leaf 4342039))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 137997098901595)) (leaf 95115071070253)) (.fork (leaf 69827109511271) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 17044108140551) (leaf 55777923)) (.fork (leaf 822053845287203943693542785036) (leaf 56154801)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4522389)) (.fork (leaf 4555177) (leaf 56629748359175))) (.fork (.fork (leaf 62125695672361) (leaf 1138976170883411369896294056012)) (.fork (leaf 35737953542169) (leaf 577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 35736342732825)) (leaf 4210999)) (.fork (leaf 48051224604) (leaf 4555189))) (.fork (.fork (leaf 28039358603267) (leaf 440690401997)) (.fork (leaf 473846227747) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 54499815)) (leaf 473980461859)) (.fork (leaf 437334549187) (leaf 141304358969585))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1228113899115955196763739390064)) (.fork (leaf 29140078370853) (leaf 4538849))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 120406926254107)) (leaf 42336097181701)) (.fork (leaf 96214716899371) (leaf 4538829))) (.fork (.fork (leaf 106115288719541) (leaf 681)) (.fork (leaf 24740152582149) (leaf 35736342749209)))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4301323)) (.fork (leaf 48856629288) (leaf 4292929))) (.fork (.fork (leaf 453979579121) (leaf 55530236715013)) (.fork (leaf 45501833335) (leaf 48933166964805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4268551)) (leaf 96214716899343)) (.fork (leaf 53008689) (leaf 5014111))) (.fork (.fork (leaf 53330676293657) (leaf 4424117)) (.fork (leaf 4243763) (leaf 58384753)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4243805)) (leaf 67626341195803)) (.fork (leaf 16079734143533146123) (leaf 43433863553039))) (.fork (.fork (leaf 132503030849709) (leaf 70926889590897)) (.fork (leaf 140204578857083) (leaf 62126769446957))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 110512261243017)) (leaf 4456943)) (.fork (leaf 4432411) (leaf 4473299))) (.fork (.fork (leaf 4571561) (leaf 99513654485043)) (.fork (leaf 54303183) (leaf 61027123585067)))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 141304224751809)) (.fork (leaf 1223161534459014884902752075886) (leaf 4391277))) (.fork (.fork (leaf 100617059377319) (leaf 463107498759)) (.fork (leaf 4325661) (leaf 55040553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 58384737)) (leaf 46843117578)) (.fork (leaf 457201197817) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 42817151055) (leaf 56351433)) (.fork (leaf 1163737994057491022556762914902) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1228113899115955198962762645616)) (leaf 4210991)) (.fork (leaf 464449839883) (leaf 50467438656))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 46732801155093)) (.fork (leaf 53331750395977) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 643)) (leaf 55958169)) (.fork (leaf 66526426865689) (leaf 476665144109))) (.fork (.fork (leaf 4407727) (leaf 65424633258007)) (.fork (leaf 132507057627309) (leaf 95110776004621)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 112705378295877)) (leaf 89620063739907)) (.fork (leaf 112711552868493) (leaf 66524816023605))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 871577492225609515379708264480)) (.fork (leaf 124808194449539) (leaf 4555241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 53332287234073)) (leaf 4456879)) (.fork (leaf 1049843277800734667185862017064) (leaf 53188935))) (.fork (.fork (leaf 54696447) (leaf 123705863905425)) (.fork (leaf 66527500755017) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 7129)) (leaf 118211393167559)) (.fork (leaf 4506031) (leaf 85218258280459))) (.fork (.fork (leaf 4424109) (leaf 80823165411331)) (.fork (leaf 123705863938193) (leaf 70926084087889))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 47380054034)) (leaf 4456953)) (.fork (leaf 25840603750407) (leaf 123708011454621))) (.fork (.fork (leaf 25841275035655) (leaf 124805778268291)) (.fork (leaf 767577834835439090877182820374) (leaf 4243717)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 72018749874179)) (.fork (leaf 935920755438411884356153589818) (leaf 137997233135739))) (.fork (.fork (leaf 623) (leaf 4522489)) (.fork (leaf 4440573) (leaf 649))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 23641312026627)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4530727) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 67626072629275) (leaf 70927023808625)) (.fork (leaf 665) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62129856897071)) (leaf 69823350956087)) (.fork (leaf 4588027) (leaf 911196409186092210184164016176))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4440517)) (.fork (leaf 457066963705) (leaf 1218209169838954549289179250796))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 57629541)) (leaf 4596271)) (.fork (leaf 136905775308983) (leaf 4473271))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 26941189365777)) (.fork (leaf 72019286728707) (leaf 55237185)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 792339655980340863884071403552)) (.fork (leaf 59928820162629) (leaf 4342045))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 134702322065461)) (.fork (leaf 4309253) (leaf 140204578889967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 46173003905)) (leaf 114912858317001)) (.fork (leaf 99516339658901) (leaf 4587991))) (.fork (.fork (leaf 56630687899719) (leaf 55024167)) (.fork (leaf 68727329169461) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 980510172086854270676569718796)) (leaf 1138976170883411369896696709196)) (.fork (leaf 62127843385361) (leaf 4465183))) (.fork (.fork (leaf 31339772813353) (leaf 114912858316945)) (.fork (leaf 54876693) (leaf 42334217674757))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 141304224768237)) (leaf 452368769771)) (.fork (leaf 57613155) (leaf 132506252353681))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4424073)) (.fork (leaf 35737416605737) (leaf 4489633)))) (.fork (.fork (.fork (leaf 4522401) (leaf 41877512257)) (.fork (leaf 4555201) (leaf 92919001391241))) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 97318524526737)) (.fork (leaf 1138976170883411369896697167948) (leaf 4407755))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 68727732084829)) (leaf 114912724066449)) (.fork (leaf 4587981) (leaf 132506252353743))) (.fork (.fork (leaf 4506097) (leaf 54335955)) (.fork (leaf 48933703852101) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 99517815234611)) (leaf 56138415)) (.fork (leaf 4358441) (leaf 69825498701903))) (.fork (.fork (leaf 134702591025205) (leaf 58384695)) (.fork (leaf 141304358985975) (leaf 123705863954585))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4440525)) (leaf 53942691)) (.fork (leaf 68727060930605) (leaf 4260121))) (.fork (.fork (leaf 16079800114231795843) (leaf 88521357615255)) (.fork (leaf 80814775779332) (leaf 124807791796355)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 140204577906811)) (leaf 139104127393965)) (.fork (leaf 861672762837928402911926845516) (leaf 123708011454623))) (.fork (.fork (leaf 54663675) (leaf 442032743119)) (.fork (leaf 139103322218701) (leaf 4538831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 86322064891931)) (leaf 138004616012003)) (.fork (leaf 95115071037453) (leaf 57252663))) (.fork (.fork (leaf 4489723) (leaf 132507191861423)) (.fork (leaf 35737953558581) (leaf 51132727140421)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 458677773053)) (leaf 25839664226311)) (.fork (leaf 53331750035473) (leaf 34638307647519))) (.fork (.fork (leaf 66527500754985) (leaf 4227345)) (.fork (leaf 4587977) (leaf 4358445))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 132506252353737)) (leaf 139105067163771)) (.fork (leaf 439213826761) (leaf 99513654517813))) (.fork (.fork (leaf 4538779) (leaf 693292364427729395758477246472)) (.fork (leaf 4309361) (leaf 88520954912905)))) (.fork (.fork (.fork (leaf 54139323) (leaf 56630151028807)) (.fork (leaf 130) (leaf 4391293))) (.fork (.fork (leaf 141304224751841) (leaf 70925010083873)) (.fork (leaf 639) (leaf 861672762837914890463374573596))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 53025075)) (leaf 629)) (.fork (leaf 99515801968661) (leaf 24740957921293))) (.fork (.fork (leaf 69826438094895) (leaf 85221614641283)) (.fork (leaf 141302345244833) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1105924)) (leaf 4456865)) (.fork (leaf 631) (leaf 48933972287513))) (.fork (.fork (leaf 136901614280873) (leaf 53401953)) (.fork (leaf 53778831) (leaf 46574649350))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 18144022454287)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4489725) (leaf 29140078338053))) (.fork (.fork (leaf 70927023808577) (leaf 4342113)) (.fork (leaf 55401045) (leaf 52642485)))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 132505178595473)) (.fork (leaf 4424129) (leaf 4456895))) (.fork (.fork (leaf 51407077454) (leaf 4456897)) (.fork (leaf 56171187) (leaf 15971647750865510403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 58039191)) (leaf 58383297)) (.fork (leaf 139103322218653) (leaf 56335047))) (.fork (.fork (leaf 435992208065) (leaf 117110136316053)) (.fork (leaf 4342105) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 473711993635)) (leaf 106114751766697)) (.fork (leaf 85214097530891) (leaf 53689057392))) (.fork (.fork (leaf 57465681) (leaf 478410187567)) (.fork (leaf 98) (leaf 141304224686305))))) (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 633)) (leaf 112707257376845)) (.fork (leaf 136904298930329) (leaf 140204578791547))) (.fork (.fork (leaf 122) (leaf 68725987057741)) (.fork (leaf 5014110) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4538837) (leaf 1064700371882249584611865968782)) (.fork (leaf 138003407855771) (leaf 141303956250849))) (.fork (.fork (leaf 44535388905489) (leaf 62129856700463)) (.fork (leaf 53332555767885) (leaf 133606435217507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138005018534011)) (leaf 4588001)) (.fork (leaf 647) (leaf 4505999))) (.fork (.fork (leaf 53598585) (leaf 5218911)) (.fork (leaf 85214231748619) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 4571567)) (leaf 85218258313243)) (.fork (leaf 4325697) (leaf 452637237995))) (.fork (.fork (leaf 49796268086) (leaf 4358465)) (.fork (leaf 58186665) (leaf 438945358537))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4456841)) (leaf 653)) (.fork (leaf 35737416622125) (leaf 96210421866511))) (.fork (.fork (leaf 62125695672337) (leaf 53002939)) (.fork (leaf 56531679) (leaf 4358523)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4489665)) (leaf 1129071441495734758279361364040)) (.fork (leaf 131405532717255) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 35738221977645)) (.fork (leaf 134702322458677) (leaf 673482905652448238364382052364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 62125695688749)) (leaf 4342043)) (.fork (leaf 44) (leaf 4334095))) (.fork (.fork (leaf 132505178579145) (leaf 68725718491165)) (.fork (leaf 455456154355) (leaf 708149458509379421723259224078)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 70926889590881)) (leaf 118209782210711)) (.fork (leaf 76425118900227) (leaf 460154348287))) (.fork (.fork (leaf 4440533) (leaf 138004481728683)) (.fork (leaf 68725718556749) (leaf 72019286745091))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 125909316690019)) (leaf 58384743)) (.fork (leaf 31339638497305) (leaf 51132995575837))) (.fork (.fork (leaf 123708011454609) (leaf 4522493)) (.fork (leaf 434515632827) (leaf 57730333745221)))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4309293)) (.fork (leaf 4424105) (leaf 72019286777859))) (.fork (.fork (leaf 53330676293661) (leaf 58384765)) (.fork (leaf 1084509830362490931464203714614) (leaf 30239724216359))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 5021876)) (leaf 4309351)) (.fork (leaf 140203907735727) (leaf 51272843340))) (.fork (.fork (leaf 107213323526147) (leaf 15976151900248694787)) (.fork (leaf 4440461) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56515293)) (leaf 54122937)) (.fork (leaf 52212482138) (leaf 467671458581))) (.fork (.fork (leaf 70926889525313) (leaf 42414448713)) (.fork (leaf 645) (leaf 14844950634499))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 99509896421429)) (leaf 56892171)) (.fork (leaf 58022805) (leaf 4538761))) (.fork (.fork (leaf 96214717030447) (leaf 62129722466349)) (.fork (leaf 940910596906454227163330347068) (leaf 40266702889)))) (.fork (.fork (.fork (leaf 467537224469) (leaf 54680061)) (.fork (leaf 56908557) (leaf 56695539))) (.fork (.fork (leaf 4243837) (leaf 121506840682651)) (.fork (leaf 66526426865737) (leaf 70927023808609))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 53331750412305)) (leaf 62128917192777)) (.fork (leaf 1079557465668652625655670014100) (leaf 901291679798411096616602468428))) (.fork (.fork (leaf 42145980485) (leaf 742796666782183246296282071052)) (.fork (leaf 57449295) (leaf 51133264076869)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 30239724199943)) (leaf 106113677910169)) (.fork (leaf 58399683) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 4424177) (leaf 62128917192721)) (.fork (leaf 1247920940039705215139034103928) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70927023824991)) (leaf 18144022437905)) (.fork (leaf 53332555767837) (leaf 58384719))) (.fork (.fork (leaf 4424185) (leaf 138005152948451)) (.fork (leaf 139100905971885) (leaf 76424849481731)))) (.fork (.fork (.fork (leaf 4424189) (leaf 35736342700049)) (.fork (leaf 4325725) (leaf 53332555735117))) (.fork (.fork (leaf 70927023349823) (leaf 89619526868995)) (.fork (leaf 123705863954577) (leaf 56875785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4243781)) (leaf 130304007577645)) (.fork (leaf 57662313) (leaf 4243757))) (.fork (.fork (leaf 470893077275) (leaf 476799378221)) (.fork (leaf 101716973658265) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 51129505521691)) (leaf 871577492225609516479488393296)) (.fork (leaf 4309329) (leaf 432904823479))) (.fork (.fork (leaf 112706183635021) (leaf 1158778375661147563935220793428)) (.fork (leaf 54494462076) (leaf 119311307448473))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 138005287166179)) (leaf 1030033819615609697566438064160)) (.fork (leaf 69823216672815) (leaf 54628696190))) (.fork (.fork (leaf 106115691307167) (leaf 66526963769417)) (.fork (leaf 4424161) (leaf 50064736314)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4473257)) (leaf 14844816416771)) (.fork (leaf 101716972740661) (leaf 68725987057749))) (.fork (.fork (leaf 4276601) (leaf 57826173)) (.fork (leaf 35736342749201) (leaf 1242968575382764907675556167798))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 106115557138605)) (leaf 140200686117039)) (.fork (leaf 117111747322053) (leaf 141304224751857))) (.fork (.fork (leaf 4325757) (leaf 48185458718)) (.fork (leaf 970605443289509498214958530568) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 657)) (leaf 970605442699177659059233914888)) (.fork (leaf 132505178595533) (leaf 70926621139033))) (.fork (.fork (leaf 53332690051161) (leaf 133)) (.fork (leaf 464718308107) (leaf 43435608825863))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 58384705)) (leaf 4596271)) (.fork (leaf 4588017) (leaf 4407707))) (.fork (.fork (leaf 59930162520133) (leaf 43085619283)) (.fork (leaf 122606352326811) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 55433817)) (.fork (leaf 140204713140347) (leaf 100615985504407))) (.fork (.fork (leaf 4210971) (leaf 1228113899115955198964373520496)) (.fork (leaf 140202833862815) (leaf 4563499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4260209)) (leaf 436126442177)) (.fork (leaf 137997233119323) (leaf 41743278143))) (.fork (.fork (leaf 4227393) (leaf 827006209390692394298373619726)) (.fork (leaf 1059748007188411278803332268172) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 732911281978543932467369508872)) (leaf 4440493)) (.fork (leaf 68727597867061) (leaf 26941189365801))) (.fork (.fork (leaf 44964896879) (leaf 4555183)) (.fork (leaf 827006209981051255601953816590) (leaf 4227369))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 464584073995)) (leaf 129207851311203)) (.fork (leaf 53823291506) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 70925010280529) (leaf 96217938927759)) (.fork (leaf 4522421) (leaf 911196409186092210183895384112)))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 831958574674898568059919368264)) (.fork (leaf 46734143692805) (leaf 4309289))) (.fork (.fork (leaf 42334217707533) (leaf 95110776053773)) (.fork (leaf 58006419) (leaf 44535522664463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 693292363247137775041065943048)) (leaf 70927023743073)) (.fork (leaf 53330676293663) (leaf 54319569))) (.fork (.fork (leaf 57285435) (leaf 69825498701855)) (.fork (leaf 80823433846787) (leaf 26)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 585)) (leaf 4358451)) (.fork (leaf 458543538941) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 67626206978075) (leaf 55990941)) (.fork (leaf 4440531) (leaf 4292891))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 437468783299)) (leaf 53332287332425)) (.fork (leaf 4374813) (leaf 70926889607277))) (.fork (.fork (leaf 139105067229307) (leaf 136903761928345)) (.fork (leaf 4407759) (leaf 53286355050)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 35737416605713)) (.fork (leaf 48934106505241) (leaf 138004750229731))) (.fork (.fork (leaf 58203051) (leaf 4342033)) (.fork (leaf 4440557) (leaf 1247920940039705221737177874552))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2982568ca610052089a4a4c94914c12b3e53085c7044d2b364228a60959715c45304ac984ce2982563c6c314c12b161f68a60958704145304ac18f06298255fc4ad14c12af60d98a6095770cac5304ab994be174c5304ab794be0b3c5304ab58e4a2982559ca6108a2297a558ca610cd6297a557ca5f07522982556ca61015a297a555ca6110ae297a554ca610afa297a553ca6104f2297a552ca611116297a551ca610cb6089a491c92314c12a86530821b14bd2a7e1d88a60953b02cc5304a9b90c2298254cc58314c12a5e1428a60952b1b645304a938b5e064a548ca65020d2946528849d04bd29ce5398a6d08961c6c42480a5096221fc52e4a8f940618ac06b8a88951b13e45018a8b8d2e2a264a88324950b2934451896912ce07fc0aa85bb14ad2a1e536890b1212240c5438909120629f410e89a513522a142974a8790c6269c4d6821d0a5e172c0524a8594f2172c0f28a8390922a06258887e94ff22d44848903073614740158a7494fb29b416280a50cb2172c258852f10fe26bc53dc1e514f3206c53c88d311aa1e6c201806d079929e6525875b01a21a3c036879b11b2100a53bca4d114607fc0aa85bb14b529d610e89a50a5d29ce2ba8a6d836a29c637a81e5103629bc53888d511b229b2538ca71047a188c37a829d03ca218c036898b080529c606883cd0eb6292c469879b130a261c20188630a8e0a743114a6f91ae236c536c89b14961e6c535c68f0eb529a612b831d0749299e0e4868294cb0e6c16280eb0c7e227426b80b90ffa032c3a74a6386ce100a52fc81714bd29862a08a5f8c7a0dea52eca5d11fa241410e89a710c5297629789a5135a087447f886294b7289c5168a59871e25943274a57871e28943274a5584be281c3bf4a5384be281c3bf4a519076293e3e88a4d91460ada525c5af09a129263868468948f1f4c2344a458a2211a2521c64508d129061c58468947f0c842344a3d806a11a251dc87308d128e62c68468946f074c2344a3588d20d540bd4a3388d2201c0bd4a3188d208a40bd4a2f88d219ec0bd4a2d88d20ef40bd4a2b88d21d040bd4a2988d211ac0bd4a2788d205fc0bd4a2588d20bbc0bd4a2388d20e8433c4a2188d2029c33c4a1f88d2213c33c4a1d88d215dc33c4a1b899614d250cc3430a69285e0238534942b19e42d38468942719e41548468942319e437f8468941f19e42158468941b19e417083ba941719e422f83ba941319e40b883ba940f19e43fd83ba940b19e429883ba940719e405b83ba940319e443383ba93ff19e414483ba93fb11a40c680be93f711a417d80be93f311a400980be93ef11a446080be93eb19e434082ea93e719e41e182ea93e319e406282ea93df19e43a582ea93db20bc29a49eb84ea14d24f4c6cd0a69279e1fc853493cb044429a49e38f1a14d24f0c4bb0a69277e0de853493bb17cc29a49db867214d24ecc0430a69275e18f853493ab14d4019822693a714d4438822693a314d42078226939f0bac0468678939b0bac41c867893970bac2b1867893930bac12a8678938f18a405f49c586de02fa4e1c071017d270641080be937f152c05f49bd8bae02fa4ddc2d5017d26e639780be936f0eb405f49b5817e217439f49b3817e0a0439f49b1817e100439f49af817e1e5439f49ad817e133439f49ab817e071439f49a9817e0d1439f49a7817e012439f49a5817e225439f49a3817e1a1417549a1817e0324175499f817e1d44175499d8b9214d24cdc2c30a69266638c8534932f0bac22480be932b0bac3f280be93270bac28d80be93230bac08b8000931f0bac2618000931b0bac2fb800093170bac19f800093130bac4468000930f0bac2d18000930b0bac1538000930706a40bd4981806e05ea4bfc87702f525f62c8817a92f70a540bd497980c605ea4bbc80b02f525d6116817a92e719fc0bd4971878205ea4b7c17b119611a24b6c17b0bc211a24b5c2e302f525a60bd821f08d1259e0bd886d08d125960bd86e308d1258e1ba822692c301e4113495f8aae089a4aec24b044d256e1e283ba92b31d341dd495788e20eea4aac16f0775254e1dd87990cf125461dd83790cf1253e0bd81130e7d25360bd84bd0e7d252e0bd81bf0e7d25264588226928f051c11349458f7a089a4a1c4ff044d25060f68226927f18c4113493d86e6089a49dc827044d24e62a98226926f091c11349358d3e089a499c22700c214d2498c227101214d2497c537044d24b6113822b0a6924ae11387430a6924a6113846d0a69249e11381810a69249611385df0a69248e1ce822692431fc439f491f815e1cfa48ec85b0e7d246e2fc873e9233223c39f49178b4a1cfa48ac73f0c6a02fa489c73f00ee02fa488c73f105602fa487c5550e7d243639f86a3017d242e39f80df017d242639f8487017d241e39f8307017d241639f801f017d240e39f88a9017d240639f82bb017d23fe39f8711017d23f639f8441017d23ee39f811d000123e639f8797000123de39f84cf000123d611382990a6923ce09a822691e31ecc11348ef89e2089a476c1df044d23ae30d822691d30d7411348e78002204c39f48e5800208d439f48e382820002470c62d0001237e000877705d5237600086e705d5236e00087a705d5236600084e305d5235e000835305d52356000805f05d5234e000880505d5) (ReplayFast.packedGroup 6 0x29bc5ab891314d9308647585490e05307e3798a62983b013c39684fa98370edc57487fe98272c845678c12983319041e84c178d7214e407e4c15967e286410b88251105304e3ae8ac509a53046589893909560532607c7b10d0530365a2882514fa257435d4c0b83fe1592604c9db164227b4463878908b61a644414c07964227b418d845a980b0b9439c4a69944a28b4517838f14d2097a601c3490c4e0a1a5c5cb8b0e7130065c4800897072e0c57849f58f1e2b7c17385e500060bb413e885904261fbc06181a70e0202c45d8807d03862cbc0ac89a294672e544b28b4a946b28d43bf8a33097227d41d24a77876629dc16e4bed963a2fb25ffc301013927d651889f512ca193c12f8b4717fb0c740ff825697af1b5c5eb87f697f72b544664a5987be0e1c287870b14b12fe652384fa97ef18ec0714bf584b2001c4b54bf38ec2115a5f6c6ef0d7d2f9e02c8be6972b296c1d283370972214c5ca877f17da097a544ca0314aa2a225f3c9d915ca14ac2448be700812fc628186a703b52f165e2877e974f1d3c3438460949b025c1c78a4d0ac92f5618d805497af282c547877f17ae259452d8bd5074a0a5c25c8ba697df2a3422b4bd78dae1fdc547843b17ae2d2c14b8ba7951a2e9a5eaca31146628d4327825f0efe1c2c2f8838717a92fb645d8a2f17d70f7c327870b070d296e21d81ff04ae173c18e83df04be0e1c287870b14b52fa61f989d502112e6e2398b9a973305d45cc4a5194a21492539c1f914e5295652a854c97cf2dbc1114a578876295a5e8cbd10ee92f9642988bb04bd2f665ec889097c702ec00183f50bc52f8611884a90c312dc65838a1b161e1dec5b8825b17bf0b942504bdd87ea000a5edcb390b8625fc0ce4bd987562e444004bd7945628cc51a838f04be1dfc28785f117ab0f7c45d885297a71c541c94bd18c9e1c2c3214bcf965e268a5e6c3c90a0e06c25e4c3df14af0e1c287870b14ad2b6e172882895db182c4ef8b0716d21eec25a8859062e127c1f1877b15da264e4c98ada96972d2c12f8a2717922e52529cb4b04be294c5138bc989722f241c74bcb8cca1aea4faca3313ea097a5dcc5bf17712f2628783a507be173a5e3c5f10c552f161d284b896eb29cc0fc889d09ae2dd405c4b7396e61ff25e1cb070ef5298e5728a62973f29442928b9e97830c041244a778246015c3e44a61963a298252fc85f112d29861b1862114c2045452f4a55827e29541078a518062294453b8256977f0fc43384bb381361c545d9876c977b16fc3284bbb8a060f6a5dcc20300c92ede18e8a4f012d2ed63f786c89767140c3e283db026216fc5d88203045e01925d8c87515de163a5d7c3b30246015a510c301028527d65158a35071e29a63bf8a4d14d212e24d1c9a313ea27ec510818295db2bac57689d6975b035c3fb4bab8ffa2ea631f80b909ae22725d3c45710bd2e9634b845694ab06ec0878a5507492e8e0a1830105b52e860d189d6973f0cdc25c8a550cc9284650882fc973b2cfc1e84b9b8a662e6643481cb0b620df45394b9791361e6a5caca070efd2e4e3b687149723114c0be4b8f95462c6c561895b913e256c26c4b8d9636113456184d897170b943c44b8987ea042a5c3c04113aa05ca5c2cae502f12e0e30e812101f52e060fa8b7f8e9e061c343873494fb25b41ab49298ebe24a41204a6d94da29f42e58863135a14ba48ec14d123a07ca5becb5510c52dee31f874f113a2de606584d70ffa02e24c2c98508052dde258865904392dd63fe8b7381961d3a5aecb5d119d2dc6598822f0f1e2b7c0964b6785da2d9c0b94b6f96ca1e225b6c94316260da40f94b6b85e604843ce4b69967e1eec295888294c72bfc39d4a6f91ba298c5374a5d858a166c19884b1109219642e58a5c96cf1fbc0c44b6585ca233a5b1c6b310952d86180837e96bf1acc0d34b5d85ca00325adc8cf05ca231a541c8fd11fe14bc43185cb15052d6642484b096af03ac1628a6d0cb2172c258852f120a26244318a7916ab21fc0f24a73892e29cc0f28b539312263453c4a8b89f22a2a52ac77f140e28a45178a55168e193c4b28b5094ab07fc12b831d14a92d461c7825f149a2d3e12b831c969b2d1c3274b4b83fe095c18e83a5066e12e4429877f117628a45a4c3df0a1e0e3a5a3c8a30b7529365268154949f293c0474a6d814a29b2538c78714e12d160428832968715741264b418d520f7259fc0e50edd2cf6248819e96770c4c0134b39915e171259bc44702c12cd63f185189667081c32a4b31872e0282597c8430add2cb613286c096570fac0814b29865200f2593c87b0b2d2c9614d86f09647106c09b4b218f6a13ca58fc1e30c3d2c761b0806a9637033c3ab4b1985f2003a58bc8bf0ba12c56166872296271fb42944b11842219a2587c16514bd2c362908a5e9617198452f4b098b5e184a583ca5f06ee14d2582ca5f010214d24f6c9ed14bd2c0e2468a5e9603066c52f4aff861e297a57ec02314bd2bee2e08a5e95f30b0452f4af78e2e297a57ac44514bd2bce0ae8a5e95e308dc52f4aef94be1a245304aed94be0f1c5304aeb94be1d545304ae994be062c5304ae794be0bd45304ae594be0e1429a4ae38b5e019a570c81114bd2b7e29d8a5e95bb08cc52f4adb8b5e22ca56cc5af095d2b5e2d7832e95ab0ccc5304ad3853e)) (q (ReplayFast.packedGroup 6 0x2c6c49187e7157a13625dfcb4304412dd659d882c94cb26244c68a7903ca263c431887f139629945ba83f105ba298c3384c3392d2259c6194a8391ae23542d5825903de243a537cb1d0f6d297656780e7126e07224accb43086a25642da4b5781d60b141cd810716ae0b141cd810714ba1ee44c4898d131e29bc4c6898914f207944c788ff10c621fc1628a83073612dc5df4a6f94f229bc431821d03ca21fc2bc8bbe936b03ac162839b020e26d44c489b314f530e61a083d0951726441188a8b01fe259c4b4865118722a345c9864f168e294a61ccc390b7d268e4e589c903322c042324b9981962e62597cb2f0e8a268a527c911038130de4fb89fd0d8d306643c8c18985f21fc27a4b9f907a183c4974c4f89ba1022606c40909ba1b72620c9db13b2277c4ee8931146228bc516896f0efe31044c689d9181a313c3a780cb0ffa02e426b889d0c7e2dd407582dd14ba2e7c3dc8a6e973f26244c68a7903ca263c431887f189e29941f889db02522e7c3418a31189a0a5c517877f139e272c4988a2d0e9e30bc065809b17321c543b6863b112e30dc25c83a512b6293c55b8acb157a2b2404b81870ce216b407883e7072a216410c878b10a226da620cc41151e097c52d829717ae225c31d876d0e2a026c5368c2f06b61a0c54085f110a6199445d86bb07be065c52b4b9f93b224c45ba82dd1586256a543c8e90c01313e4c48129189e13bc4ed89d9126228c43d886830e9e1a1c23083b30246015c543899104621864254809b0e2a1db431d889713b6313c3d8868313be217c22b8a8d173e1aec5c9819713be264411886190952026c38a876d0c76225c42f8457151a2e7c35d8b9312ba2a2416b83af068e140c353893113b2276c43789dd131e26344c48a791672303461d858514ce313c277899104621864254809b0e2a1db431d88970e9e1a1c23083b30246015c28586ad116a1ec43418acf14620e6c53f851d058a00ac14b80eb12321f2416e8ac300a60f3c1b48a7494cf313c277874f0d0e11841d9812300ae1ec43418acf0bce1cf40948a6703ca273c4e58a85168630ac561895a98570b7453987c9113a03ac26b8a5d01721ee439a8a6f10c621fc25883f118560d340298b1f15622adc5628abb14fa19c40c38b3704f603c41f3809d04fa0d3c0bb8c1b167611e4596808900aa1e140ed4a87852e2a1c07587c905ba2b0c4ad4b9394d22a32606c10707360b140758c4f09de276c4ec874f14ca1a1c3d884610d060ecc09180570f920b7456189310252256a48ccc4f10be299422b87b1151a1a0c5cf86bb032e29a2533ca2f0efe313c2778991046226244c68a79131e276c4ec89dd126228c45168b45048a2a3c43785e7150a16143a78c3b0d0e041c230839b14ca0ecc16286190f62048c07584a90d06015c04d8acf0a161f2438a86ad05ba1db445a8a7f00562b0c31d851d052e014c5338897123e217c2978457134a2a3410e8b9f097224641d28a4f012e29a45698c0c951f26441188989131a29e44c78c4117ae2a3c518896f17262e545464b9388ae0a5c5eb8b93112e1b7431d83890eda102438a809b132208c42548619185e2dd434182dd1586256a547c8970b0a18ec61d876d020e1c5404d84a90c322992620ca2d04be26441188989145e3134620861907be12a445d809b10a61c54547876d0fee18ec5bcc6d7112d2a1643789910462276c4ec8931150a1cf44ef8931145e28b45468b9f0efe1aec25c83a5149e025c2ca8b7913be2a345cf88930d752de6349895d14d12a1622b8a85132208c42c083470a060f6c2df865101fe13bc518898d131e2de4431898914f2079443f84b110de04a44ed89d912621d3c622868708c20ecc091805718861f244ad82dc988703ac6214a85812e2a1444b863b0eda1c5404d84a90c32312a5c9c99104622e4c6254c4f932208c454580ff12ce194453485bf151a30e2625c989131a29e40f2898f132208c45bc886310fe12c4518874f18962644118898918853136543874f18972eac0754a85946228bc51686d710be1fdc14b8a8f150a214c12f85651175310e543829710be225c31d876d0e2a026c2548c2f0c321a0c5ba8c4305b9312631d876c988f248c0e64c4595962b1c16e86830f622dd2527ca4f063a097a621cacf1586014c615c3cf06d230aa5dbcbb704bd2e4e30c885f0952225c04d863b17252de651888ff120a242c537874f052e1ee442f859b112e12c431d8c2b0eda03ac38a863f01362de2547ca8f0be21dfa620c96712d2295a61fc3e5155e15aa60fcb1b183d30f64808907185603ac31f889d09ae02e43fe80cb0e9d30ee01f841f027629bc198886298730f6c22b85030b020d1a61bc85f151a115a61ac0d1079a1d6c3cd88d3149530ce5a58a6916992a2e4c88a03151208c416b80ff0ca216fc1ed8503068e16041d78457052e28d45454c318c4e0d22617c99114da08c4616c4a903b92ebe5d7850a98570b1442486590b9629d25bcc4a9113a18645bc495b9636248c4ad4c299636248c0d58acb0399309e4ae830501a92d3e5428b4f04bd2a064c88a8f04621fdc19382830ada16a4221807f091526ce4da89b3136226ac1628a5d15061ee410e8a6f0cb22a044314c2580b62ac43834c239626040434887029757032c5d54a6d97361d3a5abc0eb14ba1ee44c4898d131e) (ReplayFast.packedGroup 6 0x24f45c64b7192da15145b849a193422c541304a1f943e2d040a94d8d92462c6c3044d8b9646031a6c4c94b166e1c826c3c94b166e1faa6c2c94b166e0b2a47ccb1511f21d226c1cacf1642180a6c0cacf1642014a6bfcacf16420d326bec9231636227a6bdc923163613626bccacf164207226bbcacf1642134a6baca1f16821f3a4f8c9f1164a14526b9cb2113da116a6b8cb1f038d284659e8a10932b2c444ca84309adf2b9458d873a970b2c6c5c24b2996362b9423249f393e62ca44fe866c9adb27cc59489fd0429264e47a83f5092a264a6b5c8f508de03a44c94d6980a2100c3cd859b1955359e47a86b3062e264a571caa109da2b8a584cb1b13ca268a4f7cb2313de2c226b2c9330c4e052431b4d6392661bf431b4b998e9e2e640c34a7385ba29cc05c84d69ac3061c3a987349abf0874338851d07e129c610e86710cb229c26aec21d0a3a041a5fecbfd04bd2e6e12f82c904e52fde192803b0d2e1cc252ac325007629542ec4ba5974a0c925d6cbad06492f5e14b841917ae217c0254a5f94be0a5a540ca8105060a5a46fc8df03e204c25aac1db17ee2d52616c2310d0630b45cd4bbd84622ef407f4d5b8a5e03ac2e54d59805614ba5e8cbd1071d302e60580969aaf17f420c4a4b8c2e019452588ab0725355630b88ab013529b653682bf0c2d2f4e0328bd3149529463bf86bb14a212e25e3cbc70efd24be31384e7125d2a4e31383d31525354e313828e9aa3189c1b54d4f8c4e1b7a6a6c4dd01b22a4a6a5c4dd039d352626e82009a8f13740ec4a3782421ba451b49d782420f844eb4d4582421f0a6a1c1210b3d35061fa80f513ad34fe1fa85009a7b0fd41844d3b87ea0a8a69cc3f50c0d34de1fa839895e30b940348af09a6b0b9415a4d3385ca19f2698c2e50145293e05a827f149d34be05a8864989720c43248c4a92d720c43a3896a9a5b20c43d5892e94fb20c420a8a7c9a5720c40f44d299062161a693c8310515349623781e115e1348e23786b113ad26de2378455136d348623787e09a3f11bc4434d1d8602139451b4d1b860219bc4db4d19860210e268bc3010321345618087f29a270c041c84c578ad20b4462b490f8ad207bc4874d118ad20d62687c569083934362b484829a1713a4178896a956b13a40088ab49a1313a40eb8a7c9a0f13a43c88a4e9a0b13a43b18a929a0713a445e4d0189d2203a67fc671041209aa67ec67107360fc261ac8630b0a0cc409d4c2f90c616146178c3499f71acc3d48a3699f31acc40a8af099ef1acc24f89d699eb1acc10c89b699e71acc1df4cf18d6605a2677c6b30b2533b64688c4a99d71bac53e4ce9825e29f2673c5e714f933960c2896a99c7119c4a94ce185222ad266fc1d5125d3376206892e99b7005462b4cd98f4a315a66bc119149d33561fe8a4e99a71b4c5274cd1898a293a667c4e1149d33363df890e9997109c4874cc980ba2a4a4cfc481133d331e0958a36998b0a4c51b4cc3882228da660c53d15e132fe1af8af0997b1de44eb4cbb82d626da65cc52d136d32de3fa89b6996b1c7c4294cb3910a18aa658c715013532be07582c4995b0e6c0834a73913a29ca535c41f14d532ae3dc8a6b86ce29aa5c1cb31170604b25f3cb1b17cd302659f8c08970f136c4f58b13167e14ac0438b869953222459f8a190dc2302260bcb17182d30865898c20923b2c4c48e4c27967e309a5eacb3917a92fee5988bfa994f2cfc4414ca5967e17ba651cb3f0b39328659f8334993f2ce402a4c9d962e20fa64dcb190b9932664998792992f2cb426f4c95966a1092649cb130e05324658c844e96672ccc00d4b1d963a1e02647cb170d7132365a1843499172cc42094c89968619d2643cb3102593216599830299072c9c0e14c81964e131a63fcb431141254e4a9861498fb2c7409c4c7b968602ea63ccb19117131de59c88ac98eb2c5c07e4c7396720672638cb39091d31be59c831098db2d0c1584c6b968616d2634cb2700f5319e55c871c96572cac1cf4c65967e0352631cb3f08f1318659c85c298bf2ce40124c5d962607ca62dcb3f0d25316658987c698af244c3934c55962610b2629cb130a093146589814c989725bc35b4c439656147a5cacb2b0cbd306e59f804098572c4c0b9499f92de229253fcacf14fd29765908a5c988b2a2c6224a4f9292293a623cb1b188d2e3e49f8b8e94c72c6c5314bb196622ec2571c99f15c52a4e5518a9294fb2b4453e4c259686309261fcb17187d24a659f8928985324d42268c28983f278c60f4b9397260d2a542cb3f054129d609887c50ed924663fc836c94ff2c8402981f709a5299e59d86a4951b2c7435f4b47963a0f9a5d5cbab0c3212a45a34a8995120b5c2c083af08ae0a5c51a8a8c98770b943294a578ee224dc609498588321db42fe863a972f034c06d80fc91b32cac0764c358a8e08f41e68c3511b223545cb4c35930a30d25cdcb9b0e9d2eae3a78bab13692a062d48bd780fe237e2458b55888629b62b68a4b94960d6c5364a4b864e26441184a6b94d6292a61eca8f187a12c2547ca8f16aa237c46a8a52951f23745c9886294a7226c53c4b47932208c25c9cb93168e02fc3e082ea968f2d1c39f8713017d2d1e00087db05d52e4e5c98b470002145c1754b478e7e0af405f4b93817e052c17549b3963a093c3db4a7b926a))) (q (q (ReplayFast.packedGroup 6 0x280649c810118b12eb622e8cc8941328245008bac9a1725445d24d89993a294e6a486dc935b07f459449af9b6a2ea45bf8a8b09dd242e6d488b51216242448189a91ab226bc4d689a514a6357c5be4ddb96022ca263ec8b718f929c62178d72935333f44d48a709a1b0c546bc4b8b98f62e2c5424ae5995e2a3c5ac8cfd1ab620745724ceb93be14ac60d4d4b8a56329a6c3cbd31892160452f834717562eec5dc4de397c230b46f18a8e91c30ab45464d6397fe2a326eecac31af5379629f8c6e9b4327cc5f44d2f958a31d26f1cc3d159e2eac4c78b591bc621bc14384050dba34bc21d8a5b1862340c5488b73175232bc6d08d9f1502282c5e28bef14be379447f88fd11d6356c5b68ddd11d624446248a0d17a2282c5e28be5139a2c4c0fd80ef02a21f345e98b5517962fdc6b18963003211ec5a48d0715da2a743ac88de9ac724446b1818f1a0e2acc54a8a9d1a1233f446f8b490f762dc26b1cd63166e149c5768b489ac724446838ab3153a342446f8b490eb22bb26eecddd16e62ea447588ff152226246cf8c3d153632ac2558c929bbb341c6ee88eb11fe282c5e2898912f2358c2db8bf71b0a1e2c4708cfc9ac7358c4aa8c931a9a37826eecc9309561ad46ee86009bcb2d645b98ba91b3e32bc5bb89a51ab63794437811f080a0a1c6a78c310dba3524694855b1b0e2b1c5a18b7317522d646578b77134a356c4828b0518922a445068da115022f4452d8be5139227344c48d9f1a96340c6a8843b187a24b449288f511da23a45368cab0ee204046ef8dc113b233ac6868a2517d60c64264819499d72d246758ad31bb633f46c485e519ee28646e38bca9b132bfc4ec89cb14ca2ca443e8b3b18a62f4c646870907ae36226f2c287186204046494de39bc62d645b98ba91b3e36045568aaf1bca2ea46cf8da1195e26945bb88eb159e03e407387d5192617fc44c8d2d1a0e25e46854de58ee2356a6f1cd7f1b3e2dcc5d44de1895632aa522cc930c8e317e5618d7a91c335245628c9d192631d447087371a9a18024fac22f13e9361e5b98ba916b232bc5bb89a51ab628346d08a8117a22f946cf843b1816361c5ac8b73175228346d08a8117a2296c5f2843b181632bc5bb89a51ab6367c5588ab715762b0c5628b991b8233f462f8b4912ca2fac56e8b0514162f145e889c9139a26ec4288bf7148a2c3446f86cf1a1224cc4ae8bcb13be374a522c0f1139e27244e58cf9072a36fc58e8a45004237426c3cb7718922f4452d8101160a324c48289c9139a26245488d0d187a249447a88ed11d229b46558771063206544ab8893188e2f2c6e08b0913ca361a6efc1631af537765518b9e9b0f28646c34ddb9312340c08089051bb2314c6498a97153223b46558d8902da027c61f4dd9920a324c64e88e902da32aa6ebc9cb1312211c2f28dd59ade2ca41348ad89ba72c246c3cb651979317e56e8a0d17a2296c5058bc517ca10ec6058b05139e27246818a2512da2c2c5f58cf90bca2c245e5885117ee16dc29f8c5f18ee03046c388ed020231626e8ccf908c62efa6cfccaf16b20f3c1b48d9e9b9f324c3ea8d7e9b9b0f3c1b48dcb9ab22dda6e4ccad116a356447e8d5c9ad3235c46d889b1ad12a065bc8a81189232c45d54dc79126165462d4dc590de258c2bd842119ce2ac46c04dc38a4e29f26e0cb7314e52a262c08a8918662fba6dfc9cf139603c45a34dbd860a339a6ddc43718c5296621d8a58996b2e6c5fb8a551866297a52aca0312a229524d3cdb5134e32d453b4a2d94162f145b98a5b14e632d60948a7a945f32bc6d1cb7317512a3e4c48a8f1b46235c46d8d6897ef280c27c895117ed29a65068a0b14d22f1400e8bb697a3282c5018bac973726245bc8a81189231346588db2975b2f1c5d64ceb90de10ec6978b49181600745698cea9967280c6598bad92a22eb2659c9a712d2259c6598bc7173628a45178bd0934f269c4b48967196a2f945138a2d17a130666aa8893183136e66d488b5121624244818da31b6f33f46af89a51ab131c64a5894d18e617ac6384db5921636846d14db393222f826d8c98b16a136be4818da9121624246ac8b771b4536b64b489671b57302c526898b944a2d326d1c98f1b45261e6d08ba916e62a2c6074c2f985e261c2c2859b0275261e4c3898b14f136a63568baf1b4f2a2c2778ba69b4b242c4818a8b16a613bc61a8ba71aba2ebc35688b49b472df45a94da196b224244818caf1b3f2b946ad49a395f635ba572c9a516ed2436486890b0c01269e4b4896708762f224d4c9a9134e2df45294b318d5a24246ac8cad121630d45a94aed92da285c57649f5964e2cc44fa4bd9964e2b945ec4a6b80a2100c3cd88630b0a082436285e914d5304e27b8b131286304c601870297c72d0c5808b0b0f7627940cc8be31345367659f8be699570144201879b10c60cc46554d9b80a2100c3cd8585007e29aa590cacf16420c542694c19967e257c60c4b6d91d62db25b4ca1713be2da2552caa5106212fc2d04d99954a15a402285a09b2f2a94274833d0b412f0e4b686b307c62f0a64cca0f0d660ffc64c4d9592da03dc5e14d9392da096c5e14d9192da024c5e14d8f92da159c5e14c67943a00bc6334b41941e1b5464c4c158dc2277c60a4b6793c62c6c580899b15ca2c4c2cc840b0ed22d9c1114b8d9246) (ReplayFast.packedGroup 6 0x37845cf89791b093af61738a2109f53b3622680391b192df66568be1145d3b2e7658be1185a24e475a8de31d6e361c5d58a81187a24e44c7898d131229e45be8ecf10a23b346f58ebd025221bc4ec8e5f1b813af64ce8add160a28344e789c91416272c4e68a0316b23adc54089391d9a37ac306886f1d7a3b0c5968b7317322ea457b8d5b0ee235dc5618dc110fa298c2f282e717222f7467b8cf917fe286c66285ad1b7e319c40c89f4992f005c64b4a1d943a288c65f4e9394323a4a6d1cda31d753b2e5f08bab1d6a26246268a5f17c23134540898f187a263453c8b7d185a24e46f18ecb10a23b3a765cb4516b237ac3068ecd1d7a283c4ef8bab131e26347658bb5133a2c144e489cd141e3b2c50c8a649da32dcc5d48d5a9d9f2dec75d4ecd96f6367a532ccf709693af649c8ded1ab62dcc5d44ecb965a09445078e3316a9283e5058709056629445fb4a15942a283c67b4ebf9d722f8475f8ecb16e62ea46578ebd096e2992765c9a51d7636dc5d44a4591d618946498c5d16221f7c2db8a449bc30b7c6824eb38d7a3aca762cc9318ba2c443ef82b3148b13ec5aa852b179529965f088eb11fe24e475b8eb5185a378c1b48a65185a0da447588ff12722f8461e898f148a24e46f18c2d17c22dcc4c78a731d6e2a045e88a0d13122bfc1b488eb11fe24e461e8d6514b637ac5f28bc917963b141028ec717323b0c143897518623782532cd8712722f8461e898f148a2dcc49c8eb7150229cc57f887d13b229941738bff1d8e2e64761886f0f1637aa522ca45113632ac255816319263b2c62f4a45927229143ea809519263774765cc4f00993b262558c929d8f0ab45f64ec588762f745c48b09182a302c0ad8bea9acb23ac47f89390c1a35946f0cde1192537ae5e88a0d1416296c5e28bf71bd62f92761cabb164125d654d88eb12720a1c2028c311526340c6838c5d05be25d43848d849acb2a6c55188eb129224e43068ccf1992324c62e897505be177435a87090566361466e8d6505ed2fb64e789cb17d929164748ac3127235dc1438d4f1862291262cc83718b13b061e58d909d7f3ae45f08c2f16e62ea465781b91d7b33f45474a6994162f145068bfd176e29a40ad8b4c9d7732bc5bb8a8e9ad317ac6bc4b7d9ad22df275ccbe1152130be4c7898d185e23fc61a898914f130be5f08c3d185e26945bb8caf1b6e2ea2617cd69185d3ade5bd8db49d6b16041a38bbb14da35546248bab14be36d45d48be116e536de5f08b729b5336a445a8909120636da759c25118a13ac659d8c629d5f24e4596860b1d5b2fc4755c6bd18a13aa652d812916760c346be8acb176d3a9e2958bf09d4b10f46284ea384ee333a750c923025233740d28d7a96572cac3238ce29d3f2b2c3268d7c9d3b01cc6054e9b80e631d274cc82318e93a5e54d845d1d2b2a4c66a4e93824e12245424e91887e0d046324e8f8b7a2d42555c7af16552ab65568aab19b92b5652d8ad516a13a365618d80972b1af42fd8b94949f293c0414dab968a0f6454281991b55334e6948cd29d17149c4798ab1155e370e6e18cd29a5b2f244a28acf1a5234ac73e8d7f18ca2ab43be8d2c9d132b146bb4e878cce2a746834e85904a1eec52c4e83904a1eec6f94e8196ba35ba5e4c43b032e1c3c5e44d098af6342273fc86f1b0235fc5588ac701ce339c6d54e7d887625146c08a7f032e2f2273dc1970e1e2fd2726cacf0c1a21bc62c87d50d6a393273cc2431a5d39de5fe82b9090a36c273ac93d158629fa739cbfd028a01d47004e7197fa154427e8e009cdf1a2c5a64e6d8d1631da735ca95199d39a65858bc29ccf1af462c4e658af6258c4538e649cc7398c5fe4e6595a6339a72dcad31cb5398e12281eb1c0139867308bfc9c97392c5bf4e3191e638c2730c7bb104a380272fcac31cbb317c04a8d769cb716f46734bfb8ff22fea72cc1991651395e6588b2d0e0a2fc472ac6bd18a5394e6bb87d51925394647681fb18b9393e21e8c649c9b35dc5568cdc9c9729ec53b4e499272391e0808c929c8b02ac4ae8ce69c871a845e54e4195a6323271fc43f060a37ca71ec075028a0a945264e3b926e2b146c04e3996de328a71bc08717e138d66038c789c6728646a54e31953a199c6674e2f89563082639c94d129631ca716ca951bf92d6e4ed82a5033235cc5ad89ac9c572a5c4788bac9c5305b461f4e2799462dbc4d64e25966e11d46678a9d14e9388e0868dae96cf021c5b34e2190fa2f9a70fc70f1c3b065c6f949d793ae197270dcd2912062a545628d071b0229fc4ba896a9c3330cc51a8a5e9c2f32c452f8c4898ab17ec6324c5398a6249c62a4e159962312452f8e13945628c452c4e11926e383e0738d7e9c13149c7044bb5976a32ea5c5c1991715383660a8d549c170e9c56acad519cd382654a88f3199d381e4b18ce69c0b360449e8ba714ed37ee4378a31145637d46fd4e03946228ac5fe8e019c022d42526ca4d181638064b28b4c9bff22d46af8cfd11fa35626fec8f310aa333a6fdcdfb126e35fa6fdcdf510de24dc0738d81169a2ac45578b491bf302ac667892d19cd37de49b87711afd37d624282b91be72d345a44df18252313c6f586dd1b0137be2fd8b9c9bdb04046294deb8876121415c8bc89bd32f0c2318c7a91bb30d446b88db11ba366a6f3ca971759)) (q (ReplayFast.packedGroup 6 0x2bec4778be118ce276c5488bab1206297c54a8b17185e375c2a489391d8a27045b189390a922bec0a789db13da240c5408bd1141a273c4e48a051416272c4e68a5f12222c5c6cc82e716ca2f745108bff1782345c68c88c709f6301c6b98b3d137e27145a28a43151a33ec5cc896d147a051427e8a39142235d467c843315c62d2c55f88ef152a240c0e88cc9193a31d459188c5166a2fa45eb82c719092d2e117843b14b62d2c5f48bf7058e2f945228b3317d6302c2ff8bd7049e03344268c4a9d8b2bec0a789db139e272c5408b171b0e37841028009180e3b144df8abf151a2e62762ca0b1cbe296c5e28ec517ee34040264977995625dc5298be118ce3afc5488e2f021a30ba4bbca73021a2bec5f08c6713b6272c5488a95162e30bc2a48939095630840268d491b0a2e6462b8d991bc208144bb4c5785ce2ffc4bbc9bf11c1361655f82d9193938be6748d270bfe24d47174e5f8c1a07446648c5d061631d26f0c9cb13122f7469b8ad91345366657d8d989b172f846338a911b82362c0868c2e9a072a5449b881d158a23bc5518949062a3b0c6c48287080a1b745498d031a0e378472f8d491b0a09740d28c7512ee1f743b38c570c4e105c4a94c578a862ad272ec935024a101472e4b9f91de2a8c47f89491a06341c6c289771b2e2ad24aac2ff17ad2d2e21d8b4a94c717fc61a8d291d8534066a48e98946710ec5194d8b927215244778aa3152a25245648d8b14f604946938d011a0e34142ff87d91926298c63a86b50e6e25545cf4d8b959224e42a488ef11a62a5447e8c351926191c6bd879f1a4e34443ec8a2292ab25546c54c35952a23f42d5804d1a2235245114a5397c2294c4d28ebb1b6e2ea2529ca531d7e2df461e8989131e2a3c5ac88db19563b3c5b98c3518ae2a3c7678ed916b22dcc5d48d5b126a058c6bd8c4f0dba295c0548c2c98af29cc58c8a8f16b22dcc5d48d5b02da098c75a8eb714162eac52f80a9185a295c3b8886f023e1b7421d8a5b18ae35245e28a0d15022f445f28c3f1dbe208c03982391b0e302c5b38b549dbf0e8c5fb4c35987a26244c78a8f16b2236c6558b731752356c0b682631d6a2674582898d14f23adc5408bd1141a272450589cd17562c5c61a84771dbe29cc4ec8dd9156e2b1455f8acd1bae30b45cc8cf703ea286c50c8bc90cc633ec3068c5314fa282c7698bc494fb2fdc7698a7c9bb32dcc61e8eb7151e2d6446d8989131e32ac5d48d5b131a29e461a8edf14e6276423b893902da098c75a899d160a28344e789c91416272c4e6898917563adc52f8a81187a2c5c4c789bd179218340e8886f1c92314c6ec8c3f14ae249454c8b35185a237c57d86631bae33cc5af8cf71436286467d8a0f085e361c1178bb1179e33643558b9901162d1c1028bdd1b3133663728263141633641f48bf71a562942674c9351592377a63ecabf05b231f253ec5b717953b4e5068bb71ce23b4c6df499f9876267a6cccd99134534ae18c889303292f264ec8477127226745828bd1141a27244e68a5b17ca2f245068bd11416296c5e28be5087626e44ec84771272267458289cf1392273458b8afb0cc6375c5fb8cf719f224cc50d8a1915722d245e583050b6e37b42d585ff009a34ac53e8d4918ca30fc0ab81af18ad2f266168de314ae1dc46f58bc9023e315c5e5897f14322fac691826f18293b7e23b893902da098c50589891502263c5648ddf0252349c6278d4f14b617fc3ec86dd178a39246298dd9187e295c4968ab3185a3b7c04f83e902be33a466d883519c93b7e3318bf694a7294c4d28ebb1b6e2ea2529cebf16fa294a470c9cf1396238276ecbdd1db735bc6ccc26916513a7657d8dd694a72a3c76788d716b226344c48a79131e3ad45b98ba91ab6294c5b9899d160a2a5c75b8a8117a228344e48a0b139a2c5c5d58b13127223a408084771826324c616860d009a276c21d8a5b1a922f144fa8b9917ca07d45798e9d15922b345398c0b1bae33dc50d8cfb1b7e15447694e9d95e628345e88be5133a2c144e789c91416272c4e68c17193a2c545468205072a2ffc6a082db1436301c6b98cfb17ee154474e4a53986a3b645478b5916e62ea46ad8a971d6e2a045058a5313ba2a3c5ac8b731752356c54b89cf1392272c0548c2d159e24dc52b8771023e0a1c2028d4f1d962dcc5828a971546235c5cc8d99156a2ae44ad8a730b322bd46b785e5137233e2529cd87015230b452b8a5310de208c52d8bc507462fda76ccac5015230b276bca0d17a22f9458289cf1392272c6b785e513720e8c67c8bf701b601cc46f8b0d18153b565a38a8d01322682769cbff176b0b6c6b94a2398ea327440688f893eb2afc22c8c9c982704043b88c12966732143a28b329d971d7422c8d8894a72b1452b8a53182d36265628d891aed3afe75f8ecb17c2319a765cd651d96263c4c68b7d17c230f44c48a791b362f841388ece981b2b0c49a8a7b181a2c82633c8fd16e62a3c5d48d5b16b133165a4801d1815236e4828ed09b3730d446b88db1b3535965f08da3951e28bc67e4ecb9d7e3b2c5f088fd151e2d646ad8b7317513b2e75f8be11d9615e46d14ec593b62f444e589cd18ba3b143848a2117ee0b6c6034dcf86d221bc30688eb120224e46b28dce94c723ac49c8c9318ba1ad43848e5f95362a8c4a48d031a0e) (q (ReplayFast.packedGroup 6 0x27645bc8bd1141a272450589cd13da2bec6f08dd7001233dc50d8a1919862f2c21785b7180e32d26eacc0f1d1238ec7618b1f135e2bd46eb899f19ee2c145838daf19f6271c17385731ba936ae5988e23181e2b1449b8dab15ea2c045bf8dad05b222dc18a8c7d1af2298455386af191d36ae4858dab151613bc6588c49174e36d44868a0d16f232cc0948ce914ee27644378b4f17a22f941a38bbb1c862ee458c8b0513362a2c2778c49174e36d44868a0d16f232cc0948ce914ee2764401886f169e2f444e489cd1c7631c41d18cb49b5736bc58c8a8b09de32c46248ba71b6a24345068b79196604a46748a7713b224dc562886f16423a2471d89af163e3962532c9c9139a2c1c50d8cf69cb328345a78bd117ca273c4e589bf07ee2a345fb82050d420f645ee8bcb1cb236b2638c96912ce208c3508c7117962cb450c8a651b55390e582899b17a227244e589cd1db6179458c83a319ee38ec5fb8a191c85271e4e789cb139a28845ff88e1168e271c5fc499f968a28345a78c4916f22f445058a1b143233ec5e585b701ba022465a8dad17e236fc078872d0f0a267a47cc8f9135626c454584ef174e2ebc3568dc9151e37fc54b8a2b196231245bc8bd1141a2f945188a5910de07444da8ba91c0624544fe89f711aa234c4c4898d14f2263c72e8d9b151e2ebc3568dff152e21bc094860d15162c4c49c88e914a633246ac8b2312ea2ddc53b854913b2324c62e87d5165a3a245f48c0f16c63a726cdcd9b14b204a449a8ac912b5366e53b8d9b14c62a3c54584ef174e2ebc3568dff15f627b44cd89d9152e31245bc8bd1141a38645f28a590e7a074454584ef139e27244e589cd0b020d1c58c816717ee2d6c57d89ed1336276439e8c4916f22f444e48a0b131a272c4e68d991b423a042f28b651646021c1ea8cf7118e33245f88933143235cc4938c0c96b7361c4118c3f18ea2c5455f8acd16fe2e045268a8d16b608145e58bdd1a8224ec21b8e3f165224cc7584a63981e2b1449b8a571ab22ddc40e8b2118ea32746a98ec514c532ae4cd89dd18922de45e889c9139627344f68afb13463a042f28b6502ce021c1ea8cf7118e2fdc5f88933143232ac6b948f99962312472e858114be2a2c2778cb118922e9c5d78a0d16f232cc0948db5151e36a45e88be5139e272c47c8a8f1b522a5c5068cb118922de4659886f025207443068db517522a2c2778ba7169e2f445f289cf13960d1c5dd8b13127223a46648b2312ea29dc4ec8b1918ba324c64189d9127232c46248a8b09de273c4e58347177631746498b2d0faa1af47448bf1181e2bec72f8d9919020b9c59a8bff192d320657d89d9151613bc4e789cb131209a46cc82e71722344c5ff83ab1902128c6ab8d53157e2dfc5c08c5713422a3272fcb13196231245bc8bd113122ee456c8709056634c465a8ca91795320e59687d50d7a3a245f88c0f15f637844d1820500122e441d58c8311d2183462e8a97151613bc72f8709157e32d45c08c0699072ee46418b35192d320e6418bd909461da46ab8b391b5923e647c89351592256a47cca771662388c6078b19121324dc5628acf152e21bc0e88db51752242455188d711a631d464e8d531d1238ec7618b35162a355c47c8b1f168a2dfc3d68af5151a2a945ff8ce102ee2ae41c08dad177f094c5df4e238152388a598c98f166226946d24b39959a354a6f0c9cb17ba36646f04c97987e31d458a8abf16fe2e045464d5398ea203464e49759592256a6b4c3151ad22c82531c61111f1344649b85ab0bfe34446948b2111f1394e49b860d10de394a5e0cb2d0e0a3ab26c5cac9126a04a44ad4e5d9d6e297c5bd89b4981b2f2c5a285fb12ed30be50c8d409b432bec4ee840b1b323a042f2808719e22d8c6d04cab97962d142fd893b12ef15846324a53927223a408084771925391e49c88e91c8d3afe75f8a53139626245f08a9116e6319c4818a95120223fc4a48bab131e3ad44bb8c2d158a207449b8cab14a625dc61689371d7e20744e58be115222dcc6338bab1206297c54a8eb511de30bc4778937103a2b1454a8c0d1cba362c5e08ec51a5d30be53989d9185e30b440e8937158a234c53188ef1546240c54089491bc6324c62e87d50d7a1ad4744886f050e25d46f58d53125e2ce464b4c2f985e157c68b8d2f166a2e7c7618287080a2a4c6838b23166e1cdc46f8ae71a06361a5cfc9d912062e645cf8af51d02361a655ccab1a4224dc40e8ac512062a046748e2f0252313c61786dd1b020fdc6f54d2194e627646908937103a12ac4758c210bfe386c44c4d21985e157c4cd8d21126e0b6418a8d889a432e6457a8e811a421f643258d171a5224ac53f8d8112d6365c4b88ab49a430ab45628a0d1392282c4e589cd1a5e327459a880d162a2f5c4708205072a348469d8d3d0c6613ec51e8a05131229243968a4713e2321251eccfb14872c1c68cca1b1a81340e4118d0295cf266c20585991d0230ac5738ae911922d7c6434d179782192a5cfc8d3103a2b1454a88fd1a5e3274406869b104623e45cf86109d03266c20585991d0230aa5e0c81d1c361f62762c81d11de234c49b88fd101a23e470d87ac9b1724dc5628d89193a02543ec8d271af525de75f8a5313122f845488b7318ce240447f898f12ee294c5f08c67021a3ad475f8a531b16) (ReplayFast.packedGroup 6 0x24e43068c4916f22f445068be5151613bc4e489cd13da276c5c08c0717ee3b345e58a1913ae23d46cd8b6a9d3f361c74f8ecd1796286471e89d71ae623d40048eb3171238cc5f84e0591ba27744cd8e05151613bc6248ba716f22f445068e1917ca39742c08347157a24ec6248b7917a228345f28a5910de04a45458ead0816266c4ee8c4916f22f445068be514b21cf454589cb15fe307c6558e810bca303c0438b1916c62fc425989331baa24ec52c873d10de38fc6bf815712ed37562918bf69d5b29dc01c820d181e2b0c62380951c3e35e255ecd8710f22af42918bf69c0b2f2c50c85890966275c10589ed1722303c60f8a7715862f445068be514b221bc54584ef0a462fdc58c8df51c092af652c873d1c7e10dc55e4c5991d23162752c70911d231746f688eb1b9524b649c8c63125224b47524e55951613bc6248ba7175e1ab45bc8bd1141a38645f28a590c1a2a3c2c08347165a3954596893918922de45e88a0d17ca296439e860d0f42049c2198ead17ee2f2c5f8892d1ba939566c38e55165a24e46248b7917a228345f28a590e7a183443c8d3117ee2f04382892d1bdd39565e586e1055e2fdc5f888e91ca937be6f78bf097f32fe465348e98d2218946e54d3194b21cf42db8e3f157b224c4944b13957a2c4a4a7c0951b9a35da5b5cc510556324a603c6d1180e2dac5ea49679962312470c8a8b09de39742c08a5f174e2ebc4b38a0d196231245bc8cb3025236d45d48a8b09de2e9c4a78aff15ee29dc53d8b7e929f253c54583471a62303c4748a0d196231245bc8cb30c1a2a2c2778ba71b6a2f445f28b8f14ee36ec58c89d9127228346248b79196621bc3068b4f17a2324c7298c5d0faa1af435a8ac7155a35fc5f88dad12662d1400b8bcb16122dbc6a5494f921a32c46248a0d169e2de4659894f129a2f445f289c91416272c4e6834717762e544d389d9188624b447a8e430ab225a44ec8939141a31245bc8cb310de252c54589c91416272c4e68edb1a6217941738c0f14ca2ffc7618cfb135e16b47638dbf1b5e39fc582899f19ed25a65dc82510e120acc5f88cb512d22f2a721ccb118922de45068cb30956183458c8c5292cf2cc4741c271037236ba766c93502523b324b4ca1912d238cc13784b51a3e348c5328b051d05310e2558939141a32c46248b791966183458c8c92934f24e45068cb118922de46598129151613bc5d38b4f1b6a2f445f289c9139a29dc6ef816315962b0c6c68c0f167600e44f689db134e2f2c47a8a191c7a33dc25a8a84972b12ac49c86770c1a32c46248b7917a20d1c5dd8b2d172a30445dc892d18862fc41578bcb165a1cf443c88931739310e3d78c42972b2cb4093843317962e545f84e839b5e33ec60ec509183925a64b489671d0536ee49c8c4916f22cb45e08c5d08422fda5c7c129171d34c625b85791b5d269e49c8a0d196231245bc8cb3025218346da8ba9151613bc5d38b4f17a22f944d38a77170223e46cd8b191925366e4ed893902521af432386b517e235ec6c68aad15962cec01c8933179638f46758bf9980235ca47cc93919622eec5968ead18a22ee435e864717e23634157838d17952c4e3f38c469d6724e47594ead92722cb42198eac92173afc4858eb49bab38fc62a49d793ae12ca76acb7f1702344e6898bff1da9242e6588c4916f22f445068be5151613bc5478e5d121626ac4d88a2b146226d452c8ba9174e21bc5d786ad1bfe375453b8b13151613bc4858ba7136a32c46248e5d151e2de45e88e19141a2f9470189b113562ebc3568dff1baa29dc5158a3114b221bc0e88ba9122a27f44fc89f711f2273c4e58bf91b3626c44d58a2b18922de45e88a0d1c322f945188a590e7a26d45d48e03122a16041a38cab1b0e2c644cd8a8f151613bc5d38baf0d5a37fc5e88a0d17ca296439e81d1139e27244e589cd1a622e9c5d786ad104630fc58a8dbb157e11647218c749b7727b44ec8b7f17022a341028bff17ba350416d8b29126628646b98b3b17962d1449d8dba9a63059c5fb4d9b981e2b1449b8a571ab22ddc54a881d1a5e32745908e891c762cd458a8b7f163e2d146fa8a8d17ee2ffc146834f193d2fe66e48a8f1bfe21bc0e8860d1312263453c8a8b131e23745fc8989131a29e44c78dc911ba276454584ef1bc2366c5478dff1a6211dc2a48dca9a6324e455f89d91bc2135400480f31bae32c46248e19139626245bc8581068e34c471a869907aa32c46248b7917a231e41738b6116ca32c472b8ca911b22f2c5f880891ca934c66b78d991652361c56c86571a6235145918b6319de28145018e5719522f545f489ef16e92c8e5fb88230e1231d461f8c5d11ee0b6447286009b3703cc0048b811c692fe66078ac514ae13dc6ac8c8f1ca52c4e57a8afb16fe303c18a8937162531c6069806f1b95390e6ac8a9516ed32ae2cc8caa991f23ac5bb49ef8bea27ba727c939126628645e585b71c9e314a6eaca2b1462296409489351592256a589ca571d1236ae6ac881d16ed242e47c8cb118922de45e88a0d1c322f9454584ef1cba16041a38a5f1b6a32cc485890d174e2ea40e881290b1621bc5d78ce914ee36ac54584ef18922e9c6da890b121a28345bc8cb3025233a453b89d910de18345a789c91416272c4e68989162624e42558b1918a6324c47a8dd51626))))) (q (q (q (ReplayFast.packedGroup 6 0x226468388550f162fda6eeceab1caa37745b68a2316aa2fdc6e08b2d02a2361c57f89d91796122476d8e850a5638e273dc94311e22a6c1b48e9e984724e44788c230fd22fda601ccfd16f632ba5eacde7131a262453c898f17aa2f846b28bab14be3ad45478b5918ce3b3c5828add0af230b4601860d198e356c5b98ba8980724e45408bd1151e2d6450689cf1392272c21d8b7317ca2ea46ad8d9f198e300c3b885ff1132370473d8d29153e2bfc4ec8d87143a237c76d8ac70bca33e4605492192860f3c4904e9f990e3322710caff1c412e8e5d184fa99f32c3467c4de795022f4454584ef131a262453c8a8f141a263c75a8de71962312452f89ab136228ac5188be514b22e9c3068baf0d5a372474f88dc9bcf379c54b8b171d6a23c44698a8117a226344c48a79141a263c4e68bab17c2297c54189a512263ae446e893916e62ea475d8b2f1af6152421d8a5b146637046478d8717ca34444ec89a51392272c4e68a0313da053c6cc8afb1bc217941738b650012359c5108d7319ee270451d84fb14b2085c5a04d11985a2b146888e55125e3aac5b68c9317ee2d245aa81510faa2f2c6698b3715d92a0e4c6898914f2263c5ea8de717c22eac75a88f1151e2d646338a8313b63b3c5828b17141a273c4e48a0b139627345018b19137226ec6478d87147e24e454b88d711aa2b247528a531a8e333251fcdc115f637846cc8dd719f200241738b6519ee28fc5a08d1d00ea29c2541cc2d18262dec6ad4e9f965e294c6e54de7952e3ad44788a8117a226344c48a79141a263c58c8de716322a5c75a88f115022f4454584ef131a262453c8a0d131e3a7c6588c4914be26ac4d88a2b14622f945d38a59175e183466486ad1186372454188dc9d3f2c6474f8be71d6a2c645f08e951396370457d89e11db62a3c5f08eb516323a546e08b1713c22bec6eb89ed17562d644c6898914f2273c4c789c9139a33d45be899d1372198c46e8a6519ee285467c893314322ae4682896f15022f44529860d0bfe226452d8a3312d62f2c5fb83051a112f9e5f38c2c9bcf361c22e8de71a9a296c5198be51ca22a2c2778ba7175e1ab45488be11962312452f89ab13623722728c8dd1ca224c449f8943128e2f2c50c8e15162e263c4e4898d139a3ad45d58be1185a2dcc6e089ed15f62ea46f08dd719ee26ec65b8ebb0d96335c5fb4c8f952e24e47284bd596fa2372541c93918b92f9e74f8be1151e2d644c6898914f2263c6338b7d17ce17fc5418d2914ad2f9e46e8a531a093a7e4c6898914f2263c75a8eb911ba24e474f4d059ab62dcc5d44e95952e235c46a898d131229e44c7893515922a4446e8e951d4a294c6a38ccc9ad32aec6b4492f926e2b3c4788aa312c6149c6698cd501f224ba73dc45d11e2288c2ff88991a5239ec6824ea58bfe349c4ad4e558f9a108462e4d11958a01346a48d531a223272669ccd31aed337e59d8c4699af01bc42a8cd69bbb23c449c8c930d6a191c5518ac319be3772728c8f11ca13a7e4d28e951d7636dc5d44a2391e2288a702c9371d85259e49a8ac30ee235da62ac95f12763152511c1fb18b939ee5578d769ccf24e40778e669207240c6838cd1080a39ec6c04b5d96ba2e126a3cc4f1a92351c4698ac914452a4e54b88f1152531964af850d18c930d649b8b2d076a0d445e58b5512be39ec62a4e5188ba39446a6804c9d2b2a6c4798e9518ba226468286951a0d35ee49c8a9b154623cc4a48549159235ec56488d30bfe30d46938a7a9af7324c32386b51af6337e66f8d0502493a5654d88f3031e230c74a4a2394f6288a485cac912b535be4ec8d6e953f23c40058a9f1a093aae49c80ef1d55331e1e78e46943b24e43b883cf1aed300e56189390ee20f3c6bb8c031c8d2a4e22e8a92942b17945b28bdd142a28746634cdf9272317464982d30c8e337c6278d7a990f18344798c86965f183454d88f30a9224e46648c87999e1cac62e4921992624846bb4c8b99162cbc6434ebf8b9e2f1275aceb51d7e32c46248b791cba242c4c489cd139626344e4898f141a2a2c5e88a7909de38644b389ab136227dc4fe8a2b146224544da8e03174e2ebc3568dc91c0a32c44b38e9f13b22bfc49c89ab13622a2c2778c49174e2ebc3568dc914562de45e88a0d1c322f945188a5910de1834701891513fa27e44fb8a8f131e27244e689891cba16041a38e551d4a276457f893918922de45e88a0d17ca2964437860d151e2a2c4e5887d1db617945c88b63080e2f9c49c86d1193e2f545a28c0f163235fc6fb87d51ab2323c6494be797ee2f9c49c8a590e7a18342db8e3f11d2393c62e88f509652f9e5e58a1917ce12cc5f888f50d7a20dc6284ea59b0e3a945158bd1141a2f945188a590e7a183454582b310f234c45fb892d0fd2387c6074ea5979628647528bf70fd2303c6e78b771ab21dc41e78e491bee35dc47a8b45158e275c5268aeb04f62e2a74fca8b09de259c5d389b514ee24e454584ef196231244b38ba7175e1ab45158b7917a2283470c8be51462296443781290c1a26d45d48e03122a27f44fc89f7136226ac54789c9139a39742c0834714f62dfc57b8e9f127204a43068cb118922de45e88a8f165a23e476688eb17962ddc3708d5917ee1a446f64e9f9d3e24e4561894f18bd3a7e60789ed13b62e0474f812914f6) (ReplayFast.packedGroup 6 0x2b14437893714ae35645bb881d1c1229fc6f94bb3966a036c5d94dab8eba36aa549cd0f16622dcc5d44e2983a2208c7148d591c5a2dda676c84d049e33b2687c8db14f226ac52f8c4919622f840548c2d151e2d644378a571ab62dcc5d44e2795ea389a689caf51a260b9c76d48db94f226d45408a8f16b23ad45198e131356297c6248cb117c230f446d8b731752356c0548c2d1a1e361c3ae8a57050e1b745498d490c0238a441183a317ed343e519843b0b322a3c5ac8b731752356c3ae88db187a2a044f1893714ae1dc408f86dd1a1e35247658aa7152e18040b68c7d1dae30fa765cac513c63b2c60b8ed797322bd476b49b5936a353c4d88a5f189232c45f08dc1151e300c4bac129126a25d24dacd4f134a26c452f8c4919622f846e08a8f18062b244898a8114f23ad45198b7317523aec4798a95136a2a3c6a789a51362297c6248cb117c2300c5b98ba91d762a5475a88f3141a2a045e88be51b822b244898a79164e0434616893d15ca345c6a98c7512b623cc3cf81251a4e313c6f88e8706761b745fa8c94936b361c0868c2d127a2b9468b8c7510460fdc5fb4c318c8230c2598ca8f16622d62633cbe118cd353e5708baf0d5a353c6588c4914be26ac4da8e1314ee2a3c4878dfe9a9f2f846b28d4f14f22f840548c669a9f30b46a78dc0921f04a449a89749a9f24f45648a8f16b22dcc5d48d5b14ae0a1c6a7895a9a1b2aec6864b319ab623f475d4a79951613bc75a858114f22e9c5d78b31121e395454584ef174e2ebc6dc890f166223b45068915173632cc3068bd117ca26246268db3196231246da8a8f139e272c49c8deb14ee242454584ef174e30cc48a8b9b141a32cc5d78b3111da24e43068b1918ba1f343658bf694f326344c48a79131e3ad46f38b7d1362269452f8c4919622f8475c8c3d11ba3b3c3008ed11a523b4425b8b7c9a5330b44a188ed151e12ac6948c931b3e2dcc5d44e5591da283448a8b9b196618346198a8f127212dc4c38e550f162fda487cdaf151613bc5d38baf166223b45068915173632cc3068c33151e24e44878579130e39544288bf6921f2a2c2778ba7175e2cc449c88ed141a24545cd8cb30c1a2f445f28989189a36cc6588c491b6a2a3c4e789cb1b7237ac53b890f1213261c27b8c93121212ac4864deb927204a44ba490f91da2c6462e86630f9a32d2694c943134a3b3c4768c3d12262a045e88a0d0c1a16ac2ff843b14b6349c694890f1bd62f941b48dc11d862bfc5cc8bf518162fb45848bcb12be05446964bed85ce2ffc4e18bec97eb2b1c53f8d81003a2fd2618c95f10f2224c5ce4ed19bce2df44d88a5f189232c45f08c3d134a3b3c3008eb5131a262453c898f1d7223744768913151e300c7688eb51502379c5be89b114be31246588be1131a262453c898f1d7223746188a8f134a300c61e8ecf0c0224e42558c211d7636dc5d44ed1985a250c27b8ed1187a16ac2ff88991c36243a768c4ab19253b265628a951a2e3272767c8ff1d9d33565d48eba98632a3c4d28c0311da18346188a3316e62ea475d8549152a335442a86cb17ed2df65708baf0d5a379c4c6898914f22a3c545898f1d6a2df47098dc90c1a23744768a2f1d923b445f08cb11b9a312470c88ed124230426e6cc0f128637342558c929da32df4633492195021f343f48bf69d93379c5708baf0d5a2df44c6898914f2263c6e488dd151e37fc49c8e130c1a3ad44768a8b09de2a3c5d38baf0d5a26a46ac8b7711fe24047644a2f951e304c6ac8b7711fe24043004c13920a241c3004b7d9bce2a3c5ac898d131229e44c78eb51356297c6248cb117c22df461e88db11ba18046098a2f0af230b4476860d12862a3c2558c931b3e2dcc5d44a2f982621bc3068eb5131a262453c898f1356297c6248cb116fa23744768be1151e2d646b28a2f185a2b144908ed09bd7250c5618dde98273ad44c6898914f2263c4d58a5f189232c45be88dd11da379c5f08c3d151e2d6446d860116e62ea46ad81ad182615e461689431b3e324c2ff8d29151e2dcc5d48d9f16b2356c5408df710a237aa609c98d131229e44c789ab14be31246588b7d11ba2f845478b5916e62ea46ad8eb511da35945178c1318592b8654584ef174d26a623b8e489d93152476486009c272a045e88a0d17ca384c52f8c4919622f84633cc671d9d28be75a8de715022a3c5ac89ab1222297c6248cb117c230f446d8a2f0c0226a44768a8f16b224e42558ae10c1a324c23b8d5b16e62ea2570c9ed17a22a3c5ac8a0d139e272421d8a3316e62f945d48d5b08ee05b472485ff009a349c6a48ce9187e37044f08de115f6198c5fb80db00e6237c6058ae1161a32fa6f3ca8117a22a2c277898d131229e45478a0d131e3ad46f38bd51962312472e8a5f135626c45158a3117ca29645d3860d175e1ab46e48dff11ba39ec6588c49151613bc52f8ba7175e1ab45068a8117a238645f28a2b1462296430689b1135623c45478939184635645bb8a9b19922c646434e7b981e39ec5bb8cc71ab12f565478de717c22f544d28c03131a262453c898f1d72237475a8939096e30b45678e9f16e62ea274fc8f11d76367c54d8e9e959f2b3c49c89a51756297c4788a8117a22a3c50689cb14b628cc5b98be517523aec6cf8a9b1bba26945b98ba91d762a6c5408a3311e2)) (q (ReplayFast.packedGroup 6 0x26da65bca35196d346e51a8d1a9ab32ebc6ac4cb9946a32e251bca35146d330e51a8cc2997728d465d4d5d9b4e357267aca3519e9357e6d38d5e91ef23dc47d8ce0946b28d45f74a818842360272dc95d1cb531260fa8d72962724d45894ea38c4a3a8a5e3c513169927fe4a08d7c97e704f471d4a09951613bc5478abb158a2dfc67e8ba9195d2de649d85bd1b8d29c64ed8a709747278457d8ba31ae5254619b84f912a22de45048eb517e627fc5d24bf396f2282475a8bc717e5369e45a8baf8d5a369c5d74b7996f231246588a811b663ada53ccbef14162f125f7c99117de3ad25decb73177a303a75ac581068e3ad45478a79136a388c7418da8936b29e44da81b915c1388e7118a8b09de2e9c5068915173632cc6da8a8f021a261c562897513ba29dc49b8a0d122a2e6c659886f1b6a2ea46198a8b09de2c644e18d811d862dfc57a8e589c473a0c5478e23130e2eec6d78a8b09de2e9c4c48c4d1b6636d46dc893d14ee32d44f18a8b09de36e45068915173632cc43789891b6a2ea44e789cb16323a2265acbb9141a24545cd8cb3100626246268db31962312458c83a3196a0e0c4118c729d1324dc7448ec3163e344c5bf493d941a24545cd8cb3025224f448548f391e62a6c5d64ae1936a2b845d786ad150229e45458e5d17c232c46248e1914be26ac7098c7d181e21bc5068bd117ca28c451589ab151e2c642918bf71bea37ec6fb8dca98fb26d41068a789cbb39746248cb118fa319a705c9631c1531f64da827114f12a9e5538a9718fa304a4daca8117a2283475a89b51aca26c44d2891314be31246588be119a6361c4b68afb15ea2c04616893717ca302c437896b15ca36dc5d44c0b951e300c21d8c0b16e60dc45d48ebb15ca23cc54a8d171a5d25b66b289b114be3124658891314f225b40868c2d15ca36dc5d4496d92da26d46b28a8f134a26c452f8c4919622f846018cd316922fac7678c3d1d6a361c7158601017a074453c8a8119962f844d289b114f2278c5068a0b13963ad44118c6916762ca42f282e719f6013c4e3810d1ac230b2665c3f717ed25ae49b8ec3173125b66b28a8f1362297c6248cb117c2300c6698b49163225b45408beb134a26c452f8c4919622f847678c3d1d6a21bc4898a79021a30b4562893714fe25ac6658a951bfa0fdc5fb4beb934a26c452f8c4919622f8475a8a79141a282c5e28b7317523aec5f589a51362297c6248cb117c22dcc5d48ebb1b0e29e475f881d021a30b275fca25134a26c452f8c4919622f845b98ba91d762a545058ebf1d9e30f475a8e2b0c0221bc0e88a79139e272c7188d8511be2e6458782ad12aa2a345ff8177021a30b456289371a5e38ec6a98a7f166a0dc45a28bd7169a2efc6054beb97d620740868c2c97d738245a8495593622c542538955187d2d266b28cd31b0e26c452f8c49196226d45408bd1141a2f945a48a8f1aca26944d88a5f189232c45f08c0316e62ea475d8a951d6a23cc5068a8117a228cc5f28a5b0876334c6c38913136a2c6c53c8a2517d604346168ac5126e2b9468b8a7f1a5e2f6c1438b3506e22fdc6a88c0b18622f8c5e54b49963226945f08a8f16e62ea475d8eb508762d242938a59009e300c54a88f314b63b3c61e891314f2278c74b8d070c0210143258d851732271c173810d185a2b146628e7d16122f2a5edca9511e60e0c4118855149e2f6a662cc0308762d246628c0b16e6258c5698ba91d762b944798a950a4e370a6b0cc3f1a5e0b6454a8d6119a931a61c18823187e238c6344cd3951e35944d289b114be31246588be11806244c53c89b513c63ad40868c2d19a621bc5908ae51b6e2ea2590c937158a273c4e58b211d122c7c5b98b9917522bd475d8edb11e63b241738b151ac5334e49b8a8f134a300c5628ecf187a26c452f891313c62a045e88a0d0876296c5b98be517523aec4798a9515ca345c6698a251692149c4978d0719a2240c3008405103e2f2c6878d81186a122410b8b451c4d334e4798a0d17a228cc5f2893717d6039c669885507ee2fda687cb7317322ea45728d8491b7102c4cd89c1185535965708baf0d5a2a3c6b28a79136a2b845d786ad15022f445478a8b141a3ad42c0834711b6343c5498be11962312470c8a5f145628c45f28e29141a2f445f28e03146228ac4fe89f919621cf440189e3175e1ab45478a8b1396166464c89d51be6303c57d8d9905ce2d945b0816717ee38fc5e583b51b3a30245f88b451c7a12640398e6516922d346388e6c993316645068bd117ca28c45158cb1100621bc0e889e3175e1ab45478a8b1392272c4e68a03193228345e88be51c0627ec4fb8cb1175e1ab45478a8b1b562c9c5988ba9175e1ab44f18a8b09de273c4e5898915f636642f282e71632059c5af8bf71daa2afc5d98c3f18ea0b6454b8a2e9b57303c6d58ac5081616645188a2b13c6272c70e8bcb091228645c285e517222d945b1826f0ee630dc7498c9b045e1bec53a8a4d153239e264ccdf3181e27b457d8d990bca2e445b28b1902ce33dc137800d118e2fdc64c83b5091230ac5c383d517e235cc24c8b451c7a01cc7374e299b0e37cc6078b191c5628bc5478e2902ce2fda6b2cdff1aca26ac70b4e3f9276143471f8c6518aa2cf45f88351010e2362737ce6518ee39bc5a44e1d928a29fc70e8d809be7) (q (ReplayFast.packedGroup 6 0x10bc57d8ba314e200245ee8b891a76366460a8e0d149629b43318c671d76157c60e8b531d662fc2747cc2d1aaa383450c826f096a347c7478b051ad13a3e4e589cd1662013c4e084fa9ad3267467b4eb391d63aca5fcc21713be2a241a38bbb139227345398dc1177a2f844f6842f1aaa383450c86e104de2fe4691899d1ad1287e5068a79176e280c6858a1f144e3a3a50fca0d14f22edc685859514b61cf45fe8a1f1b8e2de44ec8c451cb629e452d886f02522a241a38bbb11f62ef46148a729cb72d345128c4116a22954569895d1cb6256404f8c6296f3283453c8bb71a16296c39e8b791b8e37145068a79176e342c2ca8a5b0e7a21bc0948a89068e2eec5fe8a8b139628945a688fb068230b45de8c0f12522ea45488c29136629cc5cc8af51db629944cd899d16a62cc41598bb91dba08144df88e096f32de45a84edb95ea28144e58a030bca18e476d8b751359371e6e28a0d14f22edc6858a5b0e7a263c4e4898d139a27b44ed8dc717e624cc4cd8d41021a02a465b4bf3941a29e45db8d0b0b2a296c39e812917fa2de44498c2916a224a45128b4d13662fcc4ed8a8b09de2e9c5d48a7716fe2bec69f82050b722d1a5f9ccaf195a2d4c2db8a550cc61b2c5984a1f9276342a5a3c9cf140a272c0fa8b469b8b342c5068a79176e296c437812915120d1c5dd8bfd139e28144e58dc516a228945a688fb143e257c6aa8be1185a2dcc4ed8595185229cc4d98afb173207d469f82050b722d1a50fca7914b61cf46e34b47968e2a3404c8a1e9a7f2bec50289cb14062f7469f8b291b322dd26e2ca7914b61cf45bc4d698d962b8657d8af314f22a2c2778ba714b604a45988ba914ee29ec5bf4ec1941a263c505898d14e21b2c65d8a35146e286c5858ec09baf059c54584ef131e26344ed8c490d962cc467a8dd71c95329665281291851301657c8b01145924565068a7917fa2d444b28b4d10d6295409383b500b2296c3068a89068e2eec5478b59196235545f88e65176e245458684c1180a2b845068a7914b639945db8bfd12ca2d344378a8b09de273c4e48b73181e39dc6b48dc517e62dfc5a98af901e233fc6e88a0d14f2296c5128b511cca2edc5818cb1044a2a241a38bbb131e26345778aa115ba2b7c53a8e0b060a342c4ef821717f62ee42bf830d1912178c0028d3b146a013c4da4ae1975232bc6568b531cce18945704c0592a22bf44638c05191124565068a7914b621ac52a8b51024e2a241a38bbb1aaa39945db857b19622ff44b28b4d13be0ed402c89cb139a262453a8ad51cee24545d48bbd085e25440048d391a7613ec4cac9b5132924560938a89068e2eec6aa8cb110d629546578cad14f2296c3068a89068e2a3c5ac8059076a2fc45a98a9d1cce2b863488da897f711fc5fd4e83941a29e45fe8a25169a296c39e8933142e342c2868e909b53356c4d28eba92c329e452d873d1406258461c8d0a96f72ddc5458caf181e2dea4b1c8ed0f9a3172710cbf11c422ee26f0c6911401247e48f8d8094a325146c0491f923e35e2624c9db1891304647681fb182131fe652886f14ad392e5d48ca502522e9c72549b384da0ba42c5802d158226cc5548c7e93a32e9c6528129175229dc5898b7e9c0b32944378e04994b296c53c4a6b961e285c093854514d62e246c748d995ba2cc2520c44d188d322663d8a411911284e50988d89947328c4e88ca4940f19cc6b5495195fa29c25d2c851166131b6646897b18d92f1e587875917853ad65de8a7293232c5c5ab4c679322319a5dec9911779295652a8eb49bc726446f14be193222f82616c99118592f1671989f29bbf01cc6464d6d926e35b46ef4a29847e37da513ca27144a28a45e28bfd178e2eda46ec3f707462cc24c9c993139a27246a04dc99b922d4a4a0c99112be2ef46078a73152225045ce815116a726244c788dd16a52f165e28eb492c33ad44af8961174a25445038a509bd33ad44b28a0d14f229545a88bb70796398c13d8a1b161637a2751ca771d75281e4b28a29140e2d42685ceb51406282c5288d0a9adb04a452d8a78978b2f14685499780de37f2535ca17028a27a45424b97962e2a645cb4c3992762cfc61c4e3393be0abc7194dc5928612146e24b939726226c5354a9d91d62a726b4c9371ad1284e50989971ad927ce509899713e5294652884f8978b2f1427c4bc192722f02750c9351d4124661c1891897f327a45fc4e4d92863932553c6ab154d3a4649d8e909b8f24ec6e34be396362f8a54eca9d1d4527864f08de09d5723b47554e6791da399a763caf71d8d3a2e4b18e8a9c8b0c147224dbd92ba36f26dfcaf91b7d2da63058b689a1b24dc6864d9993c23662534ca6917dd268e4f089a29b4f32b46d38d5c9c472fbc5198129185126d64e689cb138213ea75bca8b09de2e9c5a9898f131224d449c8a7711ba32bc6564a2d97de28b45cc4db391d602ac3128cce92b32fbc51982e912b133865f78a330e7a282c3058a5116f325745bc4e21967e388275ac9911d6923ee563815b14b926de67e8d5f1b4f26946ac49ad93b22bd44d64bfb874e2fea5e5c371109a309248cc3fb123123966ac8b7691cf239c4728cdc9c032ff434e862f1c01363649a844d1b1928be5d78a2e9b932ebc6e44dff975e37fa4a8cbcb12a133fe6d38cfe94d7369c5354a35946a) (ReplayFast.packedGroup 6 0x1c245f88bb919d612247548a729d1f189453c8a5b03a22b3454a8e9a9bc32ea46578cad15a62d4c53c8a5b0c1a2a3c5ac88ed1bc22f345d48ad31516303c61e8c2d151e3a3c5068a79143e39845d48caf195a2d4c5fc8a69176e2a241a38bbb14b627244e688ff12222b2c6088e071d5e29cc5dc8b5109122c1c50b8d6a9d1f3a3c5bd4de194aa1f3446d8de11b5135ae542826f1ad6348a46dc93914f2296c306862512c52b4e5458c0f185a2ea46578a0d14f22edc544834717762ff452d8a8f15a630b45d48a89068e2eec5478b5911b635547118c2d15120d1c5dd8ba9141a29e45fe8a25169a287c50b8b071516303c6578bf914d22edc52d82e9151e27244e589cd11fa2dec4cc8cbd16ca350c60f8cfd170a283453c8bb7159a29a452d82e903a22a241a38bbb0b322ee41918371191a2acc60b4b859ade2e1457a8b3b09122e645e58bb89c47356c6d48caf151e388c53c8a5b152a265c46e8a549c4706e467e4ad396a225945698e23169a29cc51088fd16f62d744cc8b05143e085c5fc8a69141a29e45db8a5b05d22a3c4e489cd14321624691827104de33f460a8c1b159a295459d8dde96bb35547328e8f14a9288650f8a0d14f22ff44b28b4d042e2edc5698caf17f229a452d82e915120d1c5dd8a8f16b2272c4e68d5b1b52157c0278e0709f6355437c8a21143216245ae8b65036e2ee460f8c1b19fa2cec56683711919236e50f8a17144a2c1c5fc8a8f139e27244e589cd13122f344cd858914ca2e8465e8d231192211c21186db096a345410588db11fa244c5bd836513ae17b44f98e330a5633ac0438a3909f609c44dc8c2b1ae22bc42148af515ad236e6578a0d14f22edc52d81d1151e2d646ad8da907ee295458c81b919fa2b3454a8e9a9c0f149c7034b5d8b3212245ae88da9c0f2b4c7034bf993be287a534ca1f141a29e45db8a8b14d22fe44f489eb13ca303c5488acb16a52fe65068a79176e2ff45fc8a25169a1f5c52a897d12fe25ec50f8a5b0cee2a241a38bbb18022dcc5f08cb115d22cb4435860b17722fc419184eb16552ba65748a79141a30045b98be1196229a4544834717762ef45db8bfd17f228945a687d714aa25f44c0897b143e285c5a28a8b09de2e9c52d82e90b1628144e58c1d16fe2b046528a7715f62f0c6048bb91a6a2b6c1918d75005a338c5378a61164a13ac0998aa9162a2fc44c28c6d065a2cd46424ae994f228346008a6915120d1c5dd8bbd176e2ff45fc8a25169a1f5c52a866314f228346008a6915120d1c5dd8bbd176e2ff45fc8a25169a1f5c52a86cb16613abe6588a7914b6183454483470ce62d4c4768eae980330045d48a0d14f22edc5fe8bf9144a2d343eb8a55151e2d6457486cb1ab52b2e5658a7914b604a449f895a95d323f43318eba983b287c5fc8a17144a2d145798c09187634d45a34bc395f636645b28c0898032ea46578a0d14f22edc5fe8bf9144a2d343eb8a5512fa25ec5348a1f15120d1c5dd8a5b151e2d646168c011aaa2f0c59d8c1d122236a46a1848917722ba46098a7914b62a3c715885119f930765348c2d15120d1c5dd8d551516303c61e8a0d14f22edc50f8a5b02522a3c5bd8ecf183a2ee42448c2914e52f0e6008a69185a32c45068a79176e2ff45fc8a25169a1f5c52a8a1f142e2c1c5a28a89068e27244e68bc3134a2f1c5348c2d15120d1c5dd8c011aaa29e452d8a8f134a2dec58c8e30978f29d43ac8b0f178e363c6c884b51a82281c5424bc394d230b45448347177630046aa8cb1175232bc6568a0d14f22edc5fe8bf9144a2d343eb8a55143e285c5a28a5b0c1a2cc411d8bc3150a2da43398bf11d562d4a6a1ca7914b604a46148a72983b2ea46578cad141a29e45db8bfd17f228945a687d714aa304446e8b5295d31bb418c8ce2982329e452d860d182223cc3004bc3939609bc25a8b9117862ba45948ca514e530065348c2d19622ea46578a0d14f22edc5fe8bf9144a2d343eb8a55143e285c5a28a8f0dc20f2c6008b7b1662338653c8a5b03a22a241a38a8f16321e2c4e28cfd159a2a5463a8b350486327c53a8bc70c0930065fc8a0d14f22edc5fe8a25169a1f5c52a83cb143e1b8450b8b07168a296c1748a89068e2a3c4e489cd133a350469188511b1e09bc67e8ab9161e2a145668a751676090c6364e6b8a9239aa5fcca0d14f22d445db88a714aa2d145fc866314e12fe65068a7916a22fe45e68a1f17fa25945a6821713be2edc4538a5514d22a241a38bbb151630b45de8c0f19622ea45488e8f166230045068a7917fa25945a683ef139627346708c1d0a12108c6a18cf10f96284a600cbf1180223745a949e595120d1c5dd89e913ca3ad2724c91114f2296c3068a89068e2eec5478b5915162c643318bbd181e2ea45488da916a623b47244a71941a29e45db8e23141a29e45fe8b5112ca2d3454584ef174e29c453b86cb166129c64c7898d15f629c400485db19ea04343c589e09d1f2a445478b59122236a446e8e8e980329e452d860d1d553a3e53c8a5b0c1a2d4c4768b191c912fe65068a79176e388c4538a5517fa25945a68a69168a287c5448347177627244e689df042e2fe47478a89068e2eec5b98bbd17c22bec7068c0114e13a3e5d48e8f195e32b450f8a0d14f22ff44b28b4d042e277c52d860d15120d1c5dd89cb139a)))) (q (q (ReplayFast.packedGroup 6 0x363c211847d0416380427d8a110b6617b41178e991771384658c8a7914b621bc506894314aa39dc7084943963229e452d886f0f160fdc5048b53128629fa6f0ca0d14f22ff45a68b1915120d1c5dd8a8b09de2ea45bf8de11752263c4c68a79137232dc5068a0b19862ff45a68b19176e2a2c2778ba714b621bc544834717761b2c3c58bbd15c6282453f8e750bea251453b8be31a15378652a8bbd1576360a534c4fd13b635ca6c1ca7914b621bc5068e770926360a6dfc205176e28344e7898f1392282c4c68af91b7e330c5838b0b197e26e465b89bf11c136fe5db85ad1b7d2ede53c8a0d14b621bc544834717762edc5348de116322fe45de8ac7126e36025fccb1914f228346f08b7317c22fe45348a1f176e296c1748a89068e2eec5fe8a8b09de27244e689ed1ce628d46aa8a7114aa39945a88a25142e2d3457d89bb137a02a42bc8d41197a363c67f8d3515722b340398b7f109a31aa57dca0d14f22ff452d8bb71bc22dcc5f08a89068e2eec51a8d5514e229547328b51144a2d3458c8a6910062a3c57d820d021a37fc0398c6f1bca239257dca0d14f22ff452d8bb71bc22dcc5f08a89068e2eec51a8d5514e229547328b51144a2d3450f8a171ce627b458c8bf914d22a2c2778ba7131e26344c98009196e270c25b8d7319fe2bec0398c6f194a3a8a538ca79141a28d450f8e7313da2fe44c7898d0d96198c0b38a71196e285c4c94a3594f2287c5068e7317f22edc54584ef174e296c0948a8f131e263450c8a35140629e450f8a0d1ce62c645348bb714b6200c5fe8a8f1cca2d445128b4d170631845068a7914b62edc7328b51143e286458c8de116e62f846588bf915120d1c5dd8a8f166a01cc2a78765177229d45b88b0f1abe2a846fe4c6198de37946308b77021a3562630cb83141a29e45fe8a5b176e280c7328b51144a2d3458c8a6918c231bc3e68d5d16a528d652a86cb0cc6059c3f486e1146a32dc5988dc91bfe09bc4f08acd150a29dc59d893e9707283453c8bfd14b62edc5018e6516a228945a68a1f143239cc58c8de116e62f846588bf914d2200c5448347122226e40548b0f14ea1d946308de50f9a2e0a501ca1f143229e45068e7313da2c646f08b7317c232c45fc8a69176e296c4018a89068e2eec5fe89c9140a272c4e6898914062b8452a8e8f137626f4054857919ee348c42385e50c7212d42ea820b1c662fc44f984b3165a049c5dc8ad90a9e268c63b8a670d16364c6504e8f95c2295453c8a1f141a39cc5fc8bb7151613bc5d38a8f131e26347478ae114aa287c50c8a79141a39cc4f68de116e62f846588bf914d22edc5fe8a5b15120d1c54584ef1392272c4e68b891a76350471988f513362fc462c89c3138213ec59e8217169a1a2c6768b7f168e2bca62cca7914b618345478dc912721af45d78c589d1f002465b89c3021a12dc6b98afb194a29dc6578ebb195a33f47478b529b27085c5a64af395e63122570ca79143e28347398a8b09de263c4c686cb0cc6059c3f48cf5196e2cc457089e10bb631247254b47941a29e45fe8b4d143e39cc6f08b7317c232c45348bb714b62a241a38a8b09de00244638b891c662fc4345811b1a6a33b45bf4d359a6a30ec5798b46961f2c1c4e489cd161e15146c88d931a4634cc5ef888119152e0e6d38b5296e308bc2a28b0f141a29e45fe8a25169a2c1c6f08a69143e296c4378a89068e2eec54584ef139e27245b88adf1ce62e0c5de8ab715ee360c2498b7e99ff29e452d860d151e33fc5a988ed0f9a280446d89b698c329e450f8a0d1ce62ff452d8bb71cca2d445128b4d1bc22dcc5f08cb114d20ba44018a89068e2eec6308c7707f6260c53a8c2516760c8c5358bb898df0ba440188551bfa31bc5598aaf130631aa6f2c53f1bca1bdc63b493f927e35f26f0cba9195e32b45fc8a1f141a29e45db8a5b03a218345478b591bc22b4c7398c3f175237b46f08ad30cc63aea61fca55187e29e45068bb714b604a46144c3f94e62bec61f8afb13da32bc5fc89cb17ba2ca459d8d991d362f745fc8a69143e283453c8bb714b60ba454789c9139627344cc8c1f1a8233f450b8acd00e639045a84e9b932227826cccbdd1396366469d8caf195a283453c8bb714b607445478b311d763a6c5fc8a1f14f2296c3068a89068e272c4e6893911d618946498c5d029e2c4435e870909f63a9c5e94e9b96a6307c67e8acd152a3a6a61fc0091ae62c644c889c319fa2cc46ad8073015224144838b531c8e30fc0b686009d3701bc74d4ded9bc22b4c5478b59175223f43658d5a9bc329a45068a79176e296c4378937158e2c646c04ad396322ea46578cad15a62d4c5478a791bc230b45448347177635546f68a5513ae2dec47589491516303c7678b31143e1b845068e61143224e461e8cb1176e296c3068e25192612ac35a860115462a6c66e8ccf12f233845a849d7943e1b845068a791cc228645fc89c9139a2c144ce868d13ae2e846918d1504de2f126f6ca1f185a2a241a38bbb1bc2355450c8ba9195e32b45698b531272283453c8bb7151e37b456588eb0c4a29cc7478cfd127232c453c8a5b0c1a2a241a38bbb1926317435e87091c4137b650f8a19185a32c45d48bf914f2296c3068a89068e2eec5478b59141a27244e68b7b1b522c144ce86911a4609bc6f68b2d106e) (ReplayFast.packedGroup 6 0x282c4c689cb19ea32ec6338b311972126c2ed846312a2312451b8b0b15e23b044c789a5131a29e465d8a0b141a33d42ed8951146e276c5db8e7115fa27b46df8bcd13263a0c52a87e91bad3b066aa8ec118f203843b58c7b13462cec4e84991934a32bc4c88b311c5a1b2c52a49a59b7e02a42bc89e1134a28345db8a791ce22bf454584ef174e296c09489cf139626245ab8b19122215e40548dbf13c2368c5f08cb10cc629544dc8bb715fa27b454584ef14f22e9c52d812903a22a241a389cf1392241c58c89110af202a46df89e11b462f8475b866314aa26ec4f68a8b09de29e45d38a5b025218345448347177627244e689a914ee2b246be89630072355468589db185d26a658c8911134a15e40548dbf13c2368c5f0866314aa26ec4f68a7914b61834544834717762a3c5ac89c9139a26a46d48d550202276c6298d410b6e2864685490796a632b46d38caf120a241c53b8ce91592392c5c98b97152e29d464e8b0d162a2ffc6604b5796ae2ea453b8a7b13b62e0476a8bb49b4729e452d81290c1a2a3c5ac8a9116e6368c6e08b53175233a46d48e47182536ce5a98db311d62d447358a1b166e39a2519c893125136c65068a7917fa10fc1828db097df2dcc5d48dbf13c237045f78a33151e32bc6c58cfc9cd729e452d8a8f16b232bc6d48cad19fa39ac5a94e9192763a42613ca8b09de392a4d4ca7914b618345478b59195e356c6568cfd16a623b44d44e918a1a257c53c8a5b0e7a28345fe8e91169a28945a88305184e255c6314e8d94f2296c4378a0d1cee079c7464b15976e2a244e789cb162a1ccc4c28253163938b653c8a5b151e2ddc67e806f1c59373e6e78b52928b29e452d886f128a247c534ca0d14f22ff40cb870f1b612a365db8af9139e272c4e189bf151936fe58c800914f2296c3068a8f16b228346df8a69144a2d444a88c0514aa39d46858cb715762ea465788dd1c1232b45a9891111da251c0a8891d1b5132de0048a6912a236fc58c8a89068e2eec54584ef196e38145d44cb7996e39d46858bb714f228346028a551cc6002453489511b7e2c6426a8a5b03a21834544834717762a3c5458caf11ba32b45a98abf141a29e45128b5114b621bc5478b59032e330c6fb8a090f16356a55fcc2d181e32c46aa8b9919fa2afc4fa89a5138a3aec4758e25152a2f0463a8b35193d2aee53c8a5b10de2a241a38bbb151613bc5bf8bbd1576065c5284e0596fe38145de49f594f2296c2c581d1151e2d646ad8aa713e932de6028a55131e26343c58851196d39d66028a55001229a44a88dbf16322a241a38bbb1cea38345348c0514aa2c645478b59195e2374704891110a236a47248cfc9c1b383458c8e7511ba085c6208bb715162e4468f8b09145a32bc6568b53127229e452d886f151e2d6454584ef1c0a2dfc5398ac312ce35dc6ad8b1f136928b66078a2c9c1b09bc7068be1185a38145cc4e75951613bc544834717762ea45bf8e051779392653c8a5b10de295c7244e09995e283453c8a2516a2296c547898f131a32dc75d878b1c1233f2602c00914d225445068a79144a2d446df8b19176e2a241a38bbb131e26346028e7513b2250c5d48caf1b0630b46588c3d168a0c144b98d0b042e2c240cc8b9104de328465189d3143224546aa8bb91d7a32b45db8a7914b608941dc8a89068e2a3c4e789c9137232fc5868a7512322fec4768a9913793af665b89c313823af261eca791b7e28340048a6912a22a2c58c89431752360c6078b99187a30b46588e7513b230145128b51176e2a241a38a5b139e27244e68b05195e32b45068a79144a2d4458c8a5b03a22a3c5ac88ff11fa02ac6ad89c313823af46858e451566333c6d988ef16a618040dc8d8519f92c1675d8b05137226ec65f8ab9161a29d43678ad51b7a24cc6e98d0a9d7b27645db89cb139a085c75e8b089b0732bc6568a0d14f228945a88b1914b621bc5478b591cee330c5578a091452356c6d481b91b662d4a4a1ca89068e2eec54584ef16fe38145de4e759b7e29a4004895116322a2c73a8a0d14f22a2c2778e7719862aec56189429ceb303c51649bd99fa09c45a94951976e29e45068e7112a1330e53c8a5b10de24dc6c04c05941a29e458c8a5b10de2adc6028e77126e3602602cbb715fa2a2c6078c0494d32edc5348afd141a29e458c8dbf17fa2d3455b8b011416330c4de8a551cea2edc57e8a8b181e301273aca7914b621bc54584ef1cea360c4a1cb7f14e526f658c89bd151613bc53c8ba714b621bc6568a91195e303c73a8a76937b2edc5858a7914b621bc54483471776263c4c681eb137a29e452d812915120d1c5dd8a8b12862ef46078a7314f62e624deccb7137a0e8c6c78b53142e286c685894714fe30b47248d5494d32edc5068a791416330c5858b071b7e2c6426a800914b618344e7898f1392263465f89b9196e270c4e28a691bc232bc75d8cad154207ac3c583f715c62d4c2fa875911d6327c596893918b92a8653c8dbf141a2edc0048a0b1986263c4c689c9160e273c5858cbf137232dc4e18a6915162ff45a68aa11bc23aec6578cad1c22303c5cc8c2d1962270458c80f314b60744544834717762a3c50289cb139a29546fe8d551436300c53c8a5b15120d1c0dc8adf16a62a7453a4c03980632445718abf13ba266c2a28a651a46)) (q (ReplayFast.packedGroup 6 0x2ee45a88ac5160e2ddc4a08dce9a1b24dc4988b3b1b1a36fc5ee8bb7151613bc53c8a0d174e296c39e886f17fa34345628a571af2297453b8157169a2c245128d0b16a2257462d4d0d94f2296c4378d0d126e24c459d8dbf1a762f745db873d141a2ff45448347151613bc54789cb139a2ac45808b090ed235bc4ec8d0b1b9232ec53c8a5b0e7a183454483471776378c49682b3177137265198dc91336307c5218cfd16a232bc4b2895d17522d3462d8b7316fe16b459e85fb17c213ec71b8cb09b9336fc69b8a89068e2eec4c48b5315b22a445f08bb9086e2954428878b1b912ac66c68a8b09de29e45d38a5b10de2a3c53b8caf19fa2ac447e8df7047e2ddc52a4ab1951613bc6c68ba714ee2a3c5ac8da91ab62ac43c58a54946729e452d873d14652ac649b8a7914b621bc5068bfd03ce36046bf8ab1155e039c5a68a251bf22d4252bca7914b621bc58b8a5715ca38ea498c931128a328468549459262369c55b89449d6b363465d8a89068e2eec5de8da714e524c66c68cbb1b7e2f745db8a89068e2eec4e58931126e376c75a4b4394e62c246854b77951e33f44288b76956f2adc5588d8d19762a2c2778a79141a2e9c52d886f15120d1c5dd8bfd151e2d646d38a7714e632bc5de8ac519fa32846858a6916862d345128b5112ba339c58c8df71afe36a407c891b15592d0e5db8b4314f2296c4378a8f16b2039c6f48d7f1452079c6d44ca19b1a2a2c2778a79141a2e9c6d38a77195e32b465d8a89068e2eec5398bbd1b7e2e245db8a5b10de2ff45478e011432277c5428ca11c1e36fc5c48bb714f2283470089dc9c1f1b8410b8b5314aa2d346cf8e771c1d251665d8a89068e2eec53c8d8d14e62ef454584ef174e29dc52d886f151e2d6453489451b0236a456181e714a9277650c8589150929fe53c8a0d12ca29fc5a889dd1269369e6df8bdd176e272c4ec8dda926b266c5214a7f9b1a32ec54584ef14f22e9c52d886f15120d1c5dd8a8f14ee29cc6578bbd195a29fc6cf8b529587363454584ef174e2a3c5ac8a771ab61e2c5724b8d96a62fc4733cd9f1ccd36365068a7917fa36345c68a5b10de2b0c52e8b4d126a35e46d38bb7139e342c7008dbf171204a410b809519be328a6c6cda7141a29e45db89cf1a16380465d8dbf171230b46c68b3b094a328c4e980911509369e4e78d0b19762a241a38bbb1b4e29544358933139e342c6d38a5513be182c3398b8d126a36fc69d8d3914f2296c4378a0d17fa272c4e68989158629746bc8b4d163e085c4ca84fa9b4f2e3449a8a7914b621bc6d38eab139e342c65d8a89068e2eec1da8933171a24d453c8a5b10de04a4544834717762a3c5ac8ac314523a346bc8da9012a2ea46238b73094a248a755cb531d562b0c5404eab939e342c65d8a7914b618345448347177630b46c68cb1094a2ee409380591aaa3aac5f84933985a36342528bb892472ee45f04da7971a24d465d8a7914b621bc5458a91181e28a47468da6971b273c6858cbb14f2296c3068a89068e2eec5068a8b1b1a12945c68cb11772248c093886b076a01646aa8a5517e239dc7558c0f15222d4a491c9231b1a2cec5068a79176e273c6858e011b7e2e24542809119452e3653c8a5b025232ec5c68c2c924736342528b3b141a29e45db89cf1a16380449a8923197636fc5c48bfd14b624cc50b8b5115a225944b888e7169a085c65189d3185a2b0c73b8d6d1d42295448288f7150d274e6df8b89141a29e45db8e0117fa285c5a88965169a085c65189d312662a241a38bbb122a2ee2482ca89068e2eec339886b16a62ee45f08a909b1b29e452d81291b1923fe5478b5911fe24146d449cf926a32ec5db8a7914b61cf40948a89068e2eec5068bfd151e2a2c4e789c9167e00e45898b1b18722c6c53c8a5b007224d439e895d11262e7261ccb51160e28945858b4d18720d044b0893312522d145348db1177a30b46078a5514822ea46aa8b9907962adc5648caf1b2a364467e8bff1a4a3b1c46c4b1b807224d453c8a5b0e7a28345fe8b1b169a28945a8895d15f232ec544834717762a3c53487a3177a29545d48caf13fe2b2467e878b174927fe53c8a5b007204a44ff4af99126316a58dcb1b14f2296c0948039162621bc506896516a22be45618e7095f32edc5858b0719762a241a38bbb141a29e454589cf13922ef46168c0f175235545488b9914362be44a08b530b6e295473183cb1b2a36445ff8d2513722a345984e7194d229724a0cdbf139227344ee899b1a812c6e53c8a5b007224d458d8cbb0e7a2a241a38bbb15163a4452a89a514d21ca45de8941175223724d2c95f14f2296c39e889318b5290e6df89c9139a290a65dccbb14f22694738810d18ce32c44c7898d19ea0e545988a8f041a37fc0b38a5516322edc57e8dbf17ba2a2c2778ba714b604a40e88e2d1d2235646858b0914ee33a45648a2f1c962a5c58a8c9c9977263c4d2898d1ce2043467a85db18ce32ec4f389ed1b7e2a241a38bbb141a272450589cd1aaa25444cd8d19146d39c64d28a0d176e29e47388afd1b7e2a241a38bbb14b62a3c4ed8cb91226270c4df86cb096e2fbc6b98a5513c22f842ed88c7187623846138caf1d7626446568cfd152a36cc6aa4cb9934a28345db8a791ce22bf44f68dbf17ba2a241a38bbb151613bc4e7898f1392) (q (ReplayFast.packedGroup 5 0xd1c52d8bfd177619dc5d38bb71b7e2f745c48d8d126224dc58c8cbb14d239dc6858a551612277c7008a771b8232bc47f8be1195a32c46aa896516a22c1c5128b69142e2d345f88d4112fa25fc0d08b5315120d1c6c68a8f141a29e45db8dbf17ba24dc58c8cbb14d2342c5848dc117c232c45c48e7714aa24c44b28b5116d22fc45dd8d55151613bc5d38a7714b618347334b5396a6266475d890111e618044208aaa92cb283453c8bfd12ca2d3469d8d8d151e283453c8bb71b7e2f7449b8b19197629a46858b09151613bc5d38a77195e39dc52a8b591b523aec63f885119f934ee4988937163232ec5348d0b042e2a241a38bbb1b1a2a3c5db8dbf17ba2c246e08be11aaa2a2c2778ba714ee32bc65688ff1c02277c69d8b591396273447e89011822356c5a9855f009e13ea65dc9371262363465d8dbf17ba2edc53c8a5b0e7a2a241a38bbb177a30b475a8a7316121da46858c19177124de6c68cbb1b7e2f745db8a89068e2eec49b893b177a2d0a58ccb1912622a241a38bbb1b1a2a3c5068a79176e36fc5ee8a4b1a162c246e08be11aaa32ec5398bbd151613bc5d38a7714b621bc5fe8b591bee36046bf8da91d16039c4c58b509c0324c45448347177636345478a0d14f22edc6df8bdd161237045f08d5519622a2c2778ba714ee32bc6568cbb14e62ef44ef8e011712296c3068bb9061a274c54283b500b22e32525cd8d151613bc53c8ba714b62a3c52589311b1a32ec6df8bdd15120d1c5dd8a8f139621e44d28a331aaa0acc5f08c2d15222dcc6e08b531752307c6578a5719f9292e52589a51d22257c59d8a551d6a369c53b8caf195a23745a98d9f11da05447264a4b926236345db8a89068e2eec6aa8a4b17c237043b48da69263363465d8dbf17ba2edc544834717762a2c4988b3b179a2ef46168c0f175229cc5488b090ed2342c5dc8d0d176e36fc5ee8d8d19762a241a38bbb179a2ef45398b091a1636c452a89310ed22c045d48d37139626246b78973162e237456c49739b1a32ec54483471776283453c8bcd177a29cc5db8b011b7e2f744e58d6f1612342c6d88a55127630b4498876917722ea46578a8b181e2a4459d8a5b0e7a18345478cfd0de62d4c159897319762f346c68a89068e2eec5de8a73176e36fc5ee8b091a1636c452a89d9168a263c4c68b0b14360f2c5218d95133a1e2c68d497396a225cc5ce843d18a2314c48b8b769a1b28cc159843716a6237452a4bcd926236346df8b8917ba2edc54584ef14f228345d38a89068e2eec5fe8a5b131e262449b8bcd1a1a29a473b8d0b14aa2c2450c8c15061a29dc6e08b4d195e2f844b28a7f195a) (ReplayFast.packedGroup 0 0x4e689c9141a2a2c5448a7909de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400800a0000000000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400800a0000000000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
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
  exact peel_all [8,34,47,58,66,103,106,114,161,163,175,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b80,b81,b87,b93]) rfl
