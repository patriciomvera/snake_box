import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4260119)) (leaf 57039645)) (.fork (.fork (leaf 4538769) (leaf 42334217674757)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1158785629216065251710269030484)) (leaf 4522397)) (.fork (.fork (leaf 117111747322053) (leaf 89619258433539)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 124808731320451)) (leaf 4571527)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 62125695688749)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 4588005) (leaf 85222151577731)) (leaf 67627683438675)) (.fork (leaf 68727597867061) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66527500509225)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 118208171532423) (leaf 85221748859011)) (leaf 4456945))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 95118293082253)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 641) (leaf 103916265447477)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 136905775440055)) (leaf 4506061)) (.fork (.fork (leaf 4334095) (leaf 120406926254107)) (leaf 55827081))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 118209782145159)) (leaf 653)) (.fork (leaf 473577759523) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 26941055115281)) (leaf 4391247)) (.fork (.fork (leaf 119307280507017) (leaf 4424089)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 673482904471784551806394269704)) (leaf 4555181)) (.fork (.fork (leaf 4325729) (leaf 53332287348761)) (leaf 124805778268291)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 131404458745903)) (leaf 54303183)) (.fork (.fork (leaf 4227457) (leaf 4211031)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4325659) (leaf 136904835670185)) (leaf 445254361817)) (.fork (leaf 1188499817268455153417153937504) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4505987)) (leaf 54532587)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 58384737)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4292893) (leaf 55531042054213)) (leaf 4276521)) (.fork (.fork (leaf 4243811) (leaf 841863304062557166928214392852)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 57596769)) (leaf 48934106603603)) (.fork (.fork (leaf 4440475) (leaf 455321920243)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4211019)) (leaf 4456953)) (.fork (leaf 4424105) (leaf 1228113899115955198964373520496))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 41743278143)) (leaf 48933703852101)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 822053844696854088489839919116)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 4489629) (leaf 53385567)) (leaf 56171187)) (.fork (.fork (leaf 4571549) (leaf 1105924)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4407687)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 53205321) (leaf 106115557138605)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 57072417)) (leaf 4342043)) (.fork (leaf 141303956250817) (leaf 114912858316945))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 66528440148023)) (leaf 69826572574767)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1109271653573455062323789299776)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4473305)) (leaf 4292939)) (.fork (.fork (leaf 4522497) (leaf 86322065875085)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 53689057392)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 4587981) (leaf 137997098901595)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 97318390276241)) (leaf 30238650343447)) (.fork (leaf 56908557) (leaf 64327672045637))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 54319569)) (leaf 635)) (.fork (.fork (leaf 4424109) (leaf 53332287348821)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 475054334761) (leaf 140204578824415)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 96214716899371) (leaf 657)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1208304440340565946931072008296)) (leaf 54494462076)) (.fork (.fork (leaf 106115691372719) (leaf 53762445)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4587983) (leaf 140204444672215)) (leaf 66526426882133)) (.fork (leaf 70926621089897) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 58384719)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 117110136348821)) (leaf 4309293))) (.fork (.fork (.fork (leaf 54696447) (leaf 26)) (leaf 47833655336967)) (.fork (leaf 70927023825015) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4292929)) (leaf 55253571)) (.fork (.fork (leaf 137997233119323) (leaf 1228113899115955198962762645616)) (leaf 4325717))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 58384671)) (leaf 4596271)) (.fork (leaf 4506001) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4440549)) (leaf 4432411)) (.fork (.fork (leaf 40132468775) (leaf 92919001325703)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 52828443) (leaf 42280214599)) (leaf 4588031)) (.fork (.fork (leaf 53332689936415) (leaf 132507057823917)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 452637237995)) (leaf 468879565591)) (.fork (.fork (leaf 42334217707533) (leaf 16516641038191779955)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 52642485)) (leaf 851768033450251791294591041608)) (.fork (leaf 57416523) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 43354087511)) (leaf 4243763)) (.fork (.fork (leaf 31339772813353) (leaf 4563499)) (leaf 4358451))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 99517816152117)) (leaf 53332555767885)) (.fork (.fork (leaf 4588017) (leaf 138003542139035)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 122610110881991)) (leaf 99509627953173)) (.fork (.fork (leaf 457201197817) (leaf 47380054034)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 438945358537)) (leaf 473443525411)) (.fork (leaf 101716972740661) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 901291679798411096616602468428)) (leaf 52883652708)) (.fork (.fork (leaf 35738356211743) (leaf 445120127705)) (leaf 4473301))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 53331750363153)) (leaf 69827243532351)) (.fork (.fork (leaf 44535523123217) (leaf 136904835899561)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 70926084087873)) (leaf 58186665)) (.fork (.fork (leaf 4473321) (leaf 119311441272983)) (leaf 54335955))) (.fork (.fork (.fork (leaf 56367819) (leaf 123710025179345)) (leaf 4407799)) (.fork (leaf 58399683) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 47782756376)) (leaf 52232775721031)) (.fork (.fork (leaf 120407060602907) (leaf 68727732084829)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 51133264076869)) (leaf 58384685)) (.fork (leaf 123709085556881) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4342045)) (leaf 95111849811981)) (.fork (.fork (leaf 48051224604) (leaf 437468783299)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4538849)) (leaf 139105067163771)) (.fork (leaf 140204713140347) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 53328528777233)) (leaf 101716973658265)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4292891)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4309295) (leaf 141303956250849)) (leaf 443509318355)) (.fork (.fork (leaf 35737416622125) (leaf 123709085573321)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 112706183602245)) (leaf 139100905971885)) (.fork (.fork (leaf 469013799703) (leaf 443777786579)) (leaf 4260225))) (.fork (.fork (.fork (leaf 4407727) (leaf 1163730740281207899548793618518)) (leaf 461765157637)) (.fork (leaf 4538777) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440499)) (leaf 4309265)) (.fork (.fork (leaf 67626206978075) (leaf 1148880900271092483464258256976)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 466060649233)) (leaf 4407743)) (.fork (.fork (leaf 4456905) (leaf 55531042086981)) (leaf 4342097)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1084492905179650891422031331382)) (leaf 129208120270947)) (.fork (.fork (leaf 99509896388629) (leaf 1158785629363652716749034913876)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4538779) (leaf 119311307448473)) (leaf 129207851311203)) (.fork (leaf 46734143692805) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 125906229502117)) (leaf 437603017411)) (.fork (.fork (leaf 4587973) (leaf 136904835915945)) (leaf 53582199))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 16084238292916330507)) (leaf 140202833862815)) (.fork (.fork (leaf 53823291506) (leaf 53975463)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 96216999387271)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 444985893593) (leaf 99509896421429)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1257824460501553204927940493436)) (leaf 48933703852103)) (.fork (leaf 655) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 95115071168557)) (leaf 4522421)) (.fork (.fork (leaf 123709085573265) (leaf 4505991)) (leaf 4506085))) (.fork (.fork (.fork (leaf 58384681) (leaf 688339999733990172990103502854)) (leaf 4210999)) (.fork (leaf 95117218521101) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 132506252353741)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 44) (leaf 4276569)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4571585) (leaf 114912724066501)) (leaf 599)) (.fork (leaf 4276533) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 51272843340)) (leaf 105015105871919)) (.fork (.fork (leaf 134702591025205) (leaf 767577834835439091427274276902)) (leaf 4227333))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 135805324288227)) (leaf 4309253)) (.fork (.fork (leaf 99516339658901) (leaf 1129071441495734758279226654792)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 128108474425541)) (leaf 35736342732817)) (.fork (.fork (leaf 47834058006599) (leaf 86322064891931)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 40266702889)) (leaf 122608365592731)) (.fork (leaf 1228113899115946189564484649072) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 55810695)) (leaf 106114751783085)) (.fork (.fork (leaf 53332690051161) (leaf 577)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1238016210762704572061983604852)) (leaf 4530727)) (.fork (.fork (leaf 122609976598687) (leaf 585)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4465183)) (leaf 57645927)) (.fork (.fork (leaf 96214716899367) (leaf 29139004465157)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66524279136309)) (leaf 53942691)) (.fork (leaf 861672762837928402911926845516) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 950815326183454880137596502112)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 673482905652448238364382052364)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 673) (leaf 123709085573325)) (leaf 4440573)) (.fork (.fork (leaf 69823216672815) (leaf 70926889590881)) (leaf 4243715)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 26941189365801)) (leaf 53331750395977)) (.fork (.fork (leaf 4227437) (leaf 118211393151111)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 45099130993)) (leaf 931005867666333555936184696888)) (.fork (leaf 4473335) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4407707)) (leaf 141303956300021)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4342101)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 451026428647)) (leaf 4260177)) (.fork (.fork (leaf 129207986053219) (leaf 4473257)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 123709622395033)) (leaf 58384717)) (.fork (.fork (leaf 99515801968661) (leaf 4358455)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844950634499)) (leaf 250)) (.fork (leaf 130) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 84122371432583)) (leaf 101715094462601)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 141304224686305)) (leaf 56138415))) (.fork (.fork (.fork (leaf 4276485) (leaf 1025081454921766890906921844766)) (leaf 45501833335)) (.fork (.fork (leaf 4374789) (leaf 54499815)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 53328528793617)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 46173003905)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 131403384938543)) (leaf 138004616012003)) (.fork (leaf 76425118900227) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 139104933028021)) (leaf 86322065793051)) (.fork (.fork (leaf 57465681) (leaf 990414902064898750246649167888)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4506097) (leaf 708149458509379421723259224078)) (leaf 464315605771)) (.fork (.fork (leaf 136904298930329) (leaf 47832447000599)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 455858856691)) (leaf 46732801122309)) (.fork (.fork (leaf 4473267) (leaf 58384705)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1267728283084220674327277469824)) (leaf 64328209031237)) (.fork (leaf 4424129) (leaf 4456873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 62127843418185)) (leaf 123710025162959)) (.fork (.fork (leaf 4440533) (leaf 4342041)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 85214097530899)) (leaf 639)) (.fork (.fork (leaf 127007083520135) (leaf 4587999)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 679)) (leaf 457066963705)) (.fork (.fork (leaf 70927023349823) (leaf 57629541)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 76424849481731)) (leaf 70927023743073)) (.fork (leaf 132506789388457) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4243797)) (leaf 55401045)) (.fork (.fork (leaf 54663675) (leaf 5021876)) (leaf 4325655))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 119311441764563)) (leaf 866625127531766708720460546126)) (.fork (leaf 52212482138) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 54712833)) (leaf 40669405231)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 57432909)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4358445)) (leaf 452368769771)) (.fork (leaf 101716973494325) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 24740957921293)) (leaf 70926889525345)) (.fork (.fork (leaf 138003407790235) (leaf 53328528744465)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4440541)) (leaf 128106595147973)) (.fork (.fork (leaf 53330676293663) (leaf 56515293)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 69825498701903)) (leaf 141304358772929)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1010224360840251973481320742936)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 911196409186092210183895384112)) (leaf 123709622509769)) (.fork (leaf 4506031) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 440556167885)) (leaf 80823433846787)) (.fork (.fork (leaf 53565813) (leaf 4522395)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 53598585) (leaf 39058595863)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 132503030833297) (leaf 62129722695761)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 118210990497927)) (leaf 52229017165851)) (.fork (.fork (leaf 647) (leaf 54843921)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4243829)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 56335047)) (leaf 100615985488007)) (.fork (.fork (leaf 4588021) (leaf 127005338443943)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 478275953455)) (leaf 127008023060679)) (.fork (.fork (leaf 58022805) (leaf 106115288703129)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 119311039013063)) (leaf 4227353)) (.fork (.fork (leaf 461496689413) (leaf 66524279119897)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1143928535577249675704961974350)) (leaf 4399639)) (.fork (leaf 70927023611969) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 132506252353681)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4374801) (leaf 125908377215173)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4227393) (leaf 1049828770395719859609753681960)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58384693) (leaf 4325687)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 29139004497941)) (leaf 124808194449539)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 66528305913909)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 122) (leaf 123709085556937)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4555201) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 822053845287203942044074016780)) (leaf 35738356211759)) (.fork (.fork (leaf 57729796874309) (leaf 4292973)) (leaf 54122937))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 138004750229731)) (leaf 53331750412361)) (.fork (.fork (leaf 68727060930605) (leaf 127005338427527)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 467671458581)) (leaf 141302345474257)) (.fork (.fork (leaf 62125695672361) (leaf 124806046703747)) (leaf 4243821))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 16408554645524209763)) (leaf 140200686117039)) (.fork (leaf 53331750035473) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 38521659407)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709622493337) (leaf 1247920940039705221737177874552)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1109252612881106658073752371264)) (leaf 4260161)) (.fork (.fork (leaf 464449839883) (leaf 4506065)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 66524816023605)) (leaf 132505178546321)) (.fork (.fork (leaf 4530727) (leaf 4473285)) (leaf 56859399))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 4243741)) (leaf 55056939)) (.fork (leaf 935920755438411884356153589818) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 96210421866511)) (leaf 68727329169461)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4571575)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 101717107974297)) (leaf 439079592649)) (.fork (.fork (leaf 55761537) (leaf 926053502972490749277473914966)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1143923699357457876775989264462)) (leaf 53778831)) (.fork (.fork (leaf 100617059377319) (leaf 18144022454287)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 127007486189767)) (leaf 55958169)) (.fork (leaf 53959077) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 70926889607277)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 4292909) (leaf 35736342732825)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 50064736314)) (leaf 436126442177)) (.fork (leaf 110511187435657) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 141303956283609)) (leaf 35736342749201)) (.fork (.fork (leaf 95115071037453) (leaf 99517815234611)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4555237)) (leaf 123709890928845)) (.fork (leaf 4342047) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1119166712108022117865006071876)) (leaf 37934560485379)) (.fork (.fork (leaf 55220799) (leaf 625)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 601) (leaf 130307497500869)) (leaf 57088803)) (.fork (.fork (leaf 50601672770) (leaf 51129505521691)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 50467438656)) (leaf 434515632827)) (.fork (.fork (leaf 51407077454) (leaf 4473303)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 55450203) (leaf 134702859460661)) (leaf 822024830477183337389646970892)) (.fork (leaf 4227405) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 54628696190)) (leaf 57449295)) (.fork (.fork (leaf 55614063) (leaf 30239724216359)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 455724622579) (leaf 441898509007)) (leaf 4325749)) (.fork (.fork (leaf 31339638497305) (leaf 4243805)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 475188568873)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 141304358985951) (leaf 464584073995)) (leaf 4555191))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 55630449)) (leaf 4456927)) (.fork (leaf 99517816021045) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 114, 118] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4587991)) (leaf 473846227747)) (.fork (.fork (leaf 56122029) (leaf 461630923525)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 460020114175) (leaf 1188499817268455151218130681952)) (leaf 846815667870933741150711365654)) (.fork (.fork (leaf 45636067449) (leaf 1262776220732490710621275799678)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 48933972287513)) (leaf 4407759)) (.fork (.fork (leaf 4210971) (leaf 693292363247137775041065943048)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4309357) (leaf 56154801)) (leaf 114912858317001)) (.fork (leaf 62127843385361) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 17044242358287)) (leaf 114912858284177)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 72018481422339)) (leaf 54680061))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 990405230067978467210733617168)) (leaf 114912724066449)) (.fork (.fork (leaf 4325697) (leaf 4555257)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 132504104607917)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 464852542219) (leaf 633)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 87421577420827)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384761) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 767577834835439091427274178582)) (leaf 136905372803273)) (.fork (.fork (leaf 57056031) (leaf 469148033815)) (leaf 119309428007063))) (.fork (.fork (.fork (leaf 467537224469) (leaf 67627683438643)) (leaf 4260193)) (.fork (.fork (leaf 57105189) (leaf 1188490447982663666200514658400)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 432904823479)) (leaf 68726792233005)) (.fork (.fork (leaf 53330676293661) (leaf 4366867)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4243717)) (leaf 4358509)) (.fork (leaf 123709622509721) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342023) (leaf 827006209981051255601953849358)) (leaf 132507057627309)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 64328745918563)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4276597) (leaf 78624276406403)) (leaf 120407194820635)) (.fork (.fork (leaf 99509359501333) (leaf 56924943)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1005271996146404661023355322390)) (leaf 464718308107)) (.fork (.fork (leaf 136905641205941) (leaf 836910939368709853920291733522)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 53926305) (leaf 67626072694811)) (leaf 1109271653573455062324326301760)) (.fork (leaf 30238247673863) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 4456911)) (leaf 35737953558581)) (.fork (.fork (leaf 96210421899303) (leaf 96211495673871)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 4506029) (leaf 70927023743041)) (leaf 53332690018385)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 33538661785629)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 460154348287)) (leaf 4407703)) (.fork (.fork (leaf 124802288099427) (leaf 4440525)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 57990033)) (leaf 96214716899343)) (.fork (leaf 16079734143533146123) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 226)) (leaf 4309317)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4440501)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4260137) (leaf 841863304062557166928214507588)) (leaf 87421443301511)) (.fork (leaf 4424133) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 127008962797667)) (leaf 134702322458677)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4489631)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 72019286745091)) (leaf 4571537)) (.fork (leaf 55204413) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55417431)) (leaf 1163737994057491022556762914902)) (.fork (.fork (leaf 4325685) (leaf 53221707)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4260151)) (leaf 70926620958785)) (.fork (.fork (leaf 53008689) (leaf 87421711769627)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 134702322327605)) (leaf 66526426767385)) (.fork (.fork (leaf 623) (leaf 812149115899509319876720754696)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 35736342749209)) (leaf 141304224555201)) (.fork (leaf 4210951) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1183547452611514839356069363806)) (leaf 123709622493385)) (.fork (.fork (leaf 140202833862871) (leaf 34636696870927)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 861672761804897222335639683100)) (leaf 99509896388659)) (.fork (.fork (leaf 57613155) (leaf 109410601984131)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 693292364427837482149534138376)) (leaf 4497955)) (.fork (.fork (leaf 4522423) (leaf 125909316690019)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 1138976170440675999679115264076)) (leaf 99513654485013)) (.fork (leaf 83022322917507) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1010224359954776731096469012504)) (leaf 807196751205662006868798095366)) (.fork (.fork (leaf 141302345490653) (leaf 53331750395921)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 54139323) (leaf 4456951)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 124805644050563) (leaf 458677773053)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 85218258280459)) (leaf 4301323)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 643)) (leaf 4506063))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 443375084243)) (leaf 58383297)) (.fork (leaf 53332287348809) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 54893079)) (leaf 138004481663099)) (.fork (.fork (leaf 56548065) (leaf 48934106112023)) (leaf 58384669))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4473337)) (leaf 130304007577645)) (.fork (leaf 137997098901619) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 56695539)) (leaf 4440531)) (.fork (.fork (leaf 127008828317795) (leaf 713101823203226734181224775704)) (leaf 4276563))) (.fork (.fork (.fork (leaf 58384741) (leaf 4227369)) (leaf 95115071070253)) (.fork (leaf 4587985) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4334095)) (leaf 665)) (.fork (.fork (leaf 70926889525313) (leaf 128107668906181)) (leaf 4505997))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4391297)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4407767) (leaf 931005867666333557036501762104)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4538781)) (leaf 5014110)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 53331750412305)) (leaf 4243739))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 70926621089889)) (leaf 673482905652376172523805573128)) (.fork (leaf 56482521) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 51132995575837)) (leaf 80814775779332)) (.fork (.fork (leaf 4325683) (leaf 137996964618331)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 47830836387863)) (leaf 46843117578)) (.fork (.fork (leaf 120406926319643) (leaf 4456849)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 42951385169)) (leaf 54876693)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 70927023824991)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 107212249784323)) (leaf 990414901474535384244131266576)) (.fork (leaf 55073325) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 476665144109)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 53017886822) (leaf 457335431929)) (leaf 4260129))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 55974555)) (leaf 114912455172233)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 30239724199943)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 54155709)) (leaf 4505993)) (.fork (.fork (leaf 44535388905489) (leaf 4465183)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 69827243663455)) (leaf 136905372803301)) (.fork (leaf 112711552868493) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4473299)) (leaf 615)) (.fork (.fork (leaf 58384665) (leaf 53025075)) (leaf 55433817))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 124807791796355)) (leaf 110512261111943)) (.fork (leaf 631) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 137997233135739)) (leaf 52822711)) (.fork (.fork (leaf 4276565) (leaf 141303419248833)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4391269) (leaf 43435608825863)) (leaf 4358453)) (.fork (leaf 138003407855771) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 2 2 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4342085)) (leaf 48934106505241)) (.fork (.fork (leaf 4342109) (leaf 1178586625400023222798062420060)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4211039)) (leaf 105015105675311)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4309321)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 116008879808643)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 453979579121) (leaf 68726792429613)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 42145980485) (leaf 109411541508227)) (leaf 469282267927)) (.fork (leaf 4407711) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4473271)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 42682916941) (leaf 99509359386645)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 42817151055) (leaf 57809787)) (leaf 106114751766673)) (.fork (.fork (leaf 128106594902153) (leaf 4227381)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 96210421899279)) (leaf 4407731)) (.fork (.fork (leaf 4276505) (leaf 4309347)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 55941783) (leaf 970595771292620742025836265480)) (leaf 134705544077493)) (.fork (leaf 583) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 120406925860891)) (leaf 4424149)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4440493))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 931005867666333557035696324664)) (leaf 4587989)) (.fork (.fork (leaf 443643552467) (leaf 85218258296859)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 136905775325399)) (leaf 99517413531813)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 66528037642313)) (leaf 5218911))) (.fork (.fork (.fork (leaf 4456857) (leaf 35738356146207)) (leaf 62128917192777)) (.fork (leaf 100617059360903) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 59930430972003)) (leaf 72019286728707)) (.fork (.fork (leaf 130307497500845) (leaf 4587987)) (leaf 4301323))) (.fork (.fork (.fork (leaf 56679153) (leaf 1148880900271092483464258715728)) (leaf 141303956283625)) (.fork (leaf 4358441) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4407683)) (leaf 98)) (.fork (.fork (leaf 64328477483107) (leaf 110512261243017)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 450892194535) (leaf 46574649350)) (leaf 841863303177095435342177665044)) (.fork (leaf 4555177) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 53188935)) (leaf 458812007165)) (.fork (.fork (leaf 66526426882073) (leaf 62126769446957)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 648721082183211673325238550535)) (leaf 87420906365063)) (.fork (.fork (leaf 66526426865689) (leaf 732911281978543932467369508872)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 911196409186092210184164016176)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 105014032031895) (leaf 141302345474265)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 57285435) (leaf 66526963769429)) (leaf 4473241)) (.fork (leaf 138004481728715) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 472235418401)) (leaf 56531679)) (.fork (.fork (leaf 132503030849709) (leaf 55040553)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 51132727140421)) (leaf 45631544647683)) (.fork (.fork (leaf 4432411) (leaf 4489665)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 43433863553039)) (leaf 4391267)) (.fork (.fork (leaf 575) (leaf 65427317907527)) (leaf 4538755))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4374835)) (leaf 42336097181701)) (.fork (leaf 48856629288) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1242968575345848894931856703606)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 69827243728991) (leaf 15971647750865510403)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 4538837) (leaf 891386950410734484999266664520)) (leaf 35737953542169)) (.fork (.fork (leaf 66527500738601) (leaf 980510172086854270676569718796)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 34638307647519)) (leaf 645)) (.fork (.fork (leaf 113811198697607) (leaf 53332555702301)) (leaf 4325657))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4489645)) (leaf 85214231765019)) (.fork (leaf 458543538941) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 140204578791547)) (leaf 24740152582149)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 121510330736797)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4358521) (leaf 4358523)) (leaf 629)) (.fork (leaf 128108608643271) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4309289)) (leaf 139103322218701)) (.fork (.fork (leaf 58384725) (leaf 4309255)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4292987) (leaf 4342039)) (leaf 103915996749877)) (.fork (leaf 4325725) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4555189)) (leaf 85214231748619)) (.fork (.fork (leaf 112706183635021) (leaf 67627817787491)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 92919001391241)) (leaf 57730333810761)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4260113)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 123709890863261)) (leaf 35737416605737)) (.fork (.fork (leaf 92918464454791) (leaf 56302275)) (leaf 57269049))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4440477)) (leaf 4358529)) (.fork (leaf 4227417) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 29140078338053)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4227361) (leaf 56875785)) (leaf 4227357))) (.fork (.fork (.fork (leaf 4325665) (leaf 762606125262424593148619816980)) (leaf 4325661)) (.fork (.fork (leaf 53332555767837) (leaf 112705378295877)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 66527500738633)) (leaf 4587977)) (.fork (.fork (leaf 55528894341157) (leaf 132506252353737)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4407775) (leaf 4489713)) (leaf 56892171)) (.fork (leaf 59928820162629) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 5014111)) (leaf 455456154355)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 58219437)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 48934106603545)) (leaf 62129454227497)) (.fork (.fork (leaf 4235779) (leaf 871577492225609516479219892256)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 62129722662957)) (leaf 62129453998121)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 140202699514015)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 54352341) (leaf 62127843434573)) (leaf 105015105904687)) (.fork (leaf 85214097530891) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4211027)) (leaf 4210967)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4243781)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384753)) (leaf 51944013910)) (.fork (leaf 1158785629363652716749034520660) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4211043)) (leaf 98416693764227)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 4292941)) (leaf 172))) (.fork (.fork (.fork (leaf 4571561) (leaf 141303956299993)) (leaf 4325755)) (.fork (leaf 55530505150469) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 57252663)) (leaf 4440461)) (.fork (.fork (leaf 136905372803241) (leaf 16084304263614980227)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4522393)) (leaf 58006419)) (.fork (.fork (leaf 56187573) (leaf 7129)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4342021)) (leaf 96217938911367)) (.fork (.fork (leaf 123709622509781) (leaf 4268551)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 57730333745221)) (leaf 1188499817268446144018875940960)) (.fork (leaf 105015642808479) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 99513654517813)) (leaf 4424161)) (.fork (.fork (leaf 107211712913411) (leaf 1049843277800703140339202981928)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 881482221023039860632889884708)) (leaf 4588001)) (.fork (.fork (leaf 29138736029701) (leaf 140204577906811)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4555249)) (leaf 137997233119347)) (.fork (.fork (leaf 140203907735727) (leaf 118207768879239)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 48453926946) (leaf 16516702610843853027)) (leaf 1148876064014398190837610709072)) (.fork (leaf 4497955) (leaf 4391245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4260121)) (leaf 4342093)) (.fork (.fork (leaf 135805190037703) (leaf 649)) (leaf 52232238784583))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 43891023967)) (leaf 4342049)) (.fork (.fork (leaf 25840603750407) (leaf 473711993635)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70926621139033)) (leaf 29140078370853)) (.fork (.fork (leaf 58203051) (leaf 4506057)) (leaf 4522391))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 66528037642341)) (leaf 101717107974313)) (.fork (leaf 4211023) (leaf 70926084186217))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 688339999733882083300511727622)) (leaf 139103053652125)) (.fork (.fork (leaf 4276503) (leaf 53332287234073)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 51809779796) (leaf 802244385921482852506127581188)) (leaf 53330676293649)) (.fork (leaf 437334549187) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 72019286777859)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 70926889607261) (leaf 119311441666201)) (leaf 5021748))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 454113813233)) (leaf 91819355463811)) (.fork (leaf 121506572230797) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264466c8d569ab7336c6acc9911aaf284c11d4d539a262c7c60e8c19057e06e43cc8d1a9aab34e45cf8b9d172e35545ce8b971a960ba463b8c7b1aa61b8a6aacac918f231fc17486e30f62032a6a9cd450f620a446a8cab11a9f18e45744d4d9416120a6a5cd39077a032c42687b10c721b8c5748c811a930a446a24d47948a1b4c1764d4594f635145b38b6913ce156c04784fa9a8b34444c481091126023c4f38b6d0ab5349e69f8d391a86171455886391286032c68f8ae90522023c693855b172231ec1744d278e6e171455886390196250c6934d439a7234fc4a185c501962e545cd8d4185d231dc3714d3f8e6e34e61268d3d92220a4453d8d3b1a7a2da45b68d389a7b34f4185881712220dfc1488ac9011e311c2ad4d3d821213ec4c48d1116ce279c61f8c410ab62b24382837f102d34ee5b58b6f1a732c4468889e71a6f224c4c44d358b0e2272699c4bd077a04ac4188b150cc6039c52b80ff12f934c625e8c8318fa34c2694c9910d1e284c44e8d289a632ce401886cb1a5f1b8c5c882e89a5b120c2ad4d2b832e140c38485871a5310a4667823a9a4f1b8c68f8c8115d2156c148808e9a4b0a4c0354d2194ea3482691c6ff1a4320bc24d4d1f9a3e2e445cc82e918f22b2268fc6e318ee31fc1748b93159134762588c151085346e2588cfd1085346619c8c1719fe12c268bccd7047534565178d13963e0ea2688c78d0cb9343e49885e49a1b06ec2f24d0b8d661792684c2c30bc9341e01c85e49a0b1d7c2f24d038bca11ac0f64d018bca21dc0f64cff8bca17a40f64cfd8bca0fa40f64cfb8caa1bba67cc2670ddd33de22986ee99eb2c243774cf390e61e142f24cf190e60e5c2f24cef90e624742f24ced90e616542f24ceb847e21ca674c04110e5339e3b3887299cb0ddc4394ce3920a21ca670c88510e5337e43985d909cd337643981e309cd336e43986e509cd336643982eb09cd335e43984d909cd335643980e509cd334e4398acb09cd3346439836509cd333e43988f309cd33362f2820d01e1332e2f283fb01e133262f2801501e1331e2f28b4901e13316439888107c9330e43984ed07c9330643980f907c932fe439897b07c932f654886ee99770d343774cb991c61bba65bc5470ddd32d60ab86ee996727443774cb18c861bba657c2570ddd32b63f286ee995711143774ca980aa1bba653c4250ddd3296377803705f1328e377856b05f13286377817b05f1327e377866f05f1327637787fd05f1326e1f280ad10e532661f28a9d10e5325e1f2872110e532561f2832b10e5324e2c280f099231a340784c8f852e03c2646c3ff01e1322e5a880f0991313440784c8781e22b044b84c8581e20d6c4b84c8381e2154c4b84c8181e2278c4b84c7f81e2195c4b84c7d81e209a44b84c7b81e211544b84c7981e2018c4b84c7781e22c2c4b84c7581e2221c1f24c7381e213bc1f24c7181e203f41f24c6f81e226041f24c6d8f5e1bba635c3bb0ddd31a64a086ee98cf0f940e880f098cb0f9452080f098c70f9436480f098c3041c1f24c5f930e0f9262ec5ff07c9316e00b83e498b32d2c1f24c578f7a0f9262ac3cb07c9314e4a983e498a30f940af8000989f0f944ed8000989b0f94326800098970f9412f800098930f943f58000988f0f942268000988b0f9402e800098870f94580800098830f943bf8000987f0f941ca8000987b14a40f64c3b937607b261cc23703d930de01d81ec986b2b6c0f64c338ec607b2618c37103d930be03e81ec985b29a40f64c2b8dea07b2614c2ff03d9309e43e81ec984b07b45af85e4984707b43e785e498430f740f64c1f83da296c2f24c1d83da0bc42f24c1b83da137c2f24c1983da2b442f24c1783da0dac2f24c1583da23ec2f24c1383da244c2734c1183da16042734c0f83da064c2734c0d83da283c2734c0b89260be2604c09905f1301e54382f8980b1c5417c4c03863a0be2600c8af05f12ffe2ea84e697fb07742734bfb94a6139a5fcc6e109cd2fde17384e697eb219c2734bf389ce196c4394bf184e2139a5f7c4e7056621ca5f6c1ed02b225c25f5c1ed13a625c25f4c1ed0c8a25c25f3c1ed04b225c25f2cb3305f12f8e0ce82f897c3285c17c4bdf8d2a0be25eec29d05f12f6e41082f897b3123c17c4bd795020be25eac70f05f12f4e18c82f897a3229417c4bcf85f201ec3774bcd8de60be25e5c2f905fa1bba5e4c2f910f21bba5e3c2f909d21bba5e2c2f90bd61bba5e1c2f903e61bba5e0c2f90f9a1bba5dfc4bf05f12ef6525897097771b644b84bb990c625c25dbc4cd12e12ed606c897097672af44b84bb18e8a25c25d7c7ed12e12eb6581897097571e044b84ba992e2209c0784ba792e2025c0784ba592e22a140784ba38e2625c25d0c971115603c25cfc971023e03c25cec9710c1e03c25cdc971081e03c25ccc971004603c25cbc971164e03c25cac971075e03c25c9c971126a03c25c8c9710b6e03c25c7c9710aae00025c6c97102d200025c5c97113ca00025c4c2f906f21bba5c3c18505f12e1650082f8970719f417c4b8185120be25bfc80d05f12df623b82f896f7100c0004b79803a00025bbc001136a0f925bac0010c4a0f925b9c22f00012dc600088ff07c92dbe00089f307c92db6000866d07c92dae000846707c92da6000807707c92d9e0008a6307c9) (ReplayFast.packedGroup 6 0x65a771c0bf12763b8c4d14eef8f4a2112776c4bd077a0c9c76dcedb0d513bae22b8ee98d4214426accd5912b200fa773c2c9010134562118d1501753b9652488de9dc71a84511851102fe1e9476f82c906020202770c5cd0f0d3b7e56c8deb0ec13b7655885c50a3228a476dc06d12fa05c444485dd09b53b6626d817100d93b5e20481989d233a4415c4cc598ea331466581f49dab044c5274ed394ae3b4641880e70cc62c52767c89d0b9d346612a8d1909893b360cc840907a93b2e1188ca69d93110c68c88569d8f390c27f4ec5810e0fcc761c6e91d832b3413a878f0942396275fcb1113cd345e68c84c504aa345c19c8587113a2fbc66884289d7b268c49d4ebb8b9a07ba75cc3df139d3ade2a281549cff31ac73f4eb59ba207a2759c80f02de04da758c2b11d5f25f40fe888912c93a967528b6713ce13ec693851910622c5433180e714ae03fc4be4ead984611b25e2c98d178a0c3a755cdd319aa334c1ea87c306ae2aec47386271b82318c6338ca69a9734e46a587b1159231fc3714ea98bc6315c17a4ea796fa385c1d18bb383562ecc1574ea59a2226240848d270a3220c458a866301ce295c07f897c9d4734fc5644e899bea3a245e883d69d432ac42e285191d3f20c44be8b1501fe198c52b80e69d3b2da45b3897d01fe295c0738663162a20c428c8d271abe13ec34389e71d371c1474ccc3f0ab53a5e5748d511d2b18e442682e89d270ae4748cb150cc6039c52b8e8f81fe25f2746c8b9051e1abc6358dd3076a1d5c74381e89ccb39945b24e8b9c6a0c044ec8dcd02f93a266bd8d991bea37bc1eb81fd14861992743c3e71cf60792742ce79139d3a0e1f6816f13d134b66fd896c9a772dc46968d3a9a3f0ef43b884390c722ac442687b11a3d39d67128cad1ce93a06357896c9cff1d5c0f24e7d988a312c6a24e7b9492080273cc3df16c939de4628ab29ceb06b44ae4e738422263c55d87f70b3d39c620484a29cdf29241f64e6d8b9a17ca735c8c5046939a63fb89e9157629244c783ed0422377c36f4e678e8e39961ef800e9cc70fc42a2800a9cc32d941ef8b569a9b313c6258ac916e22e6469d855b1a9a120c68f8a0b0f62397c3b84d5197222e4c3718ac90f62354272fcab10c71397609583bd1a7221342e287b10c72146437181df1732310c5648d451a7f2ba41484e598c3a39644d581d31a7d39666af81df0522396e6218c491a8935766ae8e5b1a32131412a8d5d1cb2393c66b8cdd1a060dd460c8e531ab2173c3a584570d4214443d2884502860c0a72dcd030672307c1ba4e599a02340c4218c1d06e9346667f8d011a32393c4218c151836395a68cc7b50a3e0afc358832d0846346272bc4b10672344c19684229cab393c4214d5d99ae33741818143108a1e9428886a108ae134c1e88d5d0a05394e2218ab5167e33fc728c51f0d6212c2727cb1f0f31344e68981b89a2b34540574e4d928634fa69cc0cb1a7134f64e48d3c9c971e345134e49814a2a52723c71b0645391645a85149c8704944d24e41883600b271fcb310f5538f61dc893e9c7717040e64e39947e1b1271bc2cd109138d625b80c69c672aac3984e318682236a717c535028d38b621880469c572b8c3b54e2986f62422713c577030d3896501867e9c470a2c4084e2188f6022a70fc103130938762fc82089c372d143dc4e19878e253270bca450da5385616b885c9c27171c6904e118d9e3482707c2d31a41383642a8d209c171e3433b4e098f1a0a02703c78d100538163c684709c07348424c86ee9c03348405086ee997b32f46904dff8c2e34826fec2251a4137ee20c8d209bf300a46904df7965a34826fac7a71a4137ce49e8d209be316fc6904def839234826f6c3071a4137ae690888b1a4537a669084f31a45379e69081011a45379669089831a45378e69085f71a45378669082051a45377e69083f51a45377669080111a45376e6908b411a45376669087b71a45375e69083c31a45375669089491a45374e69088390ddd374669084a70ddd373e5388d209b9b1bec6904dcb860a34826e4c78d166d371e3c689c69b8b1e3431b4dc38f1a10da6e0c78d0a9a0f926dfc7dd1a4536f621e8d229b77013c6914db995da348a6dbc7751a4536d61c08d229b67348c01782f897cb2f946914db19a461eb417c4daf955a348a6d6c7331a4536ae1a18d229b5323746914da78a6e348a6d2c1491a45368e4e28d229b4318cc6914d9f8492348a6cec4331a45366e69087bb1a45366669083c91a45365e4a78d229b2b348c2e58d209b27348c5238d209b23348c36a8d209b1f348c16c8d209b1b348c42f8d209b1734842648d229b13348c06a8d209b0f348c55c8d209b0b348c39f8d209b07348c1a98d209b03348c2a58d209aff348c57e8d209afb348c16782f89af7348c42782f8977f2efc6914d799a460b946904d7789aa348a6bac0df1a4535ce5628d229ae31d346914d6f86be348a6b6c8ed1a4535ae3c682149ad32aac39880ea9acf1cbc2de8615105a0ab44d1817f1276276425a80809acb34cc0a64c9991aa0c0a64acc951932329a6b1c00f1ac30f7c2cb4d259152348c5f28be11a4935361de8c4f189631146a5884d159218e45b88d3b0ee235342ad4d5f9a7e34e42e289431562032c31c8ae91a3d34d62148d35047535762c3823a9aaf)) (q (ReplayFast.packedGroup 6 0x23dc7f8cbd11c3e2efc5218d9f0cc93fbe72382f29a7739f41488c4f18961dc45748a0b1a762b22622cc451f8e349c628851903bd3fb671286de99ab38bc30f4fc591721abc7d2ce1f1ba2385c7d289629f931bf41ed4fc3983e307460c8fc29c9b2dac5b4878b065e0a8c5d14f8f9c42281266cce49104934e669c82e899a7334c66c8f8f085134be70d82aa9fc72fcc6bd8d8d1fc539766d8812717a609ca749cc45060618b44058e1b1886077c7488e9314120f5a6a4c12b077a12f40a68c871a92310c0ef8c87190a320c63e85191cba39346974d499aa235227dfcc5106063efc0a18c19183a21147e48d5b1f8a33527e4cfc90f493b0607f8ec0998b38cc4ba8cc49fd731ac67b8cbb0eae07941c28ee504013fa65d282609d2f20ac6ef8a8c9a3f0ef425e814d1a3e3f1c1858687031e35146238c7b19023a5c5644fe79896313c7e68e7c9fcb2ba43434fe392be362c0fd8d6b0b5a0c527f0ca9f0ffe2f3274dcd271abe3f1c3438e9a975727ac2b0832f09560a8c478827300d62ed45d58ba29fbf199c2b04fdd8ac2199c4784fdb9c421a027ecc8eb16193f5e41689a29fab2efc13b4fd3977e2c5c2978cd49a2b345419c4ebd8c5a2c3405f882d1d793f462958d8b0e513e8e70f8fa29f9f2e545cd8d41025620c458a866301ce295c07f897c9f9b012c2be818f1a7610e45644fcb8d1e140c1e880dd04d606a418f80270d82270c46a884506061e946ab8fc98a22173c350874b08ad3f1e08484fb1312279c5b38d109f8b2fbc7e1ce531f83340472a4fbf98a2336c18183d1028621143d285110d42115c2698d0306e93ef640d84589f77090c4ff8ea503be31447d583031f7318b41434fb797e6387c6bd8b1702e62a7c4c987c51ad636544af4d1b877a320c63e8ab1109a1ec46974d538a3e2f9c5f58c19183a354c68d872305ee02ec6dc81f09f6b177476cced90d513ece7158b0518b219426a0c3bd156221343d88d409f63300c206810c9f5f32f4712895c9c9f311475281de9a9f32f47128a509b8703243a3865104c60d1c1be8dc307ad35466438c85190631f41de8d1f1aa2282c1748d3b109a353c5644d1d80e236344934d13857e344c7278d1c9f5b385c0a2889512413b4e07f8ed29f573b0c4be4fa98a8a0fc26a5cd390b8a04ac28c8d1f03be282c6218c49189a34ec72e8ba71a953e9e5bf870712413e96732896c9f47243c6964fa189c6378452e4f9d9c4a36c47ce4dc3977e21a46e18dab1ade38ac58b8e410ca238e47cfc8cb0dee04e27cec98b1b4e197a7cdcdd112da39946a34e7b87da39ec6a34f999c2e2f5431781aa9f2f27fc4414f95857e1c8a7c9c5031e6a335c11d4f91997a1b7c0b5895c9f1f08ec79a889c9f1b27b47a24f8b9476050c66e83029f1338644694f87835e2a627c2ce25197a257264cc3df12d53bd61ba8ef504d606a418f80270d82337464c4f8396d23c227c0c45910360d8a75cceb912d53dfe20483869efb3bfc48f4f7b995606b47a94f799d6e002a7bbc5191c9a1b8a759ceb31bd93dd66b08b569e8b389465e858b09ee3d1279ecf3d182a394a7b9ccb118fe32040d68f5307aa2d5c1ab84cb11ce2d946e086af1a593dc633382fa9a43136c69083d69edf28847b6c40901853dae6e689d90e313da621182bf06593d9e4c88a1319ae08ea7b2cdbd16c13d8e28f84a90d6224b468e4e2d9c5a09927b0c8e515193d7e41681229ebb090c4ff82871d4a18b462283029a5334a42e74f5b865e00246104f599322173a7abc8d903f93d4e65e8f529eab33bc67986909ea738944ae4f3380de3cca79ec443156a3cf419c4d1997de34641e884d31a060dd266dccdb0a063cd411d4f519c6a2d827a7cb3f019d3d365f88c210e9e199c0fb4f4b8b9a07e2799cca91ba21b6c3088f3300a13d2672288369e8f1a8445982829e8b167c74186de9e8725f444485dc9e8302ec2588d130e45345e2218ab5167e345a79fc80f1bd93cf659f8d010a3e210c79dc92d09513ce6729868f0a060f442698d0306e93cde2d18d2b8a8232940a84f1b9c6a3c6a761c5f51d853b060f38ec09de73bcc00d4e598572396268ccd191a553bd677a82e29de33bc43844f359a32161a6aecd191ab93cce74282f49d43090c33d8eed16d634f429e8ea1101618b41818c4f1d4639f268dc5ab1a353c7e78f89b29a9b2ad459f83389d23090c33d84f107b621ac47a84610b423a4476e8327101618e431683031cfa34fc6a64f239e462c12798c3031e5f18b44054f2d87be18a2795cdfb19621c644b68f29923e3c9e2a280029e4b128c204845e9e47133c75d8a5e9a6b39243234cd59a32335466d8d349e4324ec25a4f1f90863c76496883a9e37303460880049e33036c78bc16f07cd3c567198cc49d233a4472c4f1389ea1a9c1234f1187be1d1a787cac306e93c3628f8d1b89521ac44968d1a9e172bd414c823a9e1338b43f84f0787be2a0a6e4cc631b91394e72983389e0b215c4684f03864e1ec2780c5990a213b9e3d28ee69d2739647508d3d1d2621a277fc2dd157d3bf662181de9d1f3a3c52b4e039c0626e2749cd2d1d260f5a696cdd11a593bee4cc845f1df3102418d4ef7864e05c403686a89a4305c40368a289a4738846914c3d95862c3261ccc39187a348e23e88131a46056c6904ef596a63bce1898ef19a32) (ReplayFast.packedGroup 6 0x401c8048f9f125e0c5c45190011a9635bc13d8f9f1c722e7475f8d331d8a3eac693835d12b205e413d8d7b1d223e4c3e04e9195862c3441689a312760edc05f84b5100a3a44750808118d61a143b7853b1d4a0f5c4058bd10c5a2c5c1818cbf198633046ab8cd31b863b2429783df11a203347874d3399be077a75fcebf1a66202c66d81df1dda02fc49d89a3105a2c345618f930f813bb61218c4b189e18b433d8e7d1dda05347e64d4b9a060dd2800cfc720023ff456a90111ade09ec7cf8e3916d600fc6a58ebf0d0e337c0ef8d1f190a321c6638cc9199625f45648ffb15d20f6c31c886b1a3623d419384610d5206bc0368a9902e234c426d814d0bba3f9c7e688890606351433d8c5918aa050c801884501021e9420b8511100a1a844f6865916263bec2b74d1f9ade09ec7cf8e3915aa40446a58ebf007e34cc66f81df10162e740bc8b6b06ea347c0a68eed1aba19ea68fcfe7060618b405f8d5d0cf627fc4418d1f1d7a3f1c0ef868716d631045648ae90c723b746558d3310160c0c31680bf1276268c4168b0d1586173c68b8d430a3220c458a866301ce3a247e381df0d0e2dac6208ac915d218e476e8c5718a632ac699880b060618b46a1851910622c5433180e71bf23e4c1e884d308ae1a8428887a5059202042bd83d71fe23ac47c2800b0a8a0e347aa4e8981761c8c7c9897d07a22224269896508ae1fcc74486a10ade14443d282c9010227b47c68f45091a344a75ec80516561444350845709a63e4c1e84cdb9fea336c75e4f0f99ee272a66dccdb0f82340c7874d1f9a3e0c9c354806d02e2136c2ee888912f93d1665e8f449f6b25f469888891f6a22ea699cd331a6e3cbc74e814d03be3f3472d4d4b807e2e440bc8d4b1f763eac5ce8c7d06ea00fc7008b91196e403401f8c6906d2223c8058cf119da18f2806c805076e268c416900d1a4e12d459585110d42115c2698f9307a140360408685201a2c3456185cf1a2e34fc391500d817637e43bd8fed19ba40327ddc88319ba3b0c7dd8b9d18fa0dd46ad8303173a31f41ba86851f16134c7c983d09f17115c35085110f4a21140a189ff1d4a337c0ef4d5b81020b243d285110d42115c2698f9307a1352e1748d4b10622c5433180e714ae356c8008b9105d23e2c7ab8081202a331c6648ccd200a404c1648b13082e1984402854518d6130401e81510c7a32fc71389031c0d40565c882e91f163d5c0408b9d06ea405416487a50a221a8422b84d31f260f4280ac62d19ba0c0a6adc80b01fe25f2802c97d048618b433d8ff5060622240ef8d3b0bba18e426d8ef71a353d5e074876f0d0a340c7ab8d5d0cf53d167a28fed1a260fb4125816f13d2248a7abc88317220ba46a58831162a198c0738cad1c2e3d5c8028c6318ca29544be83f1111215142ee89650016136c0b8806d14520f5c7f88e891d623eba7abc831162a198c0738d7b18e231cc4be88890bba259426d817100da28a41eb8ff117a219947448eb11c3a3ebc7ab8fd396ae32561ef8846a00b35141488b9d06ea220c5c882e91a962e9c5b58ac915d218e442683bd200a28a4036817109b61774444897ca00b0f5c5e890050a4205bc0ec8c88a00b32f480283270d5201b40b884db0bba22244be5005995a40140ef83d11fea134c3168457017e1a8449d851113462cac4168805161a31ac5618c950b9e33dc7e98d5b1d9223427c5cd4b10622c5433180e714ae3e2c6ae89fe9f1703fc4be5003a0063e2a809d0010a760da40408805082e0b22808c9a717a63e72807c88f1a553d9e2b789a30fe620b268bcd171ecd403663c8c7b07da05bc36b8cdf1b81402e65b8e2518d2380470b8ab305a223142f88b5b0f860c4452a82110a0e377c4ae50099af62e140068d6aa00f042c08b81389d331f246e0840911cd3afe13d8d6f0ea218045518bb90ff61d445be8bd512412db6717812c9f8f1c1418584fb1f8e2db45b48ebe9f8f3a647e34f8790d623d42308f86a00b336c0ef5003804e400618f81a91fff09ac7fec0dd1f260f427fdcfcb0dfa25f2761cec312f9352e09583bd097a05346a54b7787a2134a769c97d1da63522727ccd70712393c244823a9d8b1e246aac09f1abf185477ac5bd1f571cbc693cd2708ea3eaa7e5c1831a063f2c7e18ef49c9f100436e8e4f02ce1e2404f86150b7a1cbc6af8c431a4e11d41018a5701ce198c58a883102563552727c1670f12027c30a85bd0e5e349c23a820314ae039c3318b15106235241ba81670f12027c30a85bd0e5e010c4058e4f1d8a0cf40e38223151e15541cd4ec595c23b126afc1df1a4e11d41018a5701ce198c58a88310a32357c1488e7d12fa3b0c21784749a4f010c405842f1c9d313e797880b0c5a313c1814e9b9d3631046934f2f9d3631047524e9b989a077a727ce4f060539f673e83029a87350c74d4c4b98963cbc69b4c4b98960c0a624cc49187e349e7e385191a4d34de6248c3f1d49312662481de9a2334dc6884d3f99fe34046894d19983e34627e7cff91f9e18e27fccff91a7e2ddc5b48ff69ff32dc477e8ac89fef2c446a24ff598a20c0a727cc511c9d3bf677e8ff501e2287c1f24ff59fea25c449c80f09feb000451b83e49dfb3bf47fa80010d720f927fac971076603c277ec0f1034a0f927aece21064a28127ddcfbb1eba3bf27f9c6b70582))) (q (q (ReplayFast.packedGroup 6 0x15ba8b8c8050102349c59584b4a2df201459580be9f573eac1db88049e4302047908d26a2db284c11d4f359e6a08ea8b5c03f0a061f028b4c03f132225628b3c8d1128e033a5f8c81b158e2fc25e6c81b0ce22f327fdc81b15ee3fea6b5c81b0a0a35aa8b2c81b08e5458e40d8b06a2c3206c47b515f8cce1d3c5f84d978cce0fe46cb515d8cce04546b5515b8cce2be28acc6670dd5455e3338782a2ab199c04151538cce0b1a8a8c66704fd3cfe0b78f3e994f05bc2908ca6a29f05bc39e514d82de2d8a8a5c16f0d8545262a28133194d2dd62a28a7916e937062a288611b81451e2a28b5ca28b151401e51438a8a0e328a0c545097544fe2a284c0a27b0f7c3818b74a2770f7c06b8dc0a2730f7c1d2513787be0aa289ac3df12a144ce1ef887aa2630f7c56e512f87be0322896c0e3062a35aa895c0e30ea944a6071826c98432a4c4bb8c20a24f2a4c0708bf0a24b2a4c2fd8d96a2472a4c4fa8bcca2432a4c2c7511f95262b9288eca9302ed446e5498752a2332a4c1b350538be21f8c82951178be212045ba51158be228f2612c409003e3092889c409070e414a644c40910ca3222888c40911222dd2887c4090b51443620481cea217102407a510988121e72883c4090ab1441620484b2a2071c9c4778bf09a3f1c9c1e68d1e97471c9c1518ba2a2031c9c1c58ffaa1ff1c9c01a50fd8e4e241a87dc727154143e639383bea1ef1c9c4f050f58e4e1cb2879c72708dd43c6393886ea1df1c9c2bc50ed8ce60d845f850eb8ce6004c6cb50e98ce61a6c5d14b738ce61c945b94fe98ce627747f450e78ce6264c6b550e58ce62d0a871c67310e943863398776a1bf19cc53750dd90d212f429e50db90d22ac469e4fe595921d4421c818e9f8f2b243a88fe51f8d37b64628a731bd943664628627194d435e46282e11911435646287431b81434e462890ca1a3231427550cf918a1d92756c7d71d59433607b8c20a19707dc61050c98bde3082863c4d717e143161058d96a1872d1c6cb50c186da365a85fc27d179942f62b48bcca1770ff468f50b993e2347a85bc1611fd142d62a78fe8a16723a47f450b18c9e3fa2857c66b1fd142b650c8ba2a15706845d150a98b222e8a853c0531ff5429644f8d6aa14718146b550a180ea35aa84fc5091849427623c8deca13726dc653509995e6414a84bc1d9191142565268c88a12702345ba50918dae3702847c9471569423657a881ea117084c5275089927602fa843c12b0779421625e814c9cb32c5472c4d118afa3442841ca0b1a23120c68850819caa394a7f1ce170e8e132c00785da9d6738d4759817c9f6f3f8c7db4f339c3e3cca7c6ce3f1f193d8670d8f609f3f386c7cf4fa79c2e3e9a5d9ce1717653ec67218fb0a0ff38fc5894f6b9c363daa7b2ce351ec941f671b8522a0f738d400250799c862bc283bce430fc141d67218778a0e7390c22050719c7e0e82837ce2f0a3541b671788bca0d738bc4d650699c362a8a833ce3905b5419670b85daa0c7385c52a50619c2e1b9a82fce1712c541767188a58a0b7390438b50599c6219a282bce390b11415671c829aa0a72e9c48a50519c2e2482827ce210c61413670d88caa097391c2d25049981a094a823ce350ad941167008210a08738d448050419c6a05f281fce3506dd40f671f8922a077386c24b50399c36027281bce3f0b3d40d671f8b12a06738dc4cc50319c6e102a817ce370c1540b671b811aa05738ac22750299c562c12813ce2b04c54096715805ea047386c38c50219c5619425bacb7509f1407e7238b1a9937326c068501d9c42062280dce49092140667208936a02f391c37650139c8e03b2802ce3f165d333670d8138a02b386c1994f579c7e089a7c5ce3f0c31356e71a81f09a7f391c3c9500b9c561252806ce2b15153eee71582a69d3b366c4a24f2f9c5e130a69bce430219344e72186029e8b39242234e899c92015a6a1ce4913a9345e71f87a89dbb38fc0154ebd9c620bba6aece17055d3bee71885dea00738ac34f4fe79c86225a698cbf312bd346e70b8a249ff72dd448b4d1f974e25527e6ce170b353bb670b86a299b7385c0d54ec99c62259a6e1ce2f0d99334e71788529aaf374c0424cc39c860142752ce1703c930966128b229aa336c46a84f7f998e38ec5034f7b974e15cc6fb849f035a3dec48a8f7f07a93fb665e8fec9d43332471e884a9cbb389472e4d4f996e353a7f4cbe51fd1354e71a8d529fab387c7ea4f539bee3d4a7c8ce251f2130e67108c389a5b387c6964d259c4a349276fce351dbd3e867238fa09f27386c74b4d6b9af635aa756cdb31d5934767238d1c9fa3386c7e84e919c6a25cc6ca85e6978b390c5e24ea797c63a9a73accbd1ce93e8e6598fa29a3337dc7bd4f399a323ce277ecefd08b534ce6998e9110e6277c2f24e919d2207b454485e49d23139c09088729a6734cc74884e7133a21ca748c1ed01361792699c87302ca179275fce3517ce2fac1ec8d770bcd352e65e8df71fd940067218384a01305fc51189a29def15143554d519c4a01ac15a865e9a8339044584c519a7618e46288d41064e077a7dace2111b139f665d875718d6351a7face210a613b4e769880b12fa090c316867b1fea39f47da8889052205342ee8d5109b63bdc0ef4e819ba2387c1478e80a00f2e7413d80751ade) (ReplayFast.packedGroup 6 0x31dc7bb84fd134e05148d883631f7a4142936d26d16fa13f44d381452362496c1b1526d9eee31dc69c84851d1e39646d291b306c6458492f526b9a5a375c1f092699eda3ed2933cca90d5e37ec504919d1e5234ba90ed17f243949966d291aca4c7495469652619fae3d7c09d8f20a4bf3ef492ed1ad107a414292dcfbd20a149666d38ccca4af3a4c2b99255a2220f82929ce8f1da2397c66f917ca4a3414441e924f9b4a46b2926c1d52359492e8bf8e94a4933ba4844916f248a48bc804524795aa05e46d291ab016646b2922cee9211245bc0069008a47b45fc91e5243995249066fe8ea8a47f3ddc8be8b911a7148f669e923521b548ee6568dfd1d01393e8428b3922ee2e44727523996d62dbc91bcb11232948d65c88f029d8b3f647628fd721123b4a919c9bf23bd48c66df91dea45f2e146bb90a0a45b216c5c384869ec716ac7b1522ba2da3b52914ce5118363952913cf3522d5489683d8f6509c22e3a910d08724473a3c7684c4798863fe46238b6b16de46528e7cdcb18ee34bc8e7921aa06723348194b9f983e307460c908d1dea33fc6808f1ea41b483459c8b9f173a2e5c9119221188d488e8bf8b9d172e4872910d0dd22f631dc8bb521f9c2601fc2fe9040a40f2fb45f3920122dd487686d8d3d18ee3c0a902cb9f173a481490e8b9718ee34e463f8b9f22fa4814903521d988e3dda628c2431e6219ec76d8c50a437372c811520fa41e395a69dcb971a7248345cf8b9d22ee3a5469d8c471dde3c0c33d8edaa43348345ce917721b643747818d3b242f3b64777920a975348345ce8b9717521f5473c8f27001e247c8308d4718ca31a438e917721ae34f490acc6f18e234ba909cc1d183248467ca8f41241f33f472a4c47989a481a8fdd1fb1e053f1e7e38c470ea21dc40c74c479882311c6a2520d9f9222ec7c38ed91f7f3efc905c67b1e85482628b857320be358c69752079d46396a902ce5f173a2e5c84391f922f1480e6fa919ca39f2aa48e75201832a2f2c50851ff9bea32a415e82b123fb46747308fae98a32e745cb8c50a3f745fc8fccc771d293c3660e8c190b563c328fbd1f7173e2e745cb917f1e06320463f8c771fee3a5475151f7973e2e5c72f8d3923eb31ec63c8ea31fed47ce45d8b9d22ee42145cf8fc71fca397c72d8f029e4738ac6e88f229ce72e947008e729e57387c6e88f2a9cd3389465e8e689c972c440348e4a9f3b1a2470b8bdf1f3a3e044904f9b9966387c7cd4f339c863cca7b9ce1f1bea3dca746ce171c3e3a32841c0690ab6279c564843921053446034855b13ce1d440258d10a3e336c4712841d0cbd47be6bf86670fce1df28f6cd7f01c6275c3be51eb9afe2a4c324877ca08b2e942f88311208947a620484c71935479e6bf872700b21df2698cd7d0ce61f1469851e59afe19cc224877c9c07308c46285251c053a7646287b31d39478e4628859193547865d288c5131e41128efcd7d03d634c28eecd7f04b61df28edcc230162380a8ecc22d1d39475e5d2889b208947565d281112089474e5d2850120893a5e70d88150ae63a5a743ccb31c3e37f46358dd11c2e1dbc2b189a11d0e0bd28e8cc711c320cea7c4cc711f11473e6388e190281473672281b4998338a466081c0a3972efc70f87f8a39338a409f51c79c4e03ea8e2ce2712fd3c265f68f089c5b2fb471651c397ce38ec4a551c197ce38ec1e251bf981e391459e51bd9c5208f28ddce29085546e671e8be90ae946de71d8cc70d052e2e70c8b8b12f146d670c8b8b10fd46ce6d88e2500d546c66d88e2508b946be5df8e1f162d46b65df8e1f0cc946ae6d88e2504e546a66d88e250cbd38ce7198ccb0bd9469e7128cbd0ba546967128cbd14a1468e711826ea34338f466486c6a33f38f466484b8a33b374470f896c9d6b387c75a4ea99c3e3744754519b9c3e374417a51999c3e37442f14e7f9976385c73f51979c76331c1464dc99c76331c0c54b8f9c662e3c5694b899712151430d8dc8a32b01a42ad89e70ee2420a65fcb89118a107c6e44d69971e35a2703ce27197e381a705ce27197e382a702ce27197e3812704ce27197e38227c1cbed1f05464e5e7881b034620a28c8cbcf1526164c414518f979e19cc34e8828a31b2f3c50e8828a3172f3c1528828a093366c3338153209146266cd8673139a41228c3cd9b0a8641226abcbf302de27f46ab518597e6151433c8d56a3072fcc46288091aad46065f981811aad3f2e4be81fd1f961bf43e54ec192fa3b040fe4fc992fa3f2c7e44e5987ae396407386629e07077c78186e29eef3ddc0ef4f879f0e077a8bfc1df064e0ef28bec1df0a3217128bdc2e910d21b2c29e4d3d85d221a44268d3c9c9f0ba4365814c9e3b0ce425880bb10863c7472781310b91393e4708e4e9e9f0ce47a788d09f730ce44688e4f07821ce27b4cf6906713bd619c83c106953ffe214803f113a2562778c429007e3bc43e04ecf9d9e10a276aced5085135561ba856f1aaa2b0c0324ef386ea00fc77984d296ef0dd42818b76987b30f41ba4ec59d8a0d741ba4d5f9abe0ab40bf4f0182fe3ffc7804f5f85063d7c77a4ec38606220c7dc8ec29ddf0c0c7778142a2f31b8c09587b0a2ef00c43715175896202ec35888c29e3f3c7c2584f3b8176210c79d88c29f2b3e5405d4ffd9ffa19642b751738fe6)) (q (ReplayFast.packedGroup 6 0x32b47699351187a0da48318e63192e2d6c0078ec3177e2f446d28d6119be31145888e971ae62e0c472825d24e6357c1ec8d6b21ce45741b18173249e46bc11980b3095e1cac85f936f23554e0e66f917d1cbe4d647fb8d45102a4d5c82f8b5b040239dc8698e6f1a323b0c9c19375195a1c7440a905f001e358474793611cb24d5c2b98b831ae64d4461e938506c645846b58ff107b23b046af8df31b9a48229c2cda517a238e45c18d731af62f949a88c3d23522eb49b593851abe30346098dcd218a34bc8b08df326e54e1671c9351187a4dac6af8dcd1a5e37cc7608ff102e6439c3e390eca70749cc2b189d926f54e0663b93671efe3b429bfd0db21ba311c8be537da2d21a3c8b68ccf1ffd4dee6788ced19fe46dc31e537997a2493c70e916d26ef0cd48885375995a1c7440a905f0f923db42b98e23083a3b046f983a7267e48229b9cff11d814dc66068c1321814dbe613918ca6d70f646b590a30de23c6c9b58f50a6db33dc800536b9b7e440a9b4d17b188e48729b3cd39210e45f474a8c46a6cb46a49b1c7d923554d8640a8cad1bf63f129afd1af26bb1cac881535b995a36646d28e811a414d6691c8ea2a6af205474b8d6320bd35967988d64a6ab313c6258f311f9e4d4c9aa8e5f17263a3c7f28ed11a8a310c8be53559e623f3c9a98c771d2a421c7bf8ed0a6a748e47e353519d3e48127d5c74b08ae3ba47d5916f1fae3b4c61e92051da23cc47474f7f9e623a3a8edc0491bd637347bf91daa69f0ca466d522f801a48ba739ce3f11ca372c739534d9e8e4d2e46b8cdaa69316cc66d5347919e4d1660491dea6870d3c8575341977e05e485e82332359398e65b871d1a32398c831533f9bae3ed299ecdf71a323dd47b5533b921e466a99ccc09246139ee65b8d4b06fa39ea99bce91050a2e3a99acbd126671cac7db53319b562f7425791aea61337bc984532f9b5646b2996cbdd017246ba995cdad108246ba994c09319994c9e53f8ccca64b47843ea531f997237d4308931f1fd94c8e0ba861120014c862da84511a6d4c7e7bc9000a63b47841ac531b97ce2fb414a4d899b12361c85e531991ae1fbc66953179b4e46a2915c52f24554c5642d8d751fd13996732919ca62738e492c53119e5234b296dcdb10ff62b5468d8a33118e4b6a907cf69075a1834907530f97b236946a8530d911e31b4739530b9bbe4782984c2b11f5d4a967b4870d0d264a92983c79120c54c164468e54a5833ba49609088a6073ea482f53019ac2486a97fce0d1c054bf688983d4a2b345642a852fb9b9e402297cd0450a4d4bde73791d6a5eb235c68d52f38e76302c5928db51d594bc660286d125d736d497552ef9cda157a96bd2d71d5d4b265c392c89b272e1c5e98be515aa1b4460590af1b26362c85e813523514bb692780b323514bae3cd8eac9cd339a481b52e5a5ca3da2974d0891c6224947a388d71dd93b1e600813d1d8d4b9e6558feca5cb12342c592a4a5c746a4970ca3320a14b7e5c082bb1ab94ace9599022a5bb3bfc81352dba352362485e4c37986a30dc85c52d99bea3fb296bcff11a414b565ea92d3828a4142968c8e524354b3e2da840d253d4b3604a819b07223e52965cbd31b4e46ca964cd7510b642ba963c62f1f4d4b162a48f50a5872fa45f38f56a5833d1c28e8ee6a57f35b49514e61a34e39849434fd39fa6413a95ecd6f25772e1494752b983b63f42955cad517be2dfc95591b2a56f38ec2fe90af1aea402295ad039256737ac8094bc38b6a10344cd92109f9b1fbc69b4eed9dda2f0c7e652b1980a3b1a957c6d11ada2e1c85752ad98163ab2955cd8b215d4aa67b492a5a54a395a953cf031722492a7cacf411f2a4a9660a8e54a5472e1c55b90aea5432f4c4d391b0a53f3954728529d980a1fbc763529b828a3bb2688cfe516d62dbc5b88d10a53300349175297a2fe3d0c76c529597de4a4e79a8ecea5232f540a28d1aa51f175c85051e99afe47a2946d1e116b6417a945d0692513454c4785287857a4662942cc8118fe4352941cfc30d1d4a066fe9198a4ff1fec5ea90bd118e336a93ecb3b203949ee38e905ea4f316748d351f998f631e46e051f5a1ba47d469e4e99945a466274dcb97173a3c0c69c4c49883a46aa64dcd7f07be0b5464d4c45988a312474d90d4992f3b4472c8c4518923a6c6fd890f1f8a3e6c6a38c971d313ae68098eb9200149de8439277188e397c86e917914fa47e293bd17d1eee436c63b8a7d1a713f064998fc0a4eb0a3c50490dd1f8d49ce7908fd70e9630f422b8ed31a673ba4773527196fa2d3c5d950559ea241ec82a84e1071e43c45c750559ea241ec2709054a4df35848ea526d9e0634e276fc5fd13da0c048138edf119a3c526b3d17d1eee31dc69c4d279ace349a935c769036e28246fd8ca924ce0e7c935525398963cc47e78ec324a648e46278ea31a8a3fdc623926d1d1e3b42936cb7d1e6245f4936917d16fa3cc4937917d240a2df46bd8db1172212146b98f7724e21fd4587911b1fd246c40938135224630bc6998c20a4e335cc24286af1952387c5be8d7b1b6241446ae8a33118e46c40b683630aba23c46b58bcd21ca3fa48a98bfd185e464c3ca91c112d21f4492c90db1bf62824749857307c23c9c7b6891f24e2304c8815271a1d63674760839f1f6a375c697526f9a72) (ReplayFast.packedGroup 6 0x367c6af8e771ac239bc772914f1aee34bc8118faf1a963e4470c8e391c4622849e5927307b24f225d5cf311f563b0c7e78ed3189e312c9a89223273a30f46e58c6d26a64d646568ff71a8a205445c9361251a417c9ca8e3b14ee003c6af8d611756488c53b8d5f1aee369471d8fcf273a48e49a88bd3275237cc760841d14863fc44f5817322323f7c8778ba321c623c49c491ab0fb22ec480e8d231b0a304c9d78b791ea222fc82a53af94ee357c6bb93af21494ea653b8d5f1aee38ec6e58d2f275238643b48ec1083a290c7f889eb21de4ebc69153cfa79e417a9ebcda517a23fc47ee91f0a7ab2e449de8e8f188e3b448bc8e5ea7a731ac1b48d46a7a331ac9e693cf9f5237dc0058faea79b158c6a35303a606002a9e5c5630e82350c67b8cc3143633c44e54d6993b20c047d94d5799f21be46ab52258c26317c8124bab9aee36947e7939d2472488c9a88bd31b620f649d48df31d8210745218ff113d605cc7ef90ef21e22e8c87190e711e23c6c5d59389176240746918d85186248947ad53a99b4a372c90d8d2f1c7238643b48ec1083a290c9e4cff113d605cc87790e3203a36147a852219e624e6c623922121b94e6e9cd90daa7434e049d093bd1e622e446238e5f22f23a3c76853a1a702337c79893a11f563f3c5ea8ed3189e312c9a8939d244630f491c93591b9631b47fb8d4516fa4e9c9ca93c924464e9c9ca8b7d1b964d4461e8cab1bee2f549d48e8f1da23ddc5db8bb5176235a49d3939516fa31b46e58cab1bee2f548f08a771abe35dc9c58173161e3fc45d98ec106520ac41d38f5f1f5e0adc00591431ea935a60d387c31f5e0ac47608ff11486367c4f58173223243bc87890fb0fea348c80e8bb3181e360c9c590e71abe35a420886bb20fa35540cf8adf20754ea65be922318da3f3c9ce923926a232ac9d491e10f863ebc1588ec11fe227ac88c8ba30fea4b529e4d273031a4eb47608ff11486367c4f58173223243bc5d187f525aa2ed45d88bb31a4640747188d8321ce389c9d7904505a233b43ed515597fa30bc1a78795238e45548c6514b8ed20e9c9d9914b21254f1e62a903aa78b2dfc5ea90511aba231c49493c39ae635ec5f290e51fd24e2c7f093c1985e47029dfced70d214ef65c88f31236d4eee494929aa77331b423f8cfb276f329c8eb53b582760adc5ba53b38ed24dca9d8cd7727154ebe6078a771abe07fc88153ad995637dc15887691f5e4eae7ba8d2ea7532df453b8d5f1aee0f649c58d6b161e4b5485553a798da32ac65e8dd10d5e3cdc9c987d4a7434e847988ec31f9e313c62593a716222df462193a919524e5492884fd1eee3a3c76853a9a446372c5888b7d26a249cc0c68bd52752310c27e8f771d1e3b429d4d25127524e543fa8dfb0d5e446c79b93891e4e3b0448f87691a5d4ea65888b7d18864b547bb8e8f1da14e9e6a2935919be4e728f1cd7f23c54c8e67b93229ce731b444789ed1ce54e9609d82b722214e8e8d78bf526f9488e9119366a7434e847988ed31f564d4461e8ec31e624e8c5888b7d1886494427e91b6a7474e5450486af195234b47938ca90d5e37ec7698c4f1896247c84a8c6d141234b478b8dcb16222df48eb921b1c7629dc71c8d5f1aee0f646b590a50de23d4478d9086a7433cc46278fcf189635149ac8cdf27394e7e74f9366a73b397c9cdd22322f94e66654939794121abc6964f37941234b28dbce9f1eed4e567478e58992f35dc9bfc3d92141421e6df9126a72733cc67690d8a7033594798938127263a3c768908726fe3cc464b9395192e34640058f31189e312c8db8f371a322d5c6b08df716fe3b4c9a88c3d162215cc6b9939716220e9c62b8ec11a5e3fc46e681732716357a9cbc1ad093e3464005914319563d5279bccdf1b8146de64b8d1900163cc47478c4f189639647b98cdf1b814e5668c800b189e312c9ca935124e634641ea910d16ae32546b087c321a6002c89f81ad1bee3a3c5bf8c771f562c442b9818d1ef63dcc6b98f611f2634bc99e8e5915fe375c9b98ec11fe205cc8738e2719e233fc68091b71e6e46829caccdf1b814e4e63b93671efe3b429c8cae724054e3e5889082a71b373412e9022a70f3c54823538b87b2439a9a7c8d7269d325e7988b7f17263b4c9a88c3d1d86121464b8ec3090a2dfc5c98bd51e623f3c627938b17aa494c7618f311d1e3b447e78c4f270e4d6472f8cdf22f94e1e7478e59090a2f546258ff71a8a4e1c9c4926b1d81325e9398bd51e623f3c627938b19be3a3c72c8ca915ce3b445ea8fcf189e312c8be8e5f26b2351424f86af24ae498464b88d71d8241447c09388a717494458890830c5e0754828938b249d49465ea9251146602cc828926527173f7c03353899b3a47c29c3cd7316fe2f541b1855d1f7a35ac8728fe91aba0f64614892923814dce1d38fb4a70b46bc257872b2206462a7b9cc4314123dca9bacef51e154dbe0bc90a1235e389c7209028a4a32df46d28bd523520d8c8b08fbd24a14dee4ec88ad26f5325e5738ca91a5a0f8476b839f1ea94c465048ca90ae61abc9888f92a6d735dc9b54e63987a38f40a586351ebe355446b938386520a146e153819aca3cc49aa93811d1e3b44843937f1e623a3c7688fab18d61c746568ed326a23f3c63b8c4f18964e0c7988e8f1da22f947d58c6b0e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x4dda88ecc6b0ac61a1446690631cce409a929cf3127aa312c6a28ff71d1e2eec72c92531b4e36847618ec1035a1abc654849f2612002c8a18f54a4a73cc47478c4b1fee2eec72c8bd50e0e2e0c6bd8b671a8a4f547698b97187a35b45f292530d5e32a424f81ad1bea447462a91fca4a73b0c929925520a2357451988c7262e0d8c2ae8bcd1ad63fa45fe8c2f231d423e2d584431ca6423c67f8d0118363c7a87bcb291d523aec8c052558fea4a2488d9388a23b1abc6548bd50e0e2e0c6bd8d6d17ca2e5c88e88d7118e495487b8b831ada2c3c0339327278543de6ae93c5125220fc6668411114642946b5912307ee4f0485a511da23a1abc6548bd50e0e2e0c6bd8d6d172a2f945cb90510f161fd4587806721ee43e47f490e722a638b48348ccd14d62ee48ad80d3018a29fc1228f5b19a6495288ec6af19522f543838b8316ce35b45c88b972512414446b9255278a20fc40093f0a64f454c9934cd382c6334a8adcd7b177225a48ad90e521be44748e08c2d1852365c38090570f8e457a82bd1c720ae2fe480f4f3d8b563cf25dccc0d1826365a5ddcbd50e0e2e0c6bd8d6d17ca36ac5dd8ff102e6446486f8fe921ce1fd451a9051278a3334463896917723f825ddcdab17aa1c1c5c18b671ada2e449449051107a46b44f5911921e628d49f84bb997fa471a944cd6d17221e2c03390f322a64fc29fecf3119be4ff25d5cbd11b56493293ecda107a649f2985c88f2615316662c9202a743467462cc34723314f867429198a617351c7cd930b16b547467fa8fb5017a47429fed3fd18ee34e48be8f7f1da14ff67e79381189e312c9ce93591fee35149fe8c4b189e3f3c9ce93591a8a3fdc7d5922326a23b4c9f08c4b189e3f3c9ce93591a8a22e46568ff71ade3eac9118c591896313c7e7939d26b2351445c8ff71f56488c9a88ed327421a149398d6f24464d4461e8bab17a6369c6568c6d131640444d3928902da0d8c94588a321f245845dc8bbb1abe493c8d78dcf14ee0b1428787a123c23cbc5ad93071ebd2eae7bb8e8f1da14e8676993a11f5631b465688b920be003c7888d6f1da64d442b18bab1eee3a3c76853a1a6a249cc45c8cad1ade3eac6368c3d2742377c9468a771abe228c9448f771d1e3b429d0d35124e63eac6368cad1172417c0078d6f26a24e849ff84051c462f4c6d38c3d13164044945816d06c623c470c8bb91776256c87c916122a644f46aa924f235e33347148aa5058a143c9e453ff9eee3a3c7684c59a72a1abc1478bd318da3e946f88ec1083a4ebc7bb8e8f1da14f8676193e1051e1a1462c8c55272a49cc9ff8dab18da22e46568d6f26a230f48788dab195a35bc6368c3d14863fc47f985d1116e27ac7cf90ef1c72228c2038d231abe355472293df16b61f0c38885c320c640c41b487911a1143c676082b11bde4c2400587c316ae39bc7d493df192a418c6af93731c621e4445183d91bae3d7c7cf91d7095a1adc41f8e3b21e2458c8718fbb1e364cda9ffcf771d1e3b429f0d2231896313c7e7939d26b2351445c8cad1fee3eac6368ed320be003c73c93e126a2488c6368cad1172417c1008e6f26123b046b78fcf273a48e47f889eb174632b463688b920be080473793091d823fc488c8a351b564d4461e8b5b27be357c9ee8f9f27fe158c6d58c6d195a22e482f800f1e222d6c9a88bb517624f8c6ef8def23c23b045218ff113d605cc88c90ef21e2438c51a8d23203a3e7c6078d8527b54f8e5d88bb50ac636ac6368cad1172417c1008e6f001e3c445ad8e0126a23ebc1588ec114863fc44f58173223243bc87890e3146a348c80e8f9f181e36149ed928d1bce4e4a9ffc8a324e54f869ca86af24054ff69a993fd27c23b0c5be8bd51ade3b4c30092d50fea2c3c033911921ce454c6b793e51d820e9c1588cab2612002c8a193ff18a63d529ffd3e51d824ffc7138cab26a236ac9ee91af1f3e41a47608e41133e38e4535930924e6355400588cd27c54ffe8ff9394a7fb3ddc7478ed09dbf112c76f53fb9a424fe61478df51f894fde1b485fd0c6a3a949779034a7eb37446358cad0ac61a147528b5b001e39e47408ddb27254fce8d78bf721d94fc6666906914d62e2a9f7cdf51f49495693992610af6495490153ed96fa2f546bd8173161e46b48d7883d17f2336c8af9103217e2d348c5518f8032463a9f5cdab235e2fd488153e999da329a92dcbd51fe246b45c5883d24b619d29f3cdab235e267c7cf53e59b42174483453e39dfe40aa9f0cb7d1f3a3ddc7478ed09f3b05144d38f9c9a13467c2ce8d0923494f7e6368dcf14ee47829eecdab1fe2174488c8a3520d14f6e71c8c3d1c7629dc6af892f1aaa2e3c466907b1c4e409a9ecd3a91aa94ebe4c585d125154ea62b188cd1d4a44f400752899b4e40449448f9ea7933cbc7af528b9b4e4a2c8d44bab97a6369c4c5901106c623c48b09153235e41a46668e4112b638e481288cd1aa94e866368cad1172417c5ad8e01272631b465688b920be1f247b68d6f1baa4e847bb8e8f1da14e866d3898b20224f5c4788ec122a60e9c7da8e1920d14e069c093a11e624f529d0d2212742337c7988fab175632ac6fb8fcf1da6313c625935124464e7461e8dcb18da4d4c9ac8ff71a8a205445c93a7275a4a3482f93951d8238ec447847f14ee2d6c00782011486) (ReplayFast.packedGroup 6 0x446c7de92e2a7ff35bc7d78f8f0f86415c9ef9008a60f37d46558c8118fe06b49ac8faf1a8a3cfe00586af1e4e316264dc6af035a37d46558c591cf22d5c7d753b998da31e465e848b114640246e78a77277247548eb8f1d1936384479f4f57925235747ab91290145415e1ec8ebf199744b403c4cc79bea32ac6b78b691fae1d2c22b8c3d18fa320c6428c87198e332c6a48d391da23d0c76c924b1e064d4c9ac925316fa18046a28b0f00ce439c35791531c4e4f947578eb127b239e464a8f2d2406316462a927326e64e2c6ec8dd7208e402280fd0891fae115c7748ee7203e115c7748ee721123f5c71c905722e63b8c10b87c3234a12342c58f1ca03f41345aa91730b1a415e120863520a5403e636888f23a644fc678900ea06738c4492934ca3f747ec72f505398fe497c829845f14ce208c81a90330bfa38ca92ace3921be30746b78d7b1fae3f647748d3b18f247cc5be8d5d21ce41447188a3311ae231c7a391bf18da223c21a91e10fee41fa98cc0ab26314dae5f38ee91a7631e49ef91f320122df4451936aa5fb2df45e8817921424fb48d78bf9238e449c4034f07893e32ac7d7800b22860f543e192051da242247eb8fd9173e45a492f91731dc641345aa8ff31d5d497e120863522253b8e71c8e6b21a242247eb845722e63c5449790090bfa3b8a7f9c49f074e3d529f6cb7d17a205e417b90a1235a46bc71381ff04663904876937d27da27b46c88fb31c72356a92dcc6d19563ebc3e18cbd1fb22e7c8b4888f23c2379c9c94e839b562f449028ed11ade422422b8ee91d06496c0d68eb11a763fc47f98c7902e6446466691f30fea334a92dcfd7173a307c6c08b9f1b562f446558d6f16d2115c92d8c8118fe31dc925935926a635145be849f24be3f648348ccd1c3229ac53f91731e0e45a292dcb9d183e36045cf8dab17a232ac6b78ee91a7631e48f98b7d1f1e497c6664e83a1123f5c7ec8b9d183e36045cf8dab17a248147688c1d1ade35ec5b484571dd23b9c7418e23035a141c4508eb11a763c0c7f88a4318f631e472f89eb02e644648f9935921de43fc86f87f5146a2df46ae8d4520d2333482890e71c622d5471c88d7118e45cc7a388cd1e4a46fa741cdab17a22e745b48e83190231fc63b924b26b24d4c6a28b7d093e497c5be8dab17a232ac6b78b671fae115c8348ccd1c3229ac8b9925b22321fd482888d71e8e0d1497e4e839b562f4460e8b9d08ae3ba469d8c7923e62df492f8b7d1b562f446558d6f1af62d9c7eb8fd908ae41a46668e3914d645cc92d89eb02e6446487790f321fe437c87387f5171641446ae8a431466235c4638e311e8e46fc4478f85086a3a0c81a4cd396fa357420890e69e0f18d497e4f8f98da3f5c7ec8a7f114645a480492f7911e3e146e792f69e4b223c21a907f1e4a41aa6c0cdab17a235bc6bd8b6b16ce09ec0bc9069199a46bc7f88a6b171627dc400912723d64fcc5fc90eb178e428297ed2fd1f09497e51a86b72232497a8dfd1690126045c8e38bfd237e3f846c08f8ea7cf31b460e8c19111e3e34734848d1e3d33266558d6f16d242247eb84571dd231f46418c85190e33246658d491a723b447a18ed91a423c0c9258bd11b564d649a98d4524a62df430087f5161e019c9ee911921ce454c7578eb127ce3e7c8348def1dce38e45358e1927b245cc7839032a5db4d4461e8e9f1a9143961478c6b195a3f129eccb571f5d494e5ea8b7d028a180482852d397aa2df496953fd981a304c8755381a7024ff466f9252985b2d9c53e8da71ada2e4492c906914d6228c53f8b8b185a2002732cc6b0ac61dbc7328ea4a5172f4c6d3928b20d202cc51a9119235938b66d083d320d14fbe5d591190fea2f44963518f8ff609ec85093d59aba10446664dc59b8a480a62ccdf518b1494e7d58f311d1e3b448be8e5f172a313c9ac925326a631ac65693d51896351424f8ff71ada2e5c769918f0d5e0a3c9f78ec314fa38b45e9828f0d5e31ac65685631d4a003c73c8e811be23b0420e928b1c322d549ec4e2da4e638b43578cad093e3b041cf8df11d020f8476b8f54a31f3cc47478ed122fa397c5ca8c4f26b2494c9a993d51896351424f8ff7170635b45cb8fab1cb22f446d5918f1e623a3c72c8dab1da245f472f8b95189e4d64929935318963fdc5c18d4527aa3b4c5cb8c3d1d8a35b47d590e501224bb47f881732232439c51a8e2719a632f46358cad093e158c8318b5b040239bc73a8ddd2725334e939938b0f8e357c6698e19048249548264cd3835a31ac656849f19a631ac656849f00163ea48a1905f18ae3d52669ce75234a377c6f08cd306d217f483187c916b6444c73581292081334e6688cd71e6a3ffa976c1ad195a127c76083a72612002c8a18f54a1cb3a3c72c8dab195a127c5c18d6d172e3eac87281ad195a127c1d393090016450c7aa50e59d823fc44f58173223243947f490e7146a389c8348ccd16aa38e44b48d55223a49cc3e38a7f2382305c881518f9d8629f49eb8ec1073e0e9c8c7927327864e2c6168a7f24b228d488c911b25d938b66b68bd314fa369c5c18d7b17ca4e241b1855d11e235ac5dc87c721d94f0e5e881730aba4bb2616cb831af62e4c5f290e51fd2470460b8c2d264f4794875518f98d632b42b186851d4a1f2476b8f54a4ab101c6aa5377963a)) (q (ReplayFast.packedGroup 6 0x4a2c8f28b8b21d6329c4fb53f79a420a3c9fb828f117231ac6568dcf14ee4a329fbce9b27ee0a3c6568df11f894fde757938915aa2e7c9fb9168a7d349649f48a351a42446c35791f123523abc7118df11d020f8476b8f54a1ff1d2c22b8ee91dde4e048448fd725da4ee47cb8bd31b4e36c49e4867b1ade35ec5b58b691f563b9c6818c3d183e48147a18ed11db23a0c9fa8d2127ae4f0c87f8685117231ac65693d725163abc70c8a6b074e4ea48b950ffa3ca49648758ca71469477645c8c6b195a0da483187c91dae0e9c1cf8f54a18722e465683a725d14bbe9779036a30f46bc3958bf12206461c8ee90c2a5d31a1463589c127514fee66b8f8d99fe34049bacf1f26e93cee2d58c1d18323cec67e9174a6bb307c127935d0a7d4fe665693f8a24b449461e8b9d1e863b648fd512598fa3b6c92550e59a4237c48724ca7a2324fca9fac8b927e94ee67d593c918d632b43a584571dd23bbc33d8b69270242249dc8c1f240a3d0c76c8e83194e158c22b8ee91dde19ec7a19205183e31ac6568d6f1af62dac45c86851d4a003c73c8cc71a422f446d59125173a307c22b8ee91dde19ec7a19205195a158c45c8c6b0d0a3a940078e79198e34846c082011cde2d6c65e8f8d1bba4e4a7c6ce391fae3f645cf8c1f183a30646568ee91cea34ec9ef8fed1f22402408b831722d21dec7c68f1ca24b33342568a350d6e20fc88c91af1fe24fcc88191e717f244945e38d6a994f3b9c65388b91db2481460f8b9d18d632b47eb8fd908ae101c4518a7f22e640249fd9205183e2e746358dcf14ee4f7c9468b5b051e418c69083691b022e7c8b453fb9d3606b49ff9169173e36049fd4ca7a7d234846fa828f1f894ee69c090891fae340c61e53e99ade2f446d58ccd095a28d49aed11926ba46ba9ffcc6b06d2497c3e490629d073e3c74d8c8118fe3a0a7c7cc7b18f23a0e9ac8d44998f1abc62c508da11642347858ccf1da94f269e4938121123f5c5cb8d031879332635b883f1f7a4f129e4c74b08ae3ba4777867b1ade35ec5b48b67270242247eb92ed27921d2c22b8ee91dde19ec5b4938121123eac6558cc91ba237d46638b9d1e863b648fd935316fa3a0c5068f8f1ba232ac65e8b691dd24c1c69d8c7b18f231b49ac8d450d5e31649c987d49f1f3b9c7c78cab197a35bc63693ff21420f648048dcf14ee4f7c8eb87c31f5e16bc9f453ff98da307c60e8c19195632f46b78fd71fb22e7c8b4888f27fe167415885af2772415c8048dcf23ae33b46534f8f9d36320463f81ad26b23ebc6a2800b093e1abc8a18f549d07115c7748eef0cf63d0c76c8b691d062df45ea8c1f183237d46e88ee91ade35ec5b48c7b18f24d646a28f8f0d5e31b46e88cab197a31649c987d49f1f3b9c7c787fb231e42846ae90511b0e1f1c1d188c7217a457c8c64f8f96fa2f549028ed1183e307460c8be717d232ac7748eef0cf635bc8448fd71fb22e7c7c7859d056216bc7588da12772415c7ab8ccd201245a435b8dcf1f7a35ac9748e27201d3e3e5be8d6f1f1e415c8048f8527be1f0a741ce9b190231fc9ac8d450d5e127c0d68df519563e1400591431ea93326655874b08ae3ba4777867b1ade2da49c090891fae3f647d58cc9187a2e7460c8c1d183e48147a18ed11db234845e88dab1d06377c6fc8def1d5e3fc4521817913d605cc88c8b9f21de43fc3fa8a3523f64d4c5be90e71c4e334c50691692066403c74d8c8118fe06b49ac8d45093e407c9c587c720123b542fe907f1c72101c90f917324be109a83fd04d16aa45cc14f863524be117c83f4cd396d22e748fd93531ade42247eb845720d2333470c8b5522e6334c92a81ad1c72437c60e8d6f1af62da48448fd71fb23ba47739255190231fc63b924b26b24d4c6a28b7d1aba127c87390511c6228cc46b88c71e8e0d1482991be9d07115c7748eef0cf63d0c76c92051a4236ac7688b9d195635bc5b490891fae3f64741925b035a141c4508eb11a763c0c7f88c7b18f2397c0bc89eb02e644648f99359173e43e451a8b7d1a8a439c9b58fd71fb228345cf9169111e31b460f8bed17d2422c22b89ed1cd227b460f8e3927ce3bd466b8f0a9cd341345aa91730b1a23349f38e691e4a2bec7a393191f714dae77387c719a23b5292dc4571dd23bbc33d8f431db23a0c6d58bd1195635bc5b490891f5e1f0c92d936b18ee4a14925935316fa283487d87fb02f242848d691af107a087466d50fb893e32ac7d783d51b5648147688beb17d235bc7eb8fd9173e45a492f9173080e43ec6558faf0016450c5aa8ff31d5d43ee82684ad146a1adc87d91191ad641f40e191aea4b732ac22b8ee91dde19ec7a18ed91d063ebc0058eff0f8636ac5e88fc3183e30645f38beb1ade2da48448fd71fb23b9c92d8c77250a492c9a98b7d141a4bf478384ad146a1adc88c8d6b235e2fe4881525b99563ebc0058eff0f8636ac22b8ee91dde19ec7a18ed91f86307c60c8be717d635bc7eb8fd91a7631e48fc93df23e6402450693ed24b54f267cb8db11b4e2f4c9e48b6918fa320c69c8f431db2492c781935316fa3e729e4cc3d173a307c7a18ed923f64d4c3448b7d279233348348a6b2062414451988c7262e05b41b18d6b179a2ff4881503197a61e2c3fa90f3223647c45c550f197a64b8e3fd8ad525c54f265e98a350d6e) (ReplayFast.packedGroup 6 0x38e447289d9201235dc75f93cb1f2e4d6c7ee913c9d7f3f0c5f38beb22d22e7c17b8d5b1b7e4df29e1d05f26c23b9c3e48b5b001e34847b68d611cf22f449c58e39278632b4635905f040239bc5ad92051da23ba49e78d191d6234ec7f893df02e640248718ebea7873e5c9ad935d278601347ee8eaf1be61da46978dd71b964ecc1cf8e9aa787481476893c327ae438c7578ebf1be61da49bd5363883a4d8c8f8537ba0123734697513d9d5e37cc89e4fdda7ae1f647ee513d91ca35843b483a71a5e44f46e5937a9fbb2f4420e8ff11fba46aa9e5c8e5102a32b445c8c6b0ac63a94100914f1dca39bc5ad8e771f5237dc9e88e7b1a323e444508d3b1b96474c23f93caa717205422b8ee91d2e34ec700921b1bba4e4a80fcd7720ad329e793891f2071334e6698db116fa2f547eb8fd908ae3ba49af938520122e7c6e691692706408c2fe8f931bc22b7c2b98d3b18da47548998f2d194d334e69093a99bf632a4357919d26223c9c69d891f2435329e78a903ea707069c7708e6b27be157c74d8bd517da2fa47eb8fd908ae45a42fe921f1daa1cac8d789eb22323f7c87c87f511e240cc81b90351c92052c31a91ab1e8e45cc5199382a70b307c60c8179270a4d028f2c41121414a2e5048dfb17fe4c4474d53f79c723f5c22b83ab0c1245cc8048adf21cb373481c53af9e863b649028be717d63c345048c551a424ebc6fb8dcd2076069c1cc93df1cde346474d53afa0120f646bb935f1ad63634378907aa6bf307c1ec93b11aee428c0b9935ea7d336e478e5071a40a3b447a19300a5fb07fc6688ffea60336946ce8d211d5e4c443b48d3b1b96499a915cdb1031a2df45ea8ed9240a3f0c60f8c1917ce2fac7eb8fd902f248ac0c68fd71fb231b490d9301123e29dc7938eff201235dc97e91dca4573a6c2b993111f26348448f81a726823bfc8688e6b27463b7c97e8d772011355e2d8917297ff31b444793009e1b48147688f431fae3f647748df71eea34ec6e58c6d274e4eb49808d211d5e29dc7f8900902f205cc6bb8b9f21ce33440ff8ed49e17335c78550c39e8e3d3c8d68cf91e6634828eecd2119524bbe357919ca30f346490d8d3a9eeb15cc68c8f751f254c066e5930123a944765ea8eef0cf63d0c90287fb02f243c48288f97107a46b469093799ee64e9c69d50ff8e96115c77491f7187a32146438ff726b24494777867aa6b34d645b88ea2a3ef47dc76c8f431dde19ea9e4d38121123f5c9e48b971a0630f29fac67b240a3d0c76c8d2127ea3a0a892ce5f224a2e5c5c88f43187a3b646418f02a7732f448d7532b97a24caa675d1091eda44448278ceb19814f267d593c918d632b43a584571dd23bbc33d8d6f16d24e048448fd725da44949dc8d03187a48147a18ed91d0622e487f84571dd23bbc33d8f43240a307c60e8c1918d642247eb8fd921164fe469093791fe205e49fd537988ae3ba4777867b240a22e47688cad1d5e3ac41d393090016450c7aa50ff9f2e36c46d38bd3032243fc45c84571dd23bbc33d8f43240a31ac65690891fae3f6471c9379080e122c4519173201244745e98da71b6222e46358cad1ade35ec5b59187083a3fc40bc8fdf173e23c48b491ab06d217f472492ef20c5461e45c8f431db248147688c1f183231ac6568eaf230e05e45cf916906d2418c3e48b5b27be3a6c1cf925ea23b34846e8828f1f8a417c6ed939316b54de671c8bd31b4e22e490284571dd23bbc33d8f4317ce2fac6358cad1ade42247eb8fd91dce158c34293f520c634843e48b5b001e3c449bc88cd223a409471386f90602390480491af02f205cc5cf90e31daa36fc83d537988ae3ba47738e391f8642247eb8fd922e63b8c497916920122e7c1808179204e317c9bc50ffa1fe369c45c920508ae3ba4777867b1e8631ac6568d6f1fae158c34293f520c634843e48b5b001e080478891dd117231ac656856320c6003c7888b5b1cd61f248858685240a3b445f38beb1fae3f648618eaf1fe205e40b98b9f21c645a476f858d201244747138e90a3bb45cc8ee8ff116aa446451a904ca3bb39ac8858f431db248147688fc31fae3f6475791dd1b4e36c460f8d6f1af62dac786817913d645845cf91e7218a36fc6688ed49e1b3b945e98da71f86307c5f38beb211646bc7208f0d1b4e2f4c8d78e4104f60bdc8268e911ab638645ff8d9b26f2355c76a4f0d9e1a33446778cd719da330c785922b1e9d477680493df1dbe3a6c8b4842d173e05e49bc50ff9dce43fc5e98da711723d0c76c92051da231ac6568d6f1fae3f6422b817902e644647ef8b9f21c628d447891691d7e41341b4900920c617f45ad8e6d27be157c74d91dd1d5e10745aa91ab22e6392431a9070a1ff43fc60f8c191af62dac7f8932b235e461c3958ebf17e21bc287fcd211ba20a3c7e2905f1bb64e4c5ad53b99f564f24656874b08ae3ba4777867b1ade2da49c090891fae4bb49dc8f971b4e2f4c87f93e917a6369c6d88d6f1af62dac5b48c7d190632146438d491a724d647688f431a8a3b647819011134e0d8c2ae88f1275e45849fe91ef1d5e43ac9f990e4a7d330f460f92051e863b4476c8e8311724fa45b48f431db23a0c45c92051da2307c5ce8bd318d632b47eb8fd908ae38e420388a314fe45cc80493f717a6369c6d88d6f1af62dac5b393d72786))) (q (q (ReplayFast.packedGroup 6 0x40fe6fb8f90977b41445de91a8a55338e43a08f511b723e527e0cd4d088548a691484431f824aa47825229982e48a27e0c21b1f823942819c8151b96474c8f08fa9034e4194879cc5b1a5d44ae010929ea70731746974cc58ed234ba79ec4fd2521423e8478c171e79411e5ad8e6b0f92442c8238cc520814e166b78b850e0e428444c90aea69337d47544f4d9e264e0666f9380a59f2f5c7b1896f259e169c7a64bc597aa344c5e28bcb26914d7e5ea8f6312de1e549678f4d9a262f146018c0108a23d329fbcd9f27ed334e1be8cad1d624f42986cdcb261941c66d88b7d17aa05e46d29341235e45b45fa8ed4a7ef290c7ea53819a064e029d7c293061a49b27c6c4fd090a49b29fac895103243a28fbcdcd1c360974795534f97aa4d3a9e4c1ff21cd4d365ea8e310b464d326c7c7f522322c3c6bd91ad235e08cc8938bf517f2448c6c790e6a7034e048448fd70e96115c7748c3d279247da9e1ceaf1d6247468828f6d23a13eae6668a6b20d149765ea8173161e49729e4d38121123f5c3a584571dd23bbc33d912527924bb47d58c3d16d2115c7748eef0cf63d0c76c8e83241a48147688b9d172e42249e18b6908ae3ba4777867b1e863b64741920d240a2f9c5f4908917aa2df49fa8f8d16fa2f5422b8ee91dde19ec7a18ed9241a481471c93af1f2e4fdc2bf907119a6115c7748f431db2483471c90711b622df45ea92051da2307460c8b9d16ce3f5c7ec8a0918aa34849af90091b9a4e145cf91690bfa4e0c81d8de11be63abc20e8ff113d605cc88c912b1fbe43bc87987f5123623c481991ab1c9240dc3fb90d11cd6487c81f90411daa3c547139335180238dc8738cd9236a360c45f8fdaa7ef115c7748eef0cf62f545be8e39275e3e5c7a18ed9240a3f5c7ec92511a4237ec6548a090d5e4674793891f27ee4a2c8b48b9f0ff644746ae8d8b23c93e367c6901f2012373480589291eae15fc7cb8df719564de4690935d00161f0c5ab914327be358474d81ad093e15cc6978c571ea94d7665592051da22f9c5f48fed1f5e39247588f8b1fe24584190500b9dd23bbc33d8f431db248345be901f201209747e18fd71fb245a45cf900b1b1642843e3937ca0173ba4777867b1e863b649068dcd240a402c5be8bd51dd23bbc33d8f431db248345ce8b971fae3f649ae935f201209748b48b9f223a4e146d88aeaa01734846fd8ca914121abc8ce92670faa15cc9ef8d3a9f1b2df45ea8be717d2115c7748eef0cf64ebc7cb8f8d1b622df45ea8f431db248147688b671fae3f6422b8a0918aa34846d2925126be4e142bf9009173e37348b493830bfa40ec6f08df31d5e10747f889eb22323f7c87a87f500c223c481991ab1c9240dc3fb90d11cd6487c81f90411daa3c54713872b1c6e4034805832923753e367c692051da23d0c6cc8d8b1b4a367482b8d211d5e402465486af233a1da46e68ca69f1b3e342bf8f569f1b115c7748eef0cf62f545be93af1f2e3d0c76c8cd324094fd65be8b6908ae3ba4777867b1e863b64741920d1f861a3c8448fd71fb23b9c9fa8f8d031a2df49028ed108ae3ba4777867b1e8638e47868f970afe4c0471c818d17aa115c7748eef0cf63d0c76c92051da2307c60e8c191fae3f649158dfb1bfe37cc6908eaf083a3fc40bc8fdf173e23c48b491ab13da39247398e9b0ae63e4c48f81a71dc23bfc8688e6b0abe3b7c81b903d201213dc31a85391aae3c72915ce39183e307460c8fd71fb2422c22b922b27f53e367c68f431db248340c68b7d17ce2fac7eb8fd91c4a37dc78688e513b21d048048d7725fa0e747858d8d1ab60bdc3788b9f1ad607fc6688ed49e172df49028be717d23f5c7ec908b1e1632ac5ea87fb02f2298466d8f8b107a39248d68fed1e7e3482785cf0b1aee354c5be8bd5240a307c5f38beb17d23f5c7ec8b9f1dea3cec6dc8d5b14ca1bc487191191f7a35ac2898cdb03fe3e2c46b883d1daa266c86152fd9aee3f0c3478b9d172e2bac0a792fd1ad53e367cb857f1f1a23944ec916920122e7c6bb92fd21413e360c68bd51dd23bbc33d8f431db248147688c1f183a30645f38beb1fae3f648388f8d1bf637fc6f98d211d5e10747f8817902e63f7c5cf90e311e245a48d589ed1c9239cc74d85731f26247c0d38ee11dfe4344735855f1dbe40dc81e900909ee14e46bb93e91ab53e360c68ed9183e307460c8fd71fb2422c9158b9f22d22ffc74d849f0ae63d8451093771f194fd65be8b691dd23bbc33d8f431db23a0c9028fd71fb24fd471c88e513b21d0480491871aee2df45ea8c1917ce2fac6bd8d8d1b0e356c17b8a650de23dc45cf8fbd1ad645a46ae905103fe1e54463918d2245461e8c38dfb1bee34849288f96a30f06345be8ee91dde19ec7a18fd71fb2422c88e8b9f22d23c2c7eb8fd9173e35dc6a98b7d17aa481460f8be717d63bd479d8db91ab6299437891191f7a35ac6ae905103fe2a6c3ca883d21863b529facb691dd23bbc33d8f431db23a0c0c68b7d17aa48149fa87fb223a35748288d991b1638c446b90a11e8e389c09d9027099e3aec7a58ee1230e3e5c6d291dca7eb307c60e8c191fae3f649fd908aa7874d4c6568c6b102a22e49e184571dd23bbc33d8f431db22da474188b9102a31ac65692051da23f5c7ec93f50ac63a945ad800f1cee434c6b08e792716) (ReplayFast.packedGroup 6 0x3ba477792ed1fb242045ea8d6f170a394c873915d214605cc57793eb1e262072840cd2121021a245068f9722d2394c58c8f1f22ba30140d98aef0b0542063a5845727022e145ea8d6f1fae3ba47778b6725da3f646ae8e31145606cc8b4908121ce157441f88011e3e3e5c6d393f09f733b9c15d85d722ba2bbc7899206a7e34e249f84f1f99fe3c7c7dc8afb19da4c7a729cfd71fb20fbc6688ed49c9b3fc49f850819fae3f641f78cd11da9455e6b78b850f162c3c87383ef220549861d6860d1eb54e6e6258c4f1f3a4d647fb939b1e623b4c5b493531a8a3f0c9c08d551d864d4461e9261272a37ec50486af19524674793891f22ae49cc84085d7170a1fd4587911b21ce362c7b28e4ca1034dc47bb8e8f1da1346e5158d1aa7eb4ccc8814fbb9b621e2c3fa8b0f22364ff46a88f5a9d1732a48ce53338bae2e146049332a5f331b46e58a7725f23a2a8abd15726e23ddc7478ed0a2af2c3c9d88f6b1abd4ec65c2800d1aee439a930cf811eee3a3c7684fc1831a4e945108d2ea6972f54097934a9aab488c6558df71b9638049a88c3d1d8a2e146aa922317aa372c9a88c3d170a3f0493092730bae4ec488e8f771d1e3b427e0d2231956372c9a88fc11d820e9c9d682b12612314c00591431ea935569ca8dd114121abc93391ff233a2b7c62d8c5f0faa0f8473c8f271aaa478c738910d16ae247c84e8d4b1f5e486c47e8d05114238e474e8cf119ae38d48fb8d591a4e3a8451585d719aa3d7c9a7828500ce455c7dd53b1995637dc5ea8ec516d62da43fa8b0f22324ec48738ff11abe362c76091af0ed24c243958b571ac240ec9fa825d26f949869118df717aa372c9a88b8516d62da4715818d275a3b046cf8a431fe227ac88c90ef17461fd445b8bb117664074718812f1b0649848528e27001a357c6938f6b1efb3df48134fc196d62da47f889eb22322e8c3fa92d297ff23945ff537189fa4b4a7b2cbd5134e3e1627e91a89f0336945ea89a709fa46a47c092d29f3b3cc49ce539b9e624e6c5b48fdb26a63e747688f311d1d3e766258c4f1fb64d646a28ed31e624d446b79381170a3ddc92986011f3a2c3c0338ec321ce454c2eb93e524e63b047c293950af647fa9aec5d71ad53d5e9c987d4a2732f546ae9051079e20f485f8fdf23593e166f782b1074e2e146b79253161e439c2eb92731c4e32ac03391530fea44643008bd51b5646bc7cf8fab1c8238e46aa88cd1f0a002c8a18eff2056314c7aa4fdb9e624e727a6ceff1f653f0e7e18d03187a3f5c8448f4d1fb63cc47478ed122fa34047e18d03187a3f5c8448c4b189e397c9ac8d451fee31dc7988e8f1da24d9c7e79381211e44e47ab935326ba3b0c5e98815195a15cc84782f710e2139456a875d093e31dc7478ed126ce35cc6bd8be51f9e3f0c6818c3d1fae42247b28d7b170e423c5f28815195a15cc17b849f1ae631dc7e18d03187a36949b88fc121022eb47298e49251e49cc74d8ddf1bce378c6e68d5f001a415c65292a909ba33fc91452a9a0c2003c7368d611d2e3d848ed92a89d3735cc8478d7b17ca36949b881791d3637cc7f88ec09d3720542b98d2f123e3a6c7d491ba9ca7423c56a8e5d2356395409a91b51ca542068478ad5261e364c8404f659cb237ec93586af2622499c7408ec124ae38e46e68e79083a4e246ce8e291abe003c8d58bad26e200347a88f6520c236146df8e531c6239549008c35186230cc7ae883d1e5e457c2a88f08a273423c56a8c771f86340c61e8fd721123cc47478ed126ce312c6278e5f26b23fdc6b98d7b1a8a4e045f28fcf174e436c95e927320164d4c6568685227239649838ec31b4e2f4c93b9371255e35448404fdb9fb632b47e18d03187a3f5c844908f02f24ef49458f31273a3f3c9118e011f1e31a445c881526c2417c9ca8b5b001e35848f28ddd2725415e40a905f27262d6a8ddc4dd20c13a6e7e08cff24514d7640a8573270237dc68c8b571ac234bc6e6922f1abd4de69398aff08c646827abcd7327022e1c7eb908917aa48bc850928f1abe49cc0c6901f090a4cf4761501f8ff62e1c80f5139a57a05e424f8c771e623a3c76893671ae635ec5c38be5174e2f446d58ff126e242849a091ad235e3b046c083ef180a3874216839f14fa440c761879f261237bc80c800b16ae0f547238b75192a44e49bb88cd239a413a805c7fb1ae62e1c3838bd52142407e85789571ab947966e58d2f0ed23fc476053359b964eb47f88ec0a5172b540bc8fdb195a3f0c6818c3d1fae42246278c4b27024ef49108f31273a3f3c747922326b23b447c78c691fee3ddc45c92bd202249cc761868527f2417c9ca82011fe239bc9848ec09fb7423c56a87fb1fb63f0c6818c3d1fae42246279381277a3cc49ce8fcf1d1e488c9a98ed11c02372c7c78bd51eee4a2c9ca8dd11bf628243578ca91d261f5473c8f2716ae247c93390230ed23b048f18ded223a49cc7b587411d3a34146a593351d853a766688e9ca23b2e0415d8bb2a5173f0c6818c3d1fae42249de8f311d1e3b447bb8bd527022e046258c4f273a4d647fb8fcf24463e3c6e581790ff62ecc9698ff1057613f476092731d8606349d64fdba11e1fec7e18d03187a3f5c8448c4f18964884798939d1f9e3a3c9ac93531da23fdc9298f76a36b302c85e533589fa4e22662cdf31989)) (q (ReplayFast.packedGroup 6 0x1da4760938909fa3a7c7bb5327857635726aac18d19524e941f08f36a5eb2f5409792f49da73f5c8448ed3189e355276acfd721123f6c798939b16d23b549a98ad5264e4ef4798935127024e6c95e92731896313c7ed93591a8a488c60b939521c2394a993d3271d853a6e6e88685195a22e482f939316b53b567eb90891e621fec9298f771d1e3b429cdd39b21fe3f5c8448c4b189e3e74726d3591fed45465c285d7263d4e6e9cd9151172e340c61e5151a7363f5c84493bc9fbf3f7c8a9915116ce36ac72651fd995a0a3c3578df523f94c7e98f8ff0a7374e6c8448fd71daa4e6c8448fd721163f6276acd031879421e0069086a0670a3c3428d21208a3b9a7a7c8b9195a3c4c6349089251a373c8049245210d41162eb8d6f170a2f449fa90a2990f481c89687de990b1d2c22b8ee91f1e34ec61e8c85190e4dd69ac8d44a6bb35bc5c2935ca7e70d8c8b08ff127e54fae6b78b85095a1adc9f58d6aa117307c60e8c192116335c67f93749b9314bc7db51679b4e2f648d6539ba736312c6278f9d26b235148b38f3126a237248b38f3124464e6c6258c4f1f3a4d646a28ed326a230f47e19381208a3d3c9ca4dc9a4e632b479892231da64d4461e8ec51f864e0499a8ec318d2205445c905f26c22dd49ca53358bae31a440a8b8511724f3c82f8e23001e358499a93f927294cd66fb8dcb1a5e38646628ec1266a27ac0b990ef21ce290c6cf8d83203939ee63488151bee39ec6fb8dcb18d220542b180e91172417c9468b5b001e08048698d611cde3dac6a58d071b9139ee73d91752066341c5ad800f21a6358490d8f6b11ca3c4c6e4504598d24d827a7cdcb18d220547628f311e9e38ac65b8df718d2205445c930320be3b040078ff11ac205cc90d93b11a4d3d3e7618b75195a20547a79174a4df372c5cf888f24dd2dd66d28dcb16b6003c8f08d61198a3b047f88fdd02e64ec46af810521013d3e6d288151d8a03a445c905f001e35846628ec11fba4202846c8b91d49420666b8d58982f31a49fc5167a442459c7698f311896313c7ce93591a8a4e049cd8fc3182e488c6349081196e488c6348d6f26a230f47628b8516d62da45e88dab21c249cc2eb933321ce45740b9883f1fe24cc49958ec11bde42b484685ab02163e7c9be88a31e9d42069fc9394982f3b0c4c592771d1e3b428bac8b920c143b60db8df12741438687086851b5631a46b78b85176a2ec49818ec11fe2290c4f5817321de439c80e83ef182643b28b3cd6f1da63cc49a88c3d1d8a312c6278f9d26b235149c08b8527363f0c9118c691ca649cc2eb90e70aba4c9c7618cb722ce35bc5c285d721ce20fc0b985ab17a236ac999932b1fe24cc46668ec1211a29fc4518def1e9e4df28b3d3f927293d3e6af81051b9e475c7378fed0b162bec3bd8f631e9e459c60b91749ca73cc49118d6f27022e146bd8e5318d24fe484093949ca73b0c6d88da7264e05b41b1855d1ad64ff41f79102a64f404474f8f76a7e735bc6bd8b6b06c615748b093fd27e64c9a840d0e10d0a31a46b793dd26063b02870cf771d1e3b42981ccb711724c0c984539ba73643849d49088a1c34ef49cd506d827641b27ddcd731af62e1c5cb8b0f1f761b447f453a99fae2e5c6818c3ca5bf175c96f915d00cd3ee609d8cd4973f06344728f92a51337d462c8e7927b1452e6f9914aa2af2f546b98d7b170e2f943838dab22ae36ac5b387f5251244647f85157a0a220f446391ad227344e498fd0e702e54e6e9cd90891fae43fc9cd90891fae1d2c22b8ee916d23bbc33d912526a64c7c3a584571dd234ec5ce90891fae3bbc33d8f431db23c0c8ab90db1b962da48928f8f240a3b445cf9381170a2f547dc82bb0bae4ea469090e112162c3c66d8f13240e28cc41e926715de38643b4915d1d5e360c6c5901c9f732e748448fd70e96115c7748eef0cf63d0c76c8f031a76455c86d8b69224a3e3c90292ed27023b9c7dc908108ae3ba47738bd51b9642247eb8fd9240a3b445cf8bed17ce19ec5c2934b1e8e394c09d818d1b9648147688c1f170a115c6fb93ad19560adc7578d9f14863fc44f5817321de4ec48048f6b123e0e647378faf1c4610145ba8e19203a360c9f590e69ca73e5c729904521123f5c7ec83ef19a23b52822d045087e44647f892651d5e387478f5081a102348298fd39b21123f5c6818c3ca1c3175c5f68be7170a43847898a10a7532f547eb8fd92666334476a5081831a2f9c5f58b851dd24204804800d1aee35ac3788e911c724ea278fcdf30ed23f02822c81d1812334476a5127970a45748528aef103a30248934e53970a4d2c7a3813b031a372c60f8be717d631b49a68e53210e40244ec830114ee409c82284cea10f2e146bb90a51ad61bc4843907aa7d70fbc8814e539fae3f6400683ef20123b5470992f89f732da48448fd70e96115c7748eef0cf644947c78ee71e8648149c092ed161e3ee469093b11dd23b9c8449009210306344ec93a89f732c3c87087f5223206345ea8dcb0cf648147688c1f17da2f9c5c28ff127623abc8048df30ed2276481c891f1dfe3ee47cb8da5235e449c7208c0907de20742c18e311ad13ee66e593aca2af35bc844874b08ae3ba4777867b1e862e7c9028c1f183a30645f68be7173a4e045c291571f721d2c22b9381170a4d2c7a38d6f1fae) (ReplayFast.packedGroup 6 0x3b147e19257195a145c79893511d8a2e9c9c0930f195a35cc9a881ad208a436c2b988151bee34647bd8f7500162d5c1ea8fa91ac2325488691751a5e26a46eb93b31d8245449bc530f9d86369498790db0ae6205485990a324e642dc8ba87c9001e4ddc6b08b9f22da45a292bce590d5e0a3c8fe8ec324ae35cc7eb9351170a2d9c5d38da714fa42cc9ae828f0d5e32b428b93511d8a42dc8ba87c9001e39b473c855f1d023ad48768ddf1bc207147608d5923e2157498a8fe91abe38ec823844b0a1a40d46489110a6bb4d747905257a1b649ac98892571d263b041f08e791b3a442400790b322ea42dc84082790726335c660535da6ba19d435b836327e147f60d691fca14736946b98be5170a35ec2eb90e7214645740b9855d0d324cac8d791ad095e08cc05990bf2356302c9fa8c1b19b142de0749080a16735cc5f28b851af60a4c55b90b3216e42c488d8bb924c246ca987cda51ae62f945c28d7b14fa4fcc7ef930f235242dc05986d1265e27ac0b993fd1eb541160d68cad1e2635cc5f2851725da3f5c9a88b8518ee41148698fd717ca35cc0d69045195a145c9a88ec5170a2e9c9be8d73170a03a473d8c0d21014df679085d7266645448ae8ec1181a10b41d38def26120f549be827924be33aa869d1750f922d6c100910b1cd6434c73793091f5e353c7608ddf1bc2454498f92731c4e00346af90471a0e465c225925f1e2a410a606c091156e42da73dcd73170a3f7c8ae80911cf541166d58cad1af61a1462a8f2126ba45447608def26122d5c64a93731afe411460690c4a6ab3b547988c7726ce3a3c7684e9f9d3e45f26b2cd6f214149967988ed518fe32049328ed51aca4d545ea8f3125da4d449c08b851f864ec45f28d731d1e455c2b9903b1d8612147dd934b264e3d7c93991391aaa39629d8ced51e6231dc9b38e8f1da149966a293591cbe3a7c8be4d558d5e355289ccb8517aa4144463883d1af6369489c92649f7735cc5c28b0f1f764ec48738d991b4a357c2eb8e591b9a49cc6938a090d5e32a465393a0a07715cc7478d7317aa4bb47eb9381170a37dc7b98d19035a39645ab8d61192a40ec0b98b0f1fe24d2c7608f5f074e4ecc6eb93ad1f824ea47908bad10323e0a81dcb852762439c6af85d71b9a349c81d51579e623a3c768917d1cbe35cc5f28bd526a24e045c28d7b16d231dc7ce90db22ae396496f9273260e3b0c6d38fbb20a228cc463931706c615745e68d6b021e3fa296fcb8525bd3e0e15d8b850bae44b43ef874922ba019c9a58f830b0630245ea8cdb1c2a108403c8df726a23b149768c8322a23b04352937d218e398c78d90991abe35846e6825d20753e768be93670e0e436a76aced521fe3f5c8448c4b189e3fdc7ce9358a64f2e1499353a9831a357415d8f20990b302485e538997a64e229e8ccb727a14be69ef81a7031a4be46f08f6a9dab1d2c22b8ee91dde19ec76a912516d232149d48f4f2736340c6fd8cb3102a1d2c22b8ee9187a34ec6348fc4a2573e546d491b31aa244aa9cdd3a916d23b543a584571dd23bbc33d9125190a3d3c9cd8cad117231f469d8d03187935265e88da5134e46a263ec8150cf605e463e8c691b9630f482f9205001e3d0c7688d611a4233147f88eae9e9f1d2c22b8ee91dde19ec76a912516d24d4c5ea92ed1e624e045c2939b09ca1fec7898f4f27023c4c3a584571dd23bbc33d8ed5224a2da49a993a9190a4bb4798939b031a35246fd8ca90d5e34b4793891f1ed649226a4cf1321122e140bc87fb0e96115c7748d49170a05e43fd874b08ae31f46e58c3d240a3d0c7688d211fe24d2c7578ed31e8d352669d8c3d1a923b447a18d211fe24d2c9248eaf1e8e37347694f4f9dce0aec2eb911d240e428461e8d7318fa34e47a18ed91e053b4e6f98769074e3f0290cceaf1da14ea676a92ed16d21d2c22b8ee91dde19ec8928c851fb24e6c9d48d03187a2fac5ce8be7183e481469d92190e96115c7748f3127024af47738c691c023bbc33d8f4320662e140bc8fc31e263b4c7cb8f4f1d362f4c6d38db102f2491c9248d8126821f6408293a29d373a6c6904ed39da23d0c9fc93031a423fc47574fcd980a2f5c7e653a9a5da3cc4844874b08ae3ba4777867b224a2da43fd935327523b4c9768f3121122da43a584571dd23bbc33d9125190a3f649c08b850ff63f0c63e8c3d173a307c90292191ade4af494c8ee720124d2c8508f4707de2f5433d8ad50ff64b8409d8d6f2142389c6e78ed11e863804620827b0d1e32ac7a68d211ba215ec3578cc71bea1f541f08ebb1e4e44149d284cf1c3247fc75791e31f12368484e8697209a41a47099027016a2c647ff52e19f2e1a2497093169da734e47a18ed9247a494c7814f4d995635bc8508e2717aa05e43fd8dab1fe24cbc6c091af1d5e20f45068e412612336c9be800b1c62112c7a64ed59fae42249c08f31277a4d449118c4b189e3f6c9ac8d451daa488476993351d8620546348ec51f8632b445c936120be2dd49ca50e9a1d218ea73dc3ef26f946de4d391b6a66b32dc99a8e7b24e53b4e7eb9089277a3f6c5b493531e62488c76a922126a2312c62793591a8a4e049cd87fb1f862f547698ec3182e49cc88e8f771d1e3b4260bcad502f21fec5ea8dcb182e2f545c2924f1fe24d2c70e8ec11e3e3d7a60bd39524ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x332e778916b199e3cd29d5cb871ae64a3a6f1cde31a5d3f0e85e82331fa94bce3108a611c924bcc966505598d60da4831530598d64f3275cce111d714bce9799005260a3942985cc6919664c2a8bccc4722f2397a624cd9d189145e68bc8b9126cd3c6e78d90549fb33adc83c4c1f91ca386c5738f2aa703180496a526599be499280fcbdf170a35cc242901ea72332c49c84bbd97be13f45de501fa03e42829c8cdf727222b9c793891f1ed54bb6635856320c94d8e6ce9362987b3a146614c8381d241826e1ce8f1cb13a7e74f90daa24b31a49b04fd3a61237bc7e950ff9ac2331276acc69102a4a329fccc6927f1499668092651daa422487f8fd69dab3b5463f8c8124ca3fdc9ac8f3127393df60c68b850ff648bc9a5934d20123d1c4ec83011ed604ec7be52659daa1d2c22b8ee91dde19ec93290891fae44945b48dc326a6320c61e8f43190231fc9ac8d45240a4bb49c08bd317a23e5c8fe8d20a7034e047898ed50e96115c7748eef0cf649948448fd7224a2da46e19353195a320c61e8f431db2320463f93591a8a481460f8b9725da3f647e48f8716722e9c63b8fc327564e047898ed50e96115c774926521123f5c6418c3d183e2fb45f38b851ade332c3a584571dd24e049328ed5190231fc777867b21123f5c89293591a8a320c61e8c1f1e8648145b48dc326a640cc7898cad093e4bb47ec8fc327d6348435791fd24be1d2c22b8ee91dde3b5493290891fae4bb46408c7f0cf644949ac8d4516d2370c9a98c83187a48147a193811f864fac69091fd1f2e369c6b78f13170a0644896874b08ae3ba47778ed524ca42247eb92ed190231fc33d912526b235145b48dc326a6320c61e92051e864e047e193eb1a4247f47cb81911b4e36c460f8d6f18323f646bd8b6b16ce2e9c00683ef211609ec56a8fab199a41a49b18b8b012627dc400918923d64302896d12d22ba35ac3ef88f10d6e481c96581cb1999497e92f80e922ea1f2400782011cda3b5c73c914f0abe48ec75a861119fe422c7aa8d352492324c225903c99973b9c2eb912d0fbe207460490c6a7574da42b98815275620547898cad0cf63d0c9028c1f17ce2fac8448fd71fb23ba46658f9717523484843912720122dec4ec8e97123e3ea48ba8e31240e13948455127902a3c4c656849f240a3b4460f8bed17ce42247eb8fd91b4a449c92289d91d2e4d5c48f8c9d1f52450c8ba80e9210233bc7ee8eaf073e0e9c34853ab9dce175c9d58d791aee499c8048d2127ea481c71884a522ea4204007825d1ac23a5a9d5d0891fae3f645c2928f21153d4e0d68f531bee4eaa5d4c8150ae632b424f86af1bf63e8c98883e1175222b4888525fa1123f5c8408fd8a7d7115c7748c1f0cf63d0c90290331ade3c4c6568bed17ce42247eb8fd9170a2e9c6d593eb24be36c489393f3248a4d5484080e9089645d40078f1126de422a92fcc1f27d636ac22b8ee90cf63d0c90290331ade32b424f8ed1172e42247eb8fd9174e3e5c0d6925f183e4fac6d58d6f1e2632b424f908922c202d48268e19190e38c431091751e8e1f2409d8e71274a2654678906e990f35bc5c28ee9190e36ac6b78c1f183a30645f38be921123f5c7ec8b851af62dac1f7908b02f213945308ff1235e4c6c7c59103218e2f2460282a123da406c05490c0a2c3307c7eb8fd9174e3604845525fa10203a48ba87c90402497c737917326123eac757877322c23fc29aacdab1ade2d9c0c88fdd1f5641a48d48b8b01664d544fb5161a2c2053a6e1cbd51daa49948448fd70e96115c7748eef0cf63f0c7e48f87167244946e14ccb9a322d5c6b08df70ae62e140c6933d1eea34bc8048e391af20034665530f91f240026e1cc8118fe4d646a2874b08ae3ba4777867b190642247eb8c3d1e863b6463b8b97240a4bb45d393811b864e04789874b08ae3ba4777867b190642247eb8c3d1e863b646408c7f26b235149028b97170a2e9c63b930f1e26307c77493331e263d0c76c8c77172e2f9c5f59089170a2e9c74892051da2307c8448fd71fb2422c6b78f1321123f5c7ec8b85174e428492483ef1e993a469b4818d1eea4cf474853339dce0aec2eb9333240e440c1c1530f9a423dcc9b48d6f261e320463f9359193635126e1cf971b863c4c60f8b97174e31dc774904526d244e42b9908917d6307c5f39087201236946d88f13093e3f5c7ec8b851dd206348a88b7b225242045cf891f14424ddc8458179268241c48d78bcf1c2629b48c24dc39a42370c8448fd71fb22e146d3868925c6422a6e1d369093e15cc3578a0919523cdc1f091111c523c4c5f68be921122e147748dc31e8e04ec77382bb0bae481c577915d1af2499a6e1c12f11ae4d2c6e190f90f1544e677382bb0bae481c9fad3f5070546167209184a25328ac2bf92071aba44a43ef515197d6307c5f39087201227640c68db11e262fb47eb8fd9170a449c71383ef22a24d2c89c8f470afe04ec7c99081123e2c6496e5151a2061e2a822cdb11ade1a2489c8fdf9fbe019a987cee70576175c6434e919c7240249228d771997332c74852579bba379c9045355a232459a932ced51e623a3c9328c8118fe3f6c9ac8d4526aa2f4c5e88ec323fa3962762c0e9173e358c8ba5355a4ca32b49c08ed51e624d547478ed122fa320463f8fdb26b2351428b92ed26a2) (ReplayFast.packedGroup 6 0x42fc84785ab1c4e3f5c5f28da11ade35ec5b38e2b0f161fd4587806721be3fa48a990691f5633348ad8e3901e6034c12291c71e722ff48b9916d1fc214b40e288c7066243e481050bfa69a414446b88c71e8e34a47138bfd22da42fc0e289bd22a6408471c8ccca393428487390a51ad616ac8478b0f107e159485a868f269a41446ae8ccd018a235c46390591e8e448c6008c031d9e3ce437c802523913e9e777867b1a723c0c7a18ed89adb2c4491b8f8f1eee3bbc768867b27024a2484153819dde19ec3178bd5270234e43838d6d1f4e38b48a98066a7033c0c7a18ed8a177470488fd1c722cb45941fb51c99f5633348b98e390c564082691d3d9080a3162944cf771da23d0c9448d20a1eb460c2f0501d9c563fe49a98bd5243e3ba45c88601028a40747fc935324ca494c3fd908f1eb2335c8b6501d962248dc7c781db24464d9c7778f971da219ec7a18d212512368445b8b3b203a12b435b90ef21ea440468f8fbd1a462b5c94d863f239140767e893e51b0640743b6911f2176206c08c50bb9f7a3fec02290bb27024a6c2348bc10c7e14cc10c8c3b23714a266558eaf1d620af4944521f9dd2487c77492211dd2497476890332106485c8535221a1b648848448eef1d3e19ec7cb929721ba3fe49a990eb21ba3fe491c90db22fa3b447748eef0cf649945c88dc71a7a47d45d888951f1e2df46ea817913d605cc88c908f21de1fd4347934d1af245aa6eacff11d623abc65593090016450c1d38dd518b63d5290fd21f1dd24f2472f931f1dd2397c9058e5f1dd249947ed917d1dde42247738ed10cf64a5c74a90eaa417482c9ce8b91242e392c4f5817322321fd451a8eef0cf63d0c76c924b18f631e47fb8f311dce2e645e88b73252e0cfc0ea81db220242147f28601253616e495c4e4b97322eac77e8e4aa63f420c768917ca43f436c9108ee71dde3a7c33d8f97252e43747fc9353243e43747fc923921b645f47688ee91dde19ec8448bd124ca2e4469e91f516fa4c7c0bc89eb02e6446484790ef0fea1a3c9698bb31f5a45ac5d88e311af14c7e5be8cab21123fc4757931f26121f0c9ef91e6a63f3d648478cd722d9487e7818f431db1479e64b90089d2b35bc6558dab17223a5463691e702f227ac0b99119211e43bc51a868f1f3e38e44518a7f201245ac6e78a7723aa478479687c3243e4c247678eaf0e561f1c2e88a43203a4c7c6c28bcb1a61479e6368d6f195636ac5e88bbf235e3fc48f3872b1d623abc7cf8def114629fc80492f719954f267fc935324722eec9e492fb1b562f449328d6f16fa4fbc7bb932f235e3b4441e8d8f19b642b4747915d1e62087477352fb96223e3c69c8eef0cf643aa9e4cff9177636ac93293c916fa363c92953c9828a18047fc8bd1162248dc7c78bab03aa076c91189eb22323cc488087f5146a3b9c94d85b91fa135e64478cab24ca34a46bc87c326123abc52193c91c4e07fc97d900ea793367c80e8d83214935e663693df23c240246bc93c89b8f2f445c881451e863b648bf91f516fa41443fd87f5161e423c88c8d8f1b0e362c8738d2917a22efc5fc8bfd239608cc7f04d8f8ff6423c5e88d2917de363a90bcb951736485c8fd50839d1e3bbc7cb50a7a14e397c774920b24ca2e648418179211e371a841cb1119562eac7f880691dfa420c6e09085001645fc9848fcb1db1429e93290a702f2423c6e350a79dd23bbc33d8e5f1b562f447f891af235a38748758e4124ca2efc6d58d6f23ce3ba4777867b19562e447cf8f431d623abc71c8ed92612492c0058eff23f2375462a90a69b8f3d6466b916ca14f317c797d02b13f240926eaccab26122d5c64a8c6d0f8637bc65e8fb51baa4e4a875cf031e863b62905cf031db23bbc90551e796d609ec25686b7107e423c6948bef17ee2fe48f38d6b178e43aa8ded16b19ae3cd287cce2b21ea43e48de8e310b463cbc7a350339dd249747689033211236ac70f8ff926a648e45dd90a71ff24d4c5dd90331dd24974768923921124994777867b27de371c7fc9353177636ac5e88e1f1fe246bc8d68e1d107a3f7c7208cab1ade2df471592530c023abc58780672612437c87391530016389c5fc8ccd22823bfc8e38e39022e332c4f68fce9fbf3f7c5068e41195635bc5be8ff924723d0c7588eaf21562e8c76c8def26123ef46b584ad1e06002c5ab8e6f269a389c5fc8d391dfe32546658f8f18da223c7d991d71c72375c8268e191f69371e7cb8e8ea14f2c4491b8f8f175607549118eef13d644647cb867b21de2e8c6558a350fea18bc30081db1dda41a47e890a71c62360c6b88e391c524024180901d1d623abc6f793d9225e3c446e39026a03b22dc80e53ef93d644643fa925317453f7e6b78b7d17a23f7c8284bbb97764fbc91b4fcf9f66371c814525d9b5638ac5e8926522fa3ddc72f8b9117364d4c9b386011f1e2c445be92d31ade49743fa806721be439c88c91531c4e46bc6668e4117f238e48e38117199627b47d983591cee223c4f68cf11a5540ce9328c4b189e4ef47988ec3206638ac6558fcf1b562f4492f939d24463ddc9a993591f1e3fdc5be92d31ade49743fa806727ba437c873911922a63b0471391af199a4c247208bf91c72002c8e38eff022e3ecc4f68ccaa4bf3f3c9ce8f770c024d4a9f5c2430cf63d0a819ce8f1da1)) (q (ReplayFast.packedGroup 6 0x3d8a5f7cbef25253a167d693529d6b3a1475a4be797ce2fb42c14d039a064a7e60c8c1d253d4236342908c97d32fa45f38f8a9aeb216c6ba8f509c6b3fc4757518f96fa463a9ffc51727fd482640a92089fa732ac1588fd29d8b20547624f5399563d4a986ce3f26194556494895722a9401e70d8e35200d3f161478cad1f893fae70b8e431fd5495e40a8c9f24ad49465be9250a68f36dc0f09346a6c72f4c9b1533b9bf632cc99d4efd9dfa4e3a5d0cba1188e3a0a8f6cc1323d947be5c691ee98eb31d466e8e32a3c731cc8f14beb97d630445c75173a2e6357a733ccad1ccd4b8e5e992e2a6832f449a04f239c3e3c8a912c41524494b6e5ef92daa3b7372c8ed528d98d24a327d2ccb31f4949ee656927aa50732ac941530b86d24c2a9c0ce0f27013b566e58ed4a4df31b49374e65996639929d9cdf327654d5e28b9356a79f32dc9e753cd98d64f32990cbd726413eb65ea8fac9d1b32d47464bbb972a2eea8bbccb71fd94ade5f192b6a16b1a2485a53439aea4d0a9e8c37d27a1331e6548cc6a6972e049a552f597024bd2991ccb526454aae24292aa9d3332a474c4e8199663a02624cbd318914b6665892d898b332c462c4d6596fa3592984ccab261147d68bb91f4a49f2f6492752039962480a8bcd179247d45de8bb8b6ea46f3fe491b4f8f9ff23e3a7dec819215d4cfe99f9038a54f4a9c72f4d1f98e231cc7da5293a4ca334466b9292a203448c66b8f34a1fb3fa49b38f431a413fa65c88f431a423dda8adc4572011499666e9264a7ab1844796506996ae32648094f599b5206fc72e509f93621cd484f5177a1ba2e4c5cc917b18ee45da943cca91be24a1a93dcc6b24f54a0e0d68c6b0e3a4f3a9b4cda923553cb65738f2c990b35f46424e4f8366344a9b6c17526d9423e604908e96ef47046904d039a062ddc66b8f349f7f3efc7274f879f0e4da2779cd030e963bcc941916a9e0b3c147ac50959a064252644cd03191145de7df9176a12f340c84b50d79a06435a891cd0316ed45ee7c3917a9a9b35347ac528f970a4a3a8e0cda517b246ba952cf591a9a4b3478292a51a294cb66d6932ca6732d6499c50b596fa369c87851838df2460a7e4cf271f9143de6fe8e0f21ed35ae6d38d3ca56f2df41d18d5ca61f33dc98752eb98064baa994cdaf141a4ca29c3c2b1234d423e6db833707de477a9e2cbf917fa4f129fbcbd127ed43d687a90129c6f230435e8fa0971734447fb53c597a2361a694cd6f2141361e6bd8179235e472c6c68d870466477c5bc90bc999336fc6008961214b04f48ef4c5587de35dc2a48dbf1ea1399e34288b9204a399c7524f2d9bf6466a962cd77001a4b12899d2bd1dcd4b166dc8997258944be6008bd712de05e42978fe7058a472a9ecc6b508a23f9a671d06318a6351a7f7cfef19c6404a8aec7c702f22f4439591af1b1a362c856d1df1796428291cc1e126893eae65b881520c14e062dd8dff20254f960c892caa32b32b414786af1d692dc640a9174a46730046db92329f9b26bc7e64c519bf21dec7f64fc98fa6404a93cccab24f14d4e7fc93529d47397c8418ed122f93f1e7bb917d190231fc72f8b6f1f8e3a8c8fe8d4497372e6c5c88b9922fa4d9c72f8fc727f23e3a8b6cc6b18d245bc911d3bd1e62488a7acc44319ae3374932916d1eb13e1e59c8fbf91763b647df8fc91f0d4d46628935096df2dbc5b58b1116e2465280ed21f1dd23fe49a9901d27ca4e049f2901d243e3ba47bb8ed121063ba47fc93531f563ddc7fc9239174a31b46558cbd1dd23bbc33d8ed116fa35bc8568e8f1e8645747988d2121123b9c6e88df507b240246e78a7727be474c3e18faf0b5e33b48a44fab9f5632ac7748eef0cf63ddc7688b7d1ade49947ac8e8f1e863abc7588f311db234846f782bd27b242247738f03225e39e464a91331e5a34e4901928718aa3ed48278dd91bae338c852870719922df45b38bd51eb2389c3e383d9201234a49e28d5d100224a42088fd1171645b46658e37211e4adc9c350a5a142423c8b65381962248dc7c793811eee3bbc768867b21063ddc7688f43225e3482873cc4b189e39327d5cda11dde19ec7bb8ed116fa35bc6bd8bd51d1e3d0c7988ed91dce3c0c69c8be50e0e33246668a7f11463eac87390a51ad62c3c1fb90b520a247044638c2f22453eae6b78da10e0e33246668a7f1f5641a45f28b7d17aa4f543fa8b0f00ce456c7f450ef985e4642694c7fb211e34a29eacb7d1ade4f529f2d01d1ff24d4c5ea921f1dd22e44300814527ca3fe49a992530ff6423c9328f5919ae45b29f2cb11246e3e3c0ed922326ce3bbc7cb8f311da219ec7738f431a4244bc45b8b3b27ca12b435b90ef21fa440468f8fbd13f615c461c93bb23714f969f28fd11b0649f43b68fbd1ff616e494d512f9bea32ac7578eb1057a4f648978e791b8940767fc9353243e3ba480e8d6d203a487c7748f771da2420c7748eef0cf63ddc7fc935316fa35bc6bd8e2b17aa49949448ee91dde19ec7bb8c6d1ff23e3c6558cbd1e8634846e88f57198d4a269448da11f4e2f949de87071e8642246908fd7239237d465584cf1e223aec69151c9a3921c1c5f28da116fa35bc6bd8e2b17aa42fc3fd827b215e41446ae8ccd018a231c4b490bd185e2ff485d50bf8e0e2f946d08b7d1ade35ec5ea8f59211e) (ReplayFast.packedGroup 6 0x337c8be8e5f193e2e145f690eb135e456c6b990af12ae4282875ccdf1c8245f472f8bed17a6481456a929d21d6337c8be8e5f193e2e145f68bd317224a8c6b98f77215e38ec67793131a0233b47369036a1d74d9c6b38f8f2176269c95080c121b646a46e588151b3236a49528e191a5e247c7d48e02a2b7337c5e9917d1cbe48145f68ad526ce359c7c790bb134e4a8406090db2352372c40a8d991b524a9470c8d2f123e3ea470151c39cae3c12952cc3721723d6c18482a119b140de66b9226a25733f472b4e6d95aa09ec7368919142a44aa736c86d1976397c7e4907906923adc7368661206d4c4e7828cff1cad4a765f6896f253940de5b890372626436a94fccf70eae40026a6d29f1a99340e6818d4c97df2fbc95252f39a9a02540cd92f2a25744ac6a652cf9a9a2fbc967535f9a9a2fbc9af526197de49826c0cbef1b01483e5f7920e9f2b3e546a64bc397863532972cbef25c94b369668d4c9caf2fbc72b4f419e823532728ce511a99431e5f790c6a2bf2fbc8af4bf197de2fc2881cbef220530865f78c20a1972fbc8654f6997de3da28f7cbef23dd43265f790c8a19b2fbc8664f5b97de3d6a908d2111a9934565f78d14a427484c6a652bf81224afa8b2cdef270d36d66d48bdf23654ab66da92aca38b25a420880c5238a45948e14fe19a9a484c66b8f352245310e5f687fb1622310c8be8f771cbe3f8486d509b9ba232c484d53cd8d0a32dc9e64f1b9de63c6c8ad50a78ac63e6a819cbed170a34a49e292929a9b2fbc6a6525d99ae489a910cef31ecd3d8e5f78f62987706346624b9b9172417a7e3cb9b1f8d49365ea924c978329dc8e953759896313c7ed93749e533ca47455397a72e44947939094976b2ed48d950f99bfe05748094bb5976a46aa810cfe51a892ede5db8ed09fc3494c9a94f399c22471e3259012a2a745f472f8dd39f1e374a9c3ccab270d39861588e6099cf339c6729110a1bf2e0415d8f989a372e0444a8d1aa1e720546e58c69196e3fb40058b571f523584879905ea1772fb456a9010a17f2fb40bc8bd123594b5e7688bed02f24b5a691ceef22fa19ec76892d79e864b5a8fbcbed02f22f446d691ac9e572fb456a8bd31b4e29f48578c292365382e6b780d301222e0c8575381a7021d040ae8e0a992f320463f8dc098cf319c63190d8a12b30fc620909496cf2d9c8be8e5f193d2e2e5888c8118fe2e2a94ac6bd0f464a546a68cff1a02340a75acf4317da05e47688d2127ee3aba9c4cbed15aa4e22745cc41187e486c7c993670ae6317469090d70faa3a2a7c2cd9d04523e12992cc6d111e4c928e4cc43162245f463b8f77240a2df43fd912308ae47248b58bd524a64dc45d990db1d6a3b0c7988f371b853ad66e58ee916222df477382bb22de325c75a4f379bee32ac6e58c791c0237443578a091e6e4eb479591f70faa0f8479391e906aa002c6f68fed1a0a3a72795ce1b1e553ad64478c6d1dd23bbc62191e123a6069c75a9089201209749e38dfb1bee3e5c6e151c998862c4463b8f7716fa1fec7d64eb59d863cc49d38dc299473c9c00591a69ccf0cd4733528d996e1a146e788b925192ede7988e8e9a2f345c5db8f8aa0ef32dc7f65075a0ea328c83b4cb5996a2b3c2bd8eb52001380e6568e029dc33b840034fd78f92003c7b68d612371380e40a88b918d2417a74ccdfd1d3149966fc9278a61b23e498653d997ae4f628b6cdcb2445337666e916ca03b337480e521799ba485a911ccdd2445332e6659264a37b46f49324ea399ba3a8a841ccdd2105487e66e921e9fb733747ed4f7399ba3dca9deccdd27793dfe66e8f7ea50b337494251f999ba47e2778cef124c944ee66e913aa2d745ac9324eef99ba3bba848ccdd21213b3e76792649b8333746e050d599ba4352798ccdd1e613b0e66e8ec299f733ec7014fa79ef626a47ba52899d1e3b446b34d6d917245bc77386851fd5419e6e78105251937ae8f18deca6170a3c9854ed59cbe4d4c45c8e5f21b63b549a953259b964c9479b52639952282493152699be649a2612cc6b26c141566358cad093e0da482a8b5b1cee33c44e54fa18d0a4c1284fd09f1f42309480b85391bd6384469790669b8b21b48ba5269874e0e7c2b98cad18d62054934927a9ff732b46359356a3730e7c6628dd72765311e62391b8a4d348243e48dd724d146e66d291ae973f15cc5cf4dd39f9245e2755cdd31d554f86450840527c241ca8c1ccf91c1e460a7bcccab05be49e47bc90729d571f0c7558c7398de31cc6f653bba27e33c41284c3999ba4a143e18d18a60b32b4982523f890a3a0a5cacbd3188e49326afcc811a223512608c30d2541470662391c09c9b15cc7a95235918e455485e52a39ae60a4c95151f5a2fe437486d91f51c9a48d25c7cd3d21ba3e3a72dccdd2105313666e92850d0a145c8328ca122e9489e9139264a52b4a549324fbf99ba3bba953d353254e3efc6218c4d1a22396a719cc7f18f23b6e76d92a6971b06c4678906e9ec73d8c6a64c1398363c125bbcc47121e2dda741d1fb1f1e34e47818fc9990231fc9ba4c1b9836305467f8e56a4db2c448fd8e4d1f1e49b27f4cba51fd24a9c91e935306aa3f2499d53c799ba372c8fc93c72435311e0bc8beca71f43749a94c9f962239347c791789c9b320463f8e4c97db2fbc6a68cff1a02))) (q (q (ReplayFast.packedGroup 6 0x42a69d58beca25744ac72a4c21984242a2816cbe5273d3b6e66f8edaa33f337c63d8c7921a92f9e8908be6a057353409e92ce9feb23047fa50a597da30043e390a49d7b337c5f6939d1d3e35949a94f2398d622e41b48ea498eb0f8c5f652cd92de2fb27c8ca6117d9441617b8beca24313945f64ef981de2fb2645cad517d93d8e3ae8beca0bb05e45f6527984f62fb2638c7fb17d931be6378c71207143ae9fc8bb6a11b158c84651e999be45f48a98e5f19c64d4a95dcf4b1a954236635908ca293337c8fc800b2611454e66f9152a76f337c72086af16222dac6588df518ee2e947008dd119e633b467f8d0117da340c3fd84571dd23bbc33d92971e863b649db800b1e4e45249cc9203274231b46218ed11d1e3cc4773916f257a487493a8bd522394ede5888d0119fe340c22b8ee917da0f8c5db8f951b9e1abc6588df51c0237449db8a0927324e9c7f687d51e4e4c249c88e491bd6247c6cd921b1c72412c6c58da31d823cc477392bb22dd4ede5888d0119fe340c22b8ee917da2edc7ca8dcf0d5e32c46fa8c771c02374498493b718863b447478f3122de47a43ea8deb1b3643ac94951e99a0233fc68184571dd232c46fa93a11dce2fb49a39292a76f33b46798dcf1c0231b453b93b6976f1abc6588df51c0237445db8cdf0d5e2c445b58cb11bea31dc5d28c791ba23b5c8f48b11196237d463b8e011ba21f54793800b24f241747b1939318da322c9848ef91bd628247088c431da23a3c798912124913be675d83eb1e4e002c48f87d5219e443477c910b220a391c3578cb11bea31dc7008dd118a23fb47d78f9126124b348f18cd119de33c466b939318da322c6f685071c22159c23288fd18ea38148118f231d7a40ac8cf902d1df2442462f902f198140b68168f89222147a69cc920324824e846298bed165233cc6768cff1a023d541588c4323d23b447478f312112340c22b8ee91dde3b9c33d92971d623d0c76c90071c024e4c6368c8b249238446f550078f86401c7008e111b9e42748a2914918da32347048fed0eb63aca803d00926fe4d4c93a91fb1b42401a5dbc3e107aa0dcc213939924824e8493c8bed165233cc6768bb71d9638446e78c6d191a38247f6875b20812ede5888c771c0233cc6768cff1d96340c636845724922edc62151219a06115a82ecf2700161a4c97352798e1a49e2815d10d1ce22e345b68aa51d413c8e1f584cf1e4640ac09d905ca02b36bc049810b2029325e66f8c97001639d2912d1fd1f914f067938c58a32730bc8c9515597ca2f543fd8d5d20a242bc46390bd22aa4f0298eccdf0c021c1c6b34f8597be3e129bfcd7716fa4dfa937c18d18da372c5ff926f111e4c749124dd399be45f472f8dd31d9337dc90d8f930ae645e291fcdf720ed393e5f18c051c9d3fde4b787fb07462f12987ccaf261d475663691d4a6eb337c9ba4b8b99be2c449a98b8b1c664a9c6888c7b1fed36d666f8da917be36d45da923ea587370463790229b83337c7d48dc119cf318c632905ea3b73abc84184852711451e63b92d7226b337c6bd8bed0ff64d9c8be8be51706397c9a98f9d17aa42f446390509ea741cc78250059dde19ec96b4fab99be30e45f68a61093e34640058fa91ef62d5c6b08e971f5626a47188e391c2e2c445b58b691c7a2e9c70d8e251de6401466f8c391a322d5c6b08e971fc21d047bd849f00163ea47d589a91de620549418bed14c232ac82f8ca51c6238e42b98f531c2e326489a91471e960f545d38df71c36389472491db19ce2e5c60c8c1d2586353421d8aaf0a7e3b248908e432035339e72481ad2246127c6735005a00a2fa47c590e90875339e79a8d0303ae188c673909e9f1740145d68f8a9aeb42247749009248a45bc6dc8d749cdb002c9734e2f99fe3404728ce551ca13d6e7898b8517da139485c8c3718124a4a61bcc37090d2dbe60289af090d42e61f79292986f194c40e4c9f99be45f472f8c9f170a2fb461b90b9134e359c6b986d1215d42e666f8c37271245f472f8c9f170a2fb45e98ad523624c5c8d48c2921b636646c58da5215e4d9c6b38f8f018220546e58c771c0632b49cb800f1cb235846978cc51c322b7c75790b90cf602247778ffd1dd143ae1f79344986f337c8be8e5f17da2b5461b8cdf21d64e248be8e5f193e35ec5f68db117a62dbc9028ad517224a8c6b992c91eee3d6c66f917d1cbe3f2471792051b3236a46d28da71cda436a7add1b31aa243347ad90c9219647b415090c119b236dc5f84cd999b241244d78bf7253930de9b38d671f1e42ec95090db186e372c6348e3b23a63ea47014c37986e22a48ad4c3799be2fb456a8bd31ace269c8d48d9926ce45f485d90db1cbe3e3c40a8dcb193e481461b8e191a5e247c7d48e02986f2fb456a8bd3134e46a46d48d99102a03049508b8509ca30dc85c92a52422022460289af1e26380c243800f001a358490d835502ba016c77991729cdb205428b8cad1cda20542b98f009cdb45d482f8c9d1cda247c79391432676396488084571dd23bbc33d8eaf074e0e7c7aa4e6d995a20542b985171d2e34bc6eb8dcd1cda15cc1d3839f2372452c1659115192a450c59a90990d2226a468788c9234139b67608f312112402422b8ef306aa3f82780c00f1fae358473c8d2f2676373472c8f011d5e4c4e777867aa1d7) (ReplayFast.packedGroup 6 0x407c5f64d1b98e2346a844d0892779483e90788a91e09480e6fd8a09034e1f546978c5d240532e665c8cf720024aec1a4539f97da2e141f790a11ae64e7a7edd2cd1c9234dc96a53bd9916337c9de8e231fb63b0c9ba8f31265e22e46568bd3080a46a49b28c9d1b860a3c6478cdf1e6232746e193bd1fb64dd41cf8df1244631a47e24c8f9d82323c6349360991f488c5d38c8f18460f8473c91092222003c8308cd7244e03a413c918d19820e4c9884c23a73249dc7478ed0993b322c66f93bd1c463f6c76193751e624cbc5e991a9193a41747f84c9d9d820e7c91190ff1d3e42ec93b8e8f1da14ef67ed8ec326ea3cc499793bd193a308c9b08dc3148642fa9b0ccdf27124d8474f90bb24ee3a3c7684c2398463cc47608fdb1d864dd499793bd193a4d44930915f2022337c45c8cad236e4a2453e8e9f102a3f5c82f526199162f4c99791b324c246a28afcbd326ca0a4c944532f9b3a4cbc76053bd9e623b0c9de918d277a3f6c7989375195a457c2b993971e42370a8afd15f1fb64dd479893bd117232b46928c132732498c1f08ce9277d304e7908dc29a4b3494609916b1fb632b49ba8ec522be3cc49de88b9235a370c9cc93972622498c1f083931dae44248898cc100661a428c6ccdf27123a7c85d92771d1e3b428d6d05d1d862f4c52191aca2bf417476193751e6238743578dc317b246b26f1cddb1bc5304e9ba8c13163a3cd2609cc8b20ba4ef47618c491e62304c7ed937511723b0c656915f19164dd47ed88b91d8632b47ac8b9d24760f8476b8f54a2bf38bc0108b9d24760f8476b8f5498273fc46e14f21a0ba3fc29decc231e6234949ba8ec326a2404466f8c8b20ba2f4c76080b3134e46dc7478ed124c246cc93b926b249e370a96acd0125a940466458cdf1d863cc476093751fb63a3c76890111916337c8908c231e623a3c7688ec317a646a48d58ec11fb64dd445c8db1195a4d445c893bd1ae62e0c5d69277102a49a47eb926b20c2370c7188f2117da36c461393409e4343244998f2109ba304a790cd0308ae3ba47908bed22ba2fb46d890a12682457c85c918c9e433c848b890b91eb6121c7a38c0904f2332a808cd6726ce404474f90ff902a380c6e590ff001d2fee5f6905d17f62fdc7e150c9a0ba2fb46bd90c9219647bc86093871faa2fc41198bfb21794e1e5fb8bf0a4c32fb409a8bd31af636c49448b83217a35cc0938c27219647bc8608bfb22bd34966458bed18463cc49ba8d7b1d8636c47ed935117a64d8c760932f26ca049c09a92891ae62e0c95182931a4a42f485791b3185e4984865918b23de2fec860532f99be32b46d38da51d3e370c9359396a6cb322c9b24ec3a0ba3b0c7ed93751e624cbc8fe8dc3270e3cc49978fdb26ea47f46e193eb0016450c0d688b9195a0e9c7da8c9d19de1a427daccdf17da308c9ba83a7265e10b46f781ad1e623f6c8fe8dc327d62d5c64a8fb51bae2e9c65692091d3e3a3c7688d6722da337c5f6939d21ce3cc45c18f3719be002c7d48cab273a312c62793591a8a20545b88fa727793cde74f8d29278a4a4a8b6cd81012246f29c3cff11d8147de40a93ce9c2b40ac949532fa0ba337c7ed937511723cc4656922318d24fe46e1932f00163ea48a1905f18ae3fc476082b11ea94cbe82e93f91b864c247f88ec0a7d741749848ff11d814b567828c131caa3da27edcf311fb64b546e14fdb99be31c482e8bed18463f6c9a98bd527d62df47989375265e3fc46ae90511d82385441e88c71be60e9c8d691f72396493c6c48ec3169a32ac1588bef270e002c8a18f54a5ab337c6388bed18463f6c9a98bd527d62df49ba8d7b265e32a49cc8f2700164b5466f93eb1e624dd4997916d1d824e247618f731e6e488a96ad2d517ca4ef46b98c51246a346482890a11de23b0c51988c71c4e331485e8bcf21ed4b5666f8c7118463f6c9a993eb16fa3cc47478ed125aa359a944ccdf134e4a22662cc8b235236a45ce516d99be4dd499793991e4e247c504926b22da33129f5ccdf1fb63cc49ba93eb265e447c7618cbd195637dc8f1905d19be3f6c99793751e62447c7618ff11d820e9c984800b19560ac48a18b571ac232549d98dd7198a314c7aa51e39b8637449cc86af14123dcc3ea83e11e4e3aec8ff93bd244639c4886800b06a20fac1a491e31e524e9c6e58f37176e40fc7d78fed1bda33c493388a10a0e34145548c5f1a863a747508ced276e330c9c88cd51df5447e66f9353090a13f46b38e8f1da131466388bed17aa2df46bd8be51ae642848288bfd118e42f2997d3751e623a3c7688c4319be31c46458c231e623a7c7ed93531d1e3b4498e917d1d7a389c9ba932f1b862df463b8d39246a44d45ea8bcf17fa414451993171d86463c5ce81ad093e1abc65490f71de2314400591431ea9463e93c8bed17aa402c6b78b7d1af636bc8c78ccd062e447c8aa4c23a73a439a997d05d18e2337c7ed8f3126a63a7c5be8bdb265e3a3c768931d107a41429ceccdf1e624e7291acc7117da35cc5c190a11af62f9440c90af17aa357491a9050973b2e746118d011f292e7667f8f40a0073be42eb9002972f337c5cb8b9d23f5340e67f8d011a053ca65048dfb1e524bba994d2791ade4ca27decbed16fa2adc6b98fbc978331c45f181b31765373e6368dcf178144ce5f6913322dd)) (q (ReplayFast.packedGroup 6 0x32064d7929c9e93420c72c4e89a46e4b526d4cf7717d6436c6d48e592176420a6d4d1791dde36a46348beb21b63ddc85d8f9724fa3b047448e411e92454c5888dab217e38746b78f9f1902454c45c8cad1c5638e49028563211a4ba47338b5b001e3cd478891231f663b8c1809008990345bc5c28d2907de4a4a7a4d15316223b0c8ae92929d1342ec7cb8e891b8536a6621915299fb2fac72f935322a62c44777867b18ee15cc216936721b6402c5dd91db1cb13a266d593b89e8b3d1467e8e88a57736b46d492baa02f24ac2f09013202e229c7a453c798de4f1c86b4e819d02320463f90209d034a9c63d8c7920413bb63178eeca44b310461f8df5244a4fe47408f17212d3aae7078eaaa20b454c5888ea72152359a9c0cd6f1b5e122c7cf51e997d6397c9a98c6b23d1460633d8f431db12e566d28b94a4ff2df46bd81b3180a49fa67ac0070472383c2dd8cf5270246027cecb7d141a35729a2c3ef26894a4644a92909a2f2e945c88ee916223bbc5be857b0d5e32a45ea8e1721063e5c7688f77093e345c74f8ebd226a3e747138bfd20a24d348c788d71e8e04ec88283e11d7644442678e19204e38e47e85105a74237f45ce4d17893e2c442bd8dfb273215cc1f08f27246a2f0448f8f61244d464e6b990a117ca2f546bd8ec321061f1c8be848522aa42bc82892b707ee231c8c990bc977b4d4c85d91faa4eb2c448bf8a0916d642846c58d6f1ae649d45de921c9aeb3d2c96c502d9b623e5c8164bc18af64dda8fad1f5254e2f8c5c081b317823574383926ca46f086c4998e2ea2672f4c64593531aca44cc6c58d73176a4872645d17f21ba42ec9658a7d23f544ce5be90a096f330045eb8d7b246626fc5bc8fe7066242f29ded133277949e62bd8f27123e37ec90d5015a4f240528aad15517d93e166458f84a2fb4dfc5f64e4fa59a393a996d05d26593fde7fb8bec9b6b322c6da4b67a77a2fb466f8dcd16ce45f472f9237240a0bdc6ba910108ad2dbe8908b6ea5634b349584f919f22345a844d089220a3c6a705ce0b17d92ed66458bb4a49b41749264c7198e23cf29b4cc8b26d140268449009022e24bc9105009a012115c7fe8b211de54f1e66f93c6a1bf31c486f51afa0ba46ba956d2ad17d94afe95f8beca58f31c496353b9a0ba4ee29ecd2cd27b143f666f90fc9893322c6244e3399be38ca626ccdf189930e666f8c389c6b417471a4f679ece422264eccdf278d3a166388e84a5d74bac5f64e8399be3a0a6b3ccdf1acd49b666f926c9eb3322c7ac4c1199163042951d2a317d932166428bec9adb35b49de51f599be47d2694cd2917d94b1688292c4a2bb45745f65345a68a2fb2847d08f17d94ce699c8beca68f4d1c5f65233a4662fb2664ccc917d9337666f8cdca7574eac5f64fc799be3f1a80eccdf20394f169e28beca52f337c94b5239a4722fb25decc8b18e22ef280fd01f17d94ade63892b6a16b42d45f64e9f99be3a7a9fbd05d27ed2f1663892cd17893f369668fcca6c7322c9b153af99be4eba9a1d34317d9459e82e91669fe341747f84c2da4f230b27ceccdf1f393b8e77193bca51f4a3c5f64e2da4f238b27c6ccdf1f193d966458f64a6e331c49b8525398e2494a88ecc7122394d3e638934ea69731c49a5534da11231c49a64d819b022fb291eccdf247935966b28beca70b4e145f6500ba0162fb27bed0891efa2fb28fdccdf23f54bd663892f49a93322c6a452e3a5c62fb2878d0f117d92eae82e8baaa4fb41747f8531799164c5a7b1cf6324f94dbe9b78beca66341749984d899b122fb29a0d34117d94b6e96d8beca57b4af45f6532fa59a4c82938cc7124e14bc69788beca50b337c9424ec7a59a3b1a93fd27f17d94a6e638929aa543322c950529198e24a42955d2ab17d94b269648beca5834b049de51f999be47e2965cc8b2595493e82e924e9e6341747f8513b99be44ea850d0a117d948be9178beca46348c45f651dfa3be2fb2857d0af17d94dd680490889cbb322c72e4d51991635428b7d16f27793dde66f8f76a123337c8484f479e8e4222761cee72779435666f90d49e07337c7814beb99be45f28bfccdf22fd403666f924aa43b337c90e5259a4f249627cfd2791f3d48b6890922ca18343045f64ead9d5a2fb285ed0bd17d9491692293bca4934ef49248bec9f3331c47cc4fad98e23eb25d9cc7117653ec69668fb0a39741748e551b3991646ca8d8cc8b236141466389050a09741748d7504da4f2413263acc75209546ae64591aaa353322c8d44d1d98ea34727a8d1051ea13f4693c8fd0999b49e46664d3f98ea34fa77ccef9201934de9668d369a274b346894edd9f223b726aecc711ab9456689084869fcf4b347f34eed98e23bb266dcc7119b53a9e6388ea6975f322c5f68baf175a46c48d981351b113c269668c8b17da2f4c6d88d7d1fce06f419891ab217a36345bc91dea7cb322c90793e497432e5c5d04c37a59a2f5c22889331fcd3e1e5f68ba718ee2c440c690a11ade35cc7c34d3397da4ef47798ccb173a115c9a38d32a2f735bc6b9917aa12715cc5049092a0f70a3c8ba50ad97da36dc6b787c7119e42b26c3cbed18022f5c2978d869b2336346c88bfa98ab44148908d77170a2da46df8b591812152462a881d20f630dc5188f0922b22faa8c1c7a323054aee7cb8dc298bb) (ReplayFast.packedGroup 6 0x358c86d8fa11b523f5c93e910b0ac6454c3428517162231dc9b38d7317062fac8508e2725da003c6b08f111d2e3ecc81390db19ca4afc9134fa19f423f8c5f590db22a62c4463b93671ae62e0c5d38bd324ee369c7958d511c5d3f8e7cb8dc31fc634a26b1c6850a2e3a5c6b192eca4fb2fac72f915326a63d2486d818d24fa442c6d48c7726ce454c5888beb1cbe4d4c91a8ef308ae3f5c5c1934d22a62c446d48c7726ce2fac72f935319fa442c6b98b83214248d47139227066a01cc81384cf093e445a93ecbeb1cbe4d4c8859153162236a463b93671ae62e0c777867b23b639648509235278a332a7a4cfd71b5231dc9b3915316224e147a4510b9fae454c5888da918ee4d9c6b98b832216127c93e930513da2e7c48f913f228633841cf83a7214233c47138ced1eaa32844e54ce197d6397c6d4927d22a63f5c98288e51ff64d4c6708b9f123e3bfc0c689ed162231dc9b38d7317063bbc33d91db1cb23fc49b78ec11b4a3e5a982cda924fa454c2b9910b1fae2c4463b936717063bbc816867b17d6397c76193051f2e431c72c8c2b1dde36a463b902d22a62c449b38b8322163b0c7eb927d260a3e5c8638e5917d6397c934919326a530ae8ed935318d60da4656881524ae47a45ad800f1ac2378c9c950c797a6454c588915d188e493c6d284af01664d04881918b184e46aa982d1531622370c8ae9292a4fb442c8a98b111b5231dc9b38d7317063bbc8168d7b16d62fac86d927d17d6397c88590db1e924d4c7eb91530d0a4c145f58e5f2216436c7a4935322a62c446d48c7726ce2e0c694915316223f5c4f68beb21b6442c6d48c7726ce2e0c777902d1fc6396477b9082a4fb3b0c85087c717763e5c6e18dab24fa4cc49a090c7220647b48c58c2b21812eee5f590db18ee4d9c5d39153162230b45e99277083a4c5a7a4cda918ee4d9c5f58e5f22a62c4485a8bbb1e913f8e6358e2716b639dc6d59341179e33c44e5510ba2a62c446d48c7726ce2e0c5f5910b22a62c446d48c7726ce35cc7778fe31f2e370c9478ec31fae40cc5c18beb1cbe06344728b9f123e069c7d48eff21a239ac6268edf26a6338491790a126de4dd471392bb08ae40a494a8fe0a217436c69483ef25253f8e6d48c7726ce3f5c819915316222fac72f901f26a63f8c9d58ec29fc731ac8a9851718ee4d9c5d392050d0a4bb47f187c916b6003c8858e6b1ac23b7c5cf927725924dd48808456a03f454c5888da918ee407c9b35033a2a62c444f690a91d853f5e8a98b111b5231dc9b3916f1fae4eac7614fd7a2a62fac6d4916f16223f5c86d90331cb2420c77bcbeb21b6454c5888c7726ce35cc5c18ba71b4e49dc5e98f2b1aa238ba7ebd153031a36a42b9849f1fae2e7c51093771dee03a458c8f3526953bde6d48fd722a62e7c48f8cf1031a15cc24f8a2126ee3bdc7d481a7189a41b479a934b97d6397c9a9916f240a448c22b934b1e8d41b60a5906c9faf454c0c6916f1b5231dc777902d17d6397c7eb916f1dde36a463b936722a62c449cf901f1f2d4e7e8a98b1126ce3ef49cf8cca9faf4d4c6568fd7195a454c0c68573093e31dc9b38b1125463bcc8b5845721fe31dc9b391531622118c7a38c9f175a3d6a87fd1750f924ddc79a4fd79f2e370c7eb920522a62c4463b936717062f448de90ff2246115c656846309ba3d1c9ab920522a62c4463b936717062f448de90ff2246115c2318f4709ba2adc5d38ca525aa4a7489092cd18022dac5b48f13170a0fbc356848717ce4c8439d8ab718414a7694e8c811f9a2dbc7678dff0e8239047248e271c1e43d29abd3570e824a7496a4fd7a2ea3f5c7988ec0a1ff2f44656818d162235ec87f91751c62137496a8c05265e42f471783311f6143fe0c68573093e1f249bb8f349b533bbc33d8beb1cbe454c7bb91791b52372c87f935319c2346c8a98b1117d6397c87f93531eee3bbc5c691071b5245e48a98f7d13da49ba7becda922a606347be8beb1cbe43fc9a98ce116222df48bc8f771dde19ec68184571be63e5c27e8f651f0a3e0463889a72542366495d8e59198a39248d18eaf0e82247c1cc8769074e4ed48a68f471c6e2a6c9134df398da454c5888beb1cbe4d4c5be8dcb1b863cc45d9934d1d8237cc3b483a725f230ec7e09375123e3d1c6bb913f0156428467892d51c4e3c3a5c6cec326e23e5c6e1915d2525346e8b7911d1d86340c22b8d1b22a606345888b7d09fa3e147c08c7125ea396471881b31e8e3abc96a82b702761b6c3b483a7222e2e3268dcf971b863cc49a58ec11e8e37cc3b483a71f813df65f58e5f21fe4d4c6709153162236a47bb8eef223a3b0c7be8f7717d6397c87f935319c2051468d8da922a62c4488e8ec3031a49c48838b7d1c3645e477792051eca31c46c68d991b164aec718820f17fe468c844891f1dfe35a27becf971b863cc47608df31efa340c22b4ce197be2f6c7a451079c82454c5888beb1cbe43fc9a98b7d1b5245e47bb8eef220e36646c58ce11d8606345ff8cd71d0a489a670d15316222df485087c72525468e8a991791b52063490d87411739441e5f58e5f26a62f547b28f972096370a87fd1791b52372c700915318d2205465688b91c0643fc3e48b5b001e3b5c8838d612345381e6708e06a34734049c991a31bba4e0c7aa529d935e4a747e683b11739)))) (q (q (q (ReplayFast.packedGroup 6 0x1a146d48de722f206b445c8cb701d245d43e482011ce239bc6788d4f20da39248fb52f1a5e237e473a800b16ae3ea464c90651c623f6c9588e411e724912978cc05173a4bc471793d9137e332a922cee922de4dd4922922ca5db454c99886851bce36a48bc88b9196e32f463592ed16b608047378e751bba4e4a998d1531622379c9b38b8322f22fac93c90db1ade36a470b8fc71a06115c7748eef0cf63b0c9de933118d6428472c87c72606454c6d481ad117232dc62b90ef1d9a002c8a18f54a6073d8498182011d5e39bc6d08ecd9d9a36a40d68cb708ae3ba4777867b22a639d49848df91d5e4ffc2458b9ca7ff2c446b7904d16aa3d9c9ff8cca9d9b29fc66650efa2a6315c6d481ad117232dc6cc8e750016450c7aa4de7a2a62c445f5927921b622e46d48e171f8e32dc68184571dd23bbc33d8de70d0a315c76193bd266239648778da11d5e3ac49848ecd1ea943be8a98b11174a359c6348d6f1b5232dc8778f9f26ea29fc6e78fa923d23f5c8314de798d236a465b8cbd22a63d845ad8fa91bce454c6348f61040239bc3e48e7116b62e946b38beb24f2436c45c8da9196e340c22b8ee9197a38ec5b68e3122a631a47b082011cde003c89b8f1116b6433c3e48e7117d649e486d88b91b52385c7e38cb71a06115c7748e43197a2c446688cd72726377483b906719e233bc7188ee90b4e1c7c7618f47027641ba833d2270ef6223c8338a9720b64ef47028fb296db33bc67893931bba41dc7248b6d1dd2042c7c88edd14fe38f41848ec31f723d1a5b6d25d093a223c1158b6d23ee45ba6f3d1d31bce4e4a8f4cda9196e385c8f451f79f9a3d1a76acb9d25d638ba93cd153117236a465b8e171a06115c7218beb1c3637dc40a9279174a31dc8798dcb18d2380c76a8d671c9247dc3e4800f040238ec6838d0b114239c48868d61229e3b246978cf119ae38e454b8c5f15be489c6a18ea11f22408c66a92c0a4f3454c40a8d0308ae3ba46d48b1122f24d9c9418d191c9a45bc0058dcd180a3ea49ba924524f24b228cacbe30f2a3e7293ccda9196e454c8ba8e3116222e148ac8f61175a31a49b353259c6238ec3459158a1df454c5888d6f11460f647cf90a11706359a8f4c36923d136a66d48ee91a06115a666d153162235bc6668f9f0122359a7b0c8b9195a417a997cc050d5a4cba650cd732141475644791d497fb2fac72f935322a62c4486d8c431aca31dc5fe91349b7730246dd873b1d59408e6e58dff0e82408a832d065194241826d4cbeb1cbe454c6d48f61195243bc8b793251d8615ec93c90db20164d4c45c919522ea417c0748c6922d64afc9b351959622003c73c8cd119fe34048ca923b1d9e39047ca8fbd9b6e4d1293ccbeb1cbe454c93c916b1f7a4d4c892926326cd4c9670f8beb1cbe454c58892bd21b64c948e4912526a54c968a98b1121524d9a877cda9195248147b0912308ae3bbc8a98b1117d643bc8b5932521b635bc93b8beb1b523d84877932521b6454c7328d1718ee310a93bcec314fe49dc7cb92b7051e382c8a98c6b162229fc6b78ba51ace3e7c6cc8fc49c174d9c5c180911c1642848579343199a389c3e38e3b26ea36646d78ecf1c264bbc67c8e8d0faa3c9c87b83511e8a33ec7a05325a2d6454c5888beb1cbe30949a992351ace2df47d651c9a2a638ac8e48beca1df36a48a986af195248147b0912308ae2fac72f8b1121de3b0c992917924ce454c5888da919521abc8778ec3264a4d9c6b98b8322f23d847778e1b257a2eec8508f971c4e1f1c95b905519f23b3a933d0db184a15cc9a9926722fa37349ba5325a2a631dc992930b188543be6d491530d5e32a473290ef18ee4c9462150ef9b522fac8a991791a2e436c47293109a2f4d9c5f58e5f22a636a47329353240a3d848918457162242d468b52b7a2a62c4495e8d6f1c3635ec5f58e5f26a6310c75e8b7d24a64c748be92b718ee1f1c6b390af22aa44d487782069ccb22e47324f6199ae3cd293cd15327323c9c48f8a091bf6239493c85731ec149e68a9939924f245e2805d1531622494c8058d66a4c7454c45c857b0d5e32a45f58b91257e3ddc86d857326224e649318e79115a003c8ba4fbda2a62c445c28fbd14564a446b34e658d5e31ac7328ddb195249648464fd79de6115c71887910eae3d1c96a8bd70fde3b1c66552599ba24e4c5ad527797d6436c6d39153162235bc7cf927724b136a66d48fd7203e3bdc93e8e392216454c5888da918ee4d9c6b98b8317d642849e2925722a62c446d48c7726ce2e0c6b990a1203e442c7eb8eef24d22f447988d631d823e5c9278da51e91495e86d8dab199a02446654ef79cb2420c6359153195a3bdc2b9881524ae49ec5ad800f1ac2378c9c94d3393b205746994f519ea236fc6654bc38d5a2f0c878cc051a253d260599364a03f2fac72f93532216454c5888da918ee4d9c6b98b83214248d46b18e592106407c6d48c7726ce2fac841848522a62c447a490db24fa2e0c77791930e8243c495d8b9c9ac74f14665527da216454c5888da918ee4d9c6b98b8317d6397c93e8ec31ac63f5c6d4927d1d86442c7779153162231dc9b38d7317062e9c5f58f131ff6436c5dd8f972142370c3e38ccb012236026b1d353214248d43e38ccaa4fb3f5c8a98b111b5231dc9b38b831dde40b45f5927d0ac6) (ReplayFast.packedGroup 6 0x3a3c99e4b939726340c22b8ee91ddd2e4e33d8f4296d72dac777867a96d72e647a18ed897332e645b58b9324d93fe67fc8cdf242d380e60286ad1a2532de3ca8d129fa70af47e94f0390322e4644a8e82a1b745fc5c790dd21b62e447e48f02a2f307548e550779f52425272ec9331cb9300e10d8c031fcd425e61f8c41212d359e989917e9aa3369c53e8d509b533bbc33d8f431db245fa72fd08522fe3b647a1867b1dde3ba46818456a07332ac6fa8a2d27414c4e9898ed898bf31bc848909718be372c81c4f1995ce3cb478c8f2e97d74e4c3e14f57997a3d5a99eced122a54c4e9898f42a2a7454c588933d17d6397c6d49353246a359c5be8fac9b5336a483b9153162220548bc8cb722a6380c83b5179a2f24d9c9418e4d1eea373471c8b671f56115c9244cb7a2a641dc40a8da9196e385c99e8e3f1bee49e4588920516b6003c1008e771ac244dc7378ee5229e374c91f903f1f5e38e47248bef1c8e494c7bb91791b9631a47e3912319ae3cd2891d1e1114233448918ecf1c76341c22b8f911a863ba47188cf119ae33b46618e411a823ef450d89cb22dd494e0d68da8a67b41dc93c8da9267a4b5492982011f3e39bc91f5253a67a494c779845724f24b548a99077102a36a465b8df7162245d47d38e0319c638c48bc93671c9a39d47ba8dcd1e9638e49228b6718122fbc5ce8cf51de13e9e99e8da920ee32dc8a9881522ea380c7b0917918d63e9c8b78ef31dd5494e8a99077102a36a465b8df724a645dc879800b22f23ea47d39174a67b4cf46818456a67b2fac72f9353267a45e46d490771bee454c7748bff1dd22fac72f9353267a3ddc88e8da920ee37dc65592f907324a3473792531fd94be697c8da922a641dc0c68b111bee3dac924511d9d862f5488e4bffa2de2ffc99e91791dd245bc5ea8da919563ddc8a98b1116fa41dc6fb917d269e4dd45d98f4727be373c71882b7034e1f0c41985c3193a40fc7d7819f04ba489c75088a1016e41aa5ffcec3031a2ffc92e52f9a0ee454c5f58e5f26a64cf48bc8b1125f248bc9ba533da67a41dc6d491531ef62c445be8c7726ce3284681934f0f8e115c7a3814b19954cf699e915316222df463b9367194207fc949533da67a340c22b533da0ee36a48a98ee926ea3b0c0c6933ca0ef49e48a98b111af62fac72f90db1ade41dc9b38b83263a2fac86d92791b52454c5888cb71b8a2fbc96a8b9d1bf23fb40058fa919c639fc8a98da9196e41dc93c92d51b8a2fbc5ce8df91fda002c7d48ce326ce2fac86d9205257e45bc774910108ad39fe73f8685277a3ba46818456a63b4d4c98e8d6517aa402c85792351aba414489a8bfd11ae30bc8c88759040e41648be91549b8b454c83b91791b5232dc5f590db24f22c4496a8dc517d6436c6d780931999371673f86851b8a338c9de8ee91a06115a671cc6b0eae338a6e2cda904023e7c73781ad1a9d39fe8a9907722f236a465b8beb21b639fc1008e6f1f3e06b46a74e7f8a2e2c448ba8e7f1b8a13747798eeb27793e7e6d48afb251b335c9135253a4f24b946d4507797d6436c72f8ba51ace41dc5d28d6722a62c445f5925321b541de9a99077251a335c79a528da51a454c5888d6f1b5e3e7a972cafb25ca3c12946d2052246115c774915316222e946b393811d8636a418b809326ea45ac082928ca0ef31a46d4927917de41dc93c8da918d232dc8a98b111bba37e47f08d1508ae3c14774927f18d236a465b8cbd27262d6a93fcce309ba1d5c9de5077a0ee002c7d492d51b5232dc8a98ce3162213743ab93bd1dd2340c22b5279a2a649e493f8c77188636a46558d0308ae3ba48a98b1117d6397c93c935324fe2e946b38ea71d8606349d69203182a34dc7248c291a962d5c6b090231da934de6018b1116fa35ec5f18db3217a3ba469b8dcb18da4be48f093751c7636f47564d37a2de0cc469b5203a4063f3468184571dd2454c5888beb1cbe49e49a9927f174a359c7538ec3031a36a46558e491a962d5c6b09023173a1ad47174fcda4ba340c22b8ee922a62c445f58e5f24f24d4c93f8ba51ace3a9c761818d1b5237dc5ff88e522de374c7e68e4f123e3d1c7208eff163204ec8124ec997c645bc2288c051a6f06cc69b5203a4fe2e946b38beb1cbe49e49a98be322a62c445be879517654eb66d491531a06115c7748b1117d6397c93c935324fe2e946b38ea71d8606346e593ad1bee069c3e192031d923dac81192e71c722bfc9ba8e491ece2e7468184571dd23bbc33d932d1b7239647578da310a234fa93fd36717ca2fac72f927926a6340c22b8ee922a62c4493f936717d6397c93c93531a06115c774915316224ddc88293851d862e7c86d5377a6ce45e48a98b1117d6397c93c935316fa340c22b8ee91b524ddc8a98b1126ce35cc8bc8beb1cbe49e49a98be316fa36a470d931d1aca46545fe90af1c4e35748c78e3b1c6246945ce877b199546960d68cab234a002c89f8cf11a554dde86d8f7b246a32845cf8ec3269e1f1c7a3814b199549fe93f916e973f45e46d48d1916ae35841ea8beb1cbe49e49a9915316224d9c91a8573093e06345cf93771e6a45aa93ccd0308ae3ba47218da922a62c446bd8beb117249e486d8de722f24d9c5f28b8326621a14976916f17ae301495f90bd06624bc468184571dd24bb48b791532662)) (q (ReplayFast.packedGroup 6 0x420e77490832679340e6818cdf243d334e669933ca7874f0c99e51ed96d647b29bacd0326e945be774916e9fcb2dac7f24fc99dd23bba690cd2122a534ee7748d3a9e8f340c7a34ec39dd23b0a77ecff916d63bf2757ceaf2679492668192489d633ac499e4eab9dd2454c777867b1e86348274ccf9522a63ba474c8e411956481472f8eef0cf637e47558e4917de3d0c3bd8ed91a423f24949813d206e3b0c8fa8f5722de4cbc6dd8e2ea3eb3ba4777867b1db64d4c8fa916f1d9236ec7174eab9dd237e47208cab1dde19ec93690fd25263aac9af8cab1bf21dbc8cd8f27001645da9afcee91d863744655935e9d573ba49498bf91c8232ac6fc8e5f1dde19ec9368edb26a63aac6528ee91a062dac7fc8cab1bf23984777867b24da32f4796918321b64dd46b28d711dfa38b47a18ed8994b3b0c6fc926d1ba232f465292d8a6bf37e49368cbd22ee32960058ca51d6e33b46779072a50739547824e2d9dd24cf4777867b1d5e38b43839282a3eb3ba4777867b1db64d4c5fc8e25027a3b0c79690db235e35947a18ed923e93a668a98ee9240a3bbc33d8e9917de3d0c76c8d211f2a3ba46fa8e5f1dde19ec386877b0d264a4c7e48edb206e4d7c9a992cf134240ac76152cf8ef61c3434990371c924b3c5eb8e029d3348147ca8ee9195632f4777867b1bf249b487e8dd11d3237ac4d0821f1d86329496c4deb9a063ba474c8cab1bf249b465e8deb1dd232ac6fc8e611d3232f46e68d031d3232ac6fc926d1c4a32f4796918326ea4ce48d78df919563a1c3b785071946466a6e6cec31b9a31ac87c9281234d37367748eef0cf637e49368edb26a6373491c81e10576366c77c4dcd9dd2340c5b58ff91cbe3bbc33d8df924da3b6c9a98dd11c4a32f48d78dcd26ea33244b0917d24623bf45e58bcf180e3e6471892d900161f0c75b8c73200238348e14deba2de4ce49ba8e111bd64b6265bcbe3196d40de66b92269f933f2481b52cf9dd245bc9678f571d853f267fc8b6b22fe3f2461c8c9721ba46547404f9599fe34047ca4d7596fa3572652cd030f86362c6528e5518e63c147088cc926e937ae6e88deb0f853be677c8e39202635d400351839ba2384432590130bc237ae6768c729d333a6451c8b291bd53a6696c800b1e4e3a646688f351d9d37ae79a8ece9d5732ac65e92d91ba2002c3e18b892725362e9c987c2a1b73ba4777867b1b16436a7abcc6b1ba237e4655876f1eae466a940cdd1080a3aac94050f99ba24e4c3e14eaba7261f5267cccf91d5537367088dcd21f237ac2f04e0fa306383a796c9a11ba237e465e8f2d0e822b9c3ea8f271e2e3c6448f8c5f19da319a8d7cee91dde19ec80e8d8b9e863b62902d2051b1646ba72acf691a02306c72a4d8b9dd249e47208b111dde19ec6c590971b163ba46a793cd00163ea43e18b111a2a3ba47898b11170a353c0058fa90f8622e46558eef0cf63d0c76c929322ba4f14604852f1d863e1c626905f1c6203a426e9325194a45648de8f0525fe1cec72b4d159a2a4a4c8ae852f1d863c1426e8c4ca12f425c737923f247a425c7378df925cd48f668a8f431db248f4949915d278a14bc6948f05170a35b293cd27917dd4f36774800b1f5245bc9e68ec30e564a4a6c5cd8b212e39bc774933d1dde19ec8978ea8a4f314bc9494d199c2243e26c5cee91622362c70f8eef0cf644bc9498c091a32454c0d68cab1c3e002c93c92d69a33459468c91469b33340c32592489b173ba499e8eef0cf644bc6c58ee91c3e2c44777867b1b3237bc6fb929317ea451a6cccee9035a32ac777867b234e002c6cc8ee91dfe450c75b916f1c822c449498d8717ea4db4774849f22de387c5888f5518c20e9c62b91470e823cba9b6cd1526da3c126cccec30e564a4a6c5d0971cde3aa68b28e34a25f39245f79293225e2fb28d7d2051c8232ac8d791531dd232ac9028e411dde19ec0d68f431a4237d47548f2700163eba8d7cee91dde19ec84a90fd1e4e4d22947d28f1b1646ba902cd99240936465e88b851af636449a24d99962236645f78d87252536666cc8eb5212e39bc9734d999b324ee275acee922a606b46558e1f1dde19ec8d3800b1d6a49e68a1849f074e3d52902cee922a63bbc33d920522a63ba4777867b24f248947a18d20a4f33c4c77491531c4a3bbc33d8f431db234849329278a40b48149128f431a414816774916f1dde19ec90291fd1c922fbc7a18e4f1db249949534e7780164b62902cee922a63bbc33d8f431a4147f68fe90971cde4b62932c1ad1bea32ac9328faea3fb3ba43578df519562c44777867b035a3dcc8d3800b1e4e3d0c9d08ed91d8645fc95e93ab1a7948967748eef0cf648948fe8eda9c7f425471f90fca4f3425480e8e3f9e4e4e6280ecee91a063bbc33d8edb203a48f2932c6af1956310461f800b0f86450c86b849f035a3d525b5cee916d53fe67fc8ee99dd2340e6818456a38b471463a50178f361ad47174d4f835a353a707ce0f0f8637e48b29265202d3eae85d92172595393627e8e4c96cf48dc72e91ab1c5e300e0de8c02a4d749ac7bacf17212d39362428e82a50718047415195941a1e548ca8bb39dda3bf2936d2850f863fb25cccb9922fe42149364c73a33e319c63990d6a4db3a040d98b811aba2ecc9364ea588c63a9290bca7d1d0549b63838e829d1f) (ReplayFast.packedGroup 6 0x476c5fc916f1cbe3f247478f9717a63a048ed92870faa3aec94283491f1a4c8c7828c01179e4a847418baf25552fe69438ec319de33b43ea8f271d764a143e983491f1a2fe48398efd277a3c1283ace5f1f923a3c7cb8ed91d02476c86f8ec3250e1f5475d928506923e3497a8f4720ea2e0460281b325b541d678286db00de41d286fce810576437c5c08c711dfa317662e8e82a77b0e8c7764d6b87463a025fccec317f24cf28edcfc91d1e3e5c33d8e811d5e476c7c28e82979f24cc5e74bf99a3245f49ba50a99f2a42a49498e411622310461f8e9917f235ac91d87d521ae4ef491d8e79001e0a3c93d53bda77a45bc61f8c4124761f5486b8f27123e1f4c61b88b9195a0a3c73c800f19062c445c28fc9205a420c7748bd3190a04d49519036a77b3b0c9de93ab22de48ec79387d316224c4468c835526ea315492e53ab9dd245bc9d58d3c9ad73f2433d8f431a414a8e9518d6b26c92fe65fc8e411622310461f8fc90cf643f492187d521ae43947208bf922663c4c61f8c4124861f5486b8f270fa62c448bd8d1926ea35dc7778b83214145ee7e4867b1e863b647749083267a4d4c8bd8e5b201943968b790e5170a3f24816867b1d7a3e5c5e98c85026a3d0c7748ed9234e4d4c80690dd14fa4c5a899d2431d760d2479387d3123e30fc62087d521ae4c8c61b8fc90cf63d0c76c8b11210644cc72a8f051266086c71750fd9f9219ec7a18d20a1533a6485490fd1a76484c9498fc90cf63d0c69092311ea143f67ca8c41187e3a6487e8f511c7e4e643ea923121ad38fe7e4867b1e86348287ecfc90cf643f471f8e99093e3f2433d8f43210634845e98ca90d5e4e641f08ebb1dae2d9c10f8c1925a92d9e1a48bd3093e33bc6768e551eaa41cc782839f16ce367475750fd96223a647e4867b21fa2c4474c8d7b1e262c447e4867b1e86420c7748d21183a3b0c99e935321ba4c4c6168a7d271135ee6bd916e986f28242b992b4a1533e546568b11188230fc7e48e99205a42a491d87d51e4e39e486b87d3001e30dc91d8e79001e30fc62087d521ae3c5c14786af195a22e45888c252622424c8ba916f1c721d047148e3120063b0a61bd293186e45bc5c28c0926720fbc9a293751b1a366c8e393bd1d3e3e5c5e98c85026a3ba48d48d3d175a41ec7189158a38f37f44d091c6986f48ec73c800f051e49ea854cfc90cf63d0c69052bda57a42a469e5231962228249cc8f27123e15cc3e992b51d861f1c35783e1093e3b5c8419231043e39547828c01186e3c245e7c21b1c5d48c63e98ca91bfe34649ba8cc924622f3c72a8f0527c23d527a8cf5116223f2481690831dd22f4c7958b111dd2420c7898d510d5e37f465493a11d760d2499190cd162230047848c37043638ba866ce551e093546761933d0f8e4d4c989917b1cb53cae8b78b85268a469c6428d8d26a604d48d4931314fa437272dcb8321413d467e4867b1e863482872c5731bfe3d0c8418d2114124e64793891f0fa64ad48728b111d86175c7778d7710b64a8c9888e3906aa3d42872d37502ba439295acdff0e82268495a50fda12a3b6c87e92971cb63c9c9a98ca91bfa1abc9d091a7267935ee5c28d7b1f923a6481690831dd22f4c8d39353262645ec86e8f2b1b4e354453e90cd21964e2496491ed2092365a8d3cb8518ba34f46d3868925c54cf685a8b7d267a34f260ec6af1bfa32a45e9849f27420f8475d8ed706924c8c96a8c1996ce3d546ce839f1d5d3a6674c8c19183a38ba74cce991f29333e66791a69d333a649028e5f1f9219ec67c8e4917de3d0c93c877b17ba3b649498c01206e344c65b8e030b4e3a048b78ec327ee367c66990da99f332ac6fc8e99240a33e475b929317ee2fe43958ec3258636aa667cb85199d36ae72f8fc90cf632ac93690db1b562efc70f8f31175642fc77e8e1d1ade34a45e38b83218234e46bf905d27860f548b251a797563bf275bd2051d3233e475b8e99240a469c7158e991f9219ec9028df9195649b476d935319f2390465e8e0f17b6436c3a08f131c6a459400587c316ae2e2464c90131bd24e4a707ce991f9219ec9028cf91c8245bc7988e0f1d9e45e471a4eb79d861cac94951a79f9219ec6558f3119f214bc7208e35234e45944ca800b1d6e33b472a8f5297b72f6c7e4867b1e863b645cc901922061e7a8bcd1a70f2e3cd267cce5f19f245e48258cab2586367c86d51799d86457477e8bd122f1333e1f78d2899f3412c72f8cf9199e3b0c947cbd1251e45e477e4ccfa09632ac9618d9f21b5383e6678e0ea58737e491f837d0e82002c5ab8d61258533e67e4867b1bf232ac65e916f17a24fdc6cf90db247e002c5ab8cf9192a32647678eb11d5e472c79a8e1d11823fd468f904f1bb237041108fee9b3f36ac9dc504b9f9219ec6fc8cab24da3b6c9a98bdb2096367c8e58e1d234f32ac6fc8eb11d5e469c00587c316ae450c64a8d1f21aa31947aa4bc397ae2f0a774cee91acd36a67748da8a6273ba4989900c9d032dac740533d9dd2464c99e51dba67a3ba48ed5153a2a63ba48024eef9dd2337c5f68eef0cf63d0c76c8c7726ce492c76893531efe4dfc77353bd9dd24ef296bd2d722a54176774905d19be348a7dfcee91f7d2dde5bb91529c6b38d499e4e5ba67a3ba472d4d6d9dd235b266ecee919b93a8e7748cdf1d45))) (q (q (ReplayFast.packedGroup 6 0x32c474c8db7162239dc7939349198e4e647208ec30f8e42b48ef8bcb214235cc7748d3c98cf247c633523f9bea32c491f890f00162d5c7378fa91ac2339a68ece99154e3f2433d8daf0916347463a8e451b2a413470c83d31fa63aba633cc6718e643546828c6f13b2476280ecd5f174245bc86d92c720393c0e4948f031dd93fde7fb8e98a58f2e9c9638e82a02f334466b8f351d9d2f1655383a3202e2f129e0d165057a4f0400552c5a58a4dd2728c58b091a39427fbcaa71fed3b5e3578cab188230fc66387d507c2435c76b81ad093e3d5274cce9924a239246458da517b246ac059924e9d333a6484152519f2a494472f8fc90cf63d0c76c8e9921523a3c7cb8c8b25263174947924d199e436c1be91c0a49b2e5477e528f9d861cac9474c5d9b4a397c6af8c5d249a3bf262ecd5f1f023172928ce5f1f9219ec7a18ed919163a648548e8f1f2e49446af929326ca3f2433d8f431db2459c86d8f9522ba3b0c8b78cad1a8e37fc059924e9a8f36949dc5365972a3bf26ffce411bfe0df42b18c6b17b236949b28d47001e46f46b08c992565459e5ec8da522ce485c05991a8a4a336949268e4d24a23bf28e0cdff238248bc72093751a323b847b550a9a1522c448d98b85252630246458da51f923a6481693409f032e9c7c092a6a3673e548d988b9195a45bc64590a917b22c4470f920d102a3d848468ec322a6457462392691c8242547f58fa9241e3c8c665520da3663f2433d8f431db22c447748c8b2152369474c902d241a46cc64590a91b3e2e0c5ec8da522ce02cc5e791aa97072e0c7208e2b1ada39547824b839d861cac949520d9a7a48345c18c8922063c8472e5103a20637f472a8f04a2073b0c8ae910299132f646d291ab0166493a846ccad22de310461f908d0e821f247fd8c889ec320548b78c6b1f9219ec6248eaf1ec249a483b4dfd9c56104c6b651b39f2a322c58890a91dd23f2433d8f431db246cc6fe8e1f1d3240b48c58bf5172e3b6c8069153162235cc5c18bd90ae637fc7e4867b1e863b646d28bbf1c420e7c72e8c2722ba4f145fd8ec31f0e43043a08d7f1f263dbc9b9518b991642a45ec8da5235602cc9274c279b4a440e8819341184e462a72ecd7317062f646d28e5d043643225facda526a62df48e09341184e2fd43df9103231537f66d28d3d21ba2e0c9a9848525c546ce5ec8da522ce42d40599353235229f480650a99d32420a645cfc91d32322c7478f971d5642a4724867b17a631248d98fc91d1e3e5c6fe8b931c922f4c7e4867b1e863b6472692a123623a0c5198b7f20a12e4e5c98d5ea3673d0c76c8eaf1be22e4c6af8e4d254246cc8d88e83026a049c5bf92ab242230bc6c44f179f46243c7938e791e2e247c0078ce6972739246248ca91f9219ec7a18eaf1db20af47d590db1f46243c7938e791e2e247c0078ce6991742a46458b931d324af47ca4c8ba152392474c8fc90cf645bc645924118d6420c6248eaf1be23f12920d2411f29322e7e4867b1e86348291dcc05106a344a95ed083257a32cc6208c3f0d5e22e491d87d507c2435c76b8fc90cf639246248eaf073e3d5295ed083187e31046fe8ee9257a1f5486b8f27123e0f847b686af1c923f2433d8c8b141215cc99f8c491d5d322e5888e4919154cfe1cf904f13de4cfa645cfc90cf63d0c76c8ee9234e322a95ec6af19522c449cc93a1257a3b0a5c9cfc90cf63d0c69052419c923a648419241134231245888fc90cf62e4c6d48eaf1db24cf2920ce491d323f248418c491952310461f867b24821f5486b849f195249041f08ed70d5e3abc1cf8f54a67b4cf49359398a67b4cf4645cc8b26a542a68548eab22fe4a7c7ca8e5520e54a7e72a917f1d3242a47ca8fc91d1e3e5c94f8b931db14a7e7558dfd22de31ac7e4867b1e864a7c72089a11472087c7618f0519fe34045e78e151892489c7578369057a38cc83a8f9b16ee436a94fd16f1d5632cc7e4867b253e3aac70b8dfd22de31ac743876f0ac6181c7cd4e179d8645bc6358cb31c2e4e2483a90db121e4cec3ea8f271cf24a143e9800f275e34649e993751992332a9c4ceab1bfa37447e4867b27123abc9438cf319da33fc6808bcf0faa436470a925d25424b2c9428de51d06337c7f4529f9e0a4a7c1a486411d764cec62290db20ea4e22622ccdf24824a1c90c8c44a42f262c90b4ce799ce485484850739f923a647478f9720e639044d0821f1d863c1441a8bcf17c243c2839d0731db23f2433d8f42a0e732cc7e48e991d1e3e5c81690731bfa41d486d890f26761f547939285123e1f4c9d792b3206d41ce8398fc90cf64e247578e431bfa0af494387d507c23c9c94287d318062f4c70d90bb27ca4c5c7418e23026a2e1c96491d1190a4dd46ec8ccb0fd2404a601d0db1a324dd49648e83246e4a82839cf051f9219ec74c8e8f1f2e4e2475792871d760d246778ced20e54ace1aa92b29c672f3c5e98e332362300c7175075a176485a8bfd17f1f2938ce0938933236145fe854917f1d55357e72f8fc90cf64d4c76d8e331abd45fe72f8fc91d323a3c7cb867b22fe41d44d08ec321be3d0c76c50759caa3f2433d8f4320e945fe72f8fc91d323a3c7cb8bd3252645fc72089a1043e3b0c72a8f05172630045e78ed91ad6344a8bfce551952397c7e48e8f1f2e2e4c76c917f1d02) (ReplayFast.packedGroup 6 0x3ebc70f914925ad420e8418b111f5e426c6028ec322ba4a4a602cb11180a3e548479292980b30146558b111c8e2fbc6fc4c0596222e146028bdd162137e66fc86bd1e6a39043d18d911d9d37e66fc8fc90cf6387c6cc924925ae3844834916497bb2f7494993c51b9132ae6558b111f6e4a0c917817519ee36b46fc83910826192c75c4dad9f2a423c949522fa45e4dd27dbcb11170a2f746029293278a14bc7db509b96223ebc84d8faf1b5a31dc8b78d87250605d467b8faf1bf20e442098dfd1ef232e46818cff1a9936b67ca8dad25260cdc9dc509b9d8645749494d8796223ebc6c392929f5f3ebc7558ea31c4a426c6548df5233e1f548fc8cb118b246647618e411fda392491d8bef268e4a4a91dcbd724753fb671291f900163fb2751ce251d463e3a84dcc7918f645bc89d8d5f21353ebe8418e251f5e43ac74c90151f9219ec7a150159db2405466b8e25198e3c9c2bd8b11170a1abc9fc90eb1bea3f2433d92971e6a3e5460f8d6519da3c9c6fa8cd11cda2f0c7674ceda50633b47998f4723be18846b79291271d477e8ef8e6c9acb38945d28b110d5e3cd48758f95183e4fe48fd9353243a35941f79292a02b40547614e999c4a3ebc74c8ec322de4e9c9fc90eb16223f2433d8f95202e42b47128e0118da37d46e88cab1f9219ec94b938121ba4d4c5be8fad23be2fac97350ada15a3d0c76c50159f2a4d1c9494d6f9f9219ec6b78093021640549e092f317d94f062e893c11d5d307e7128dcb183e4e44962916aa15b2e9490e90ad2525405e7128faf1d323b0c8b793a727f22c447e4867b252e3d0c80b8bd716fa0e8c66d85b31d8e4a4a80bd353202e4e0486e4faf9f9219ec7a18d20996337d4658800b080a3eba6afce251bea32c48fc800b0b5e3eba84dce251c0231b4676909aa02f2e947128ed91a4247ec9fc93529d3338047128cc70faa3744658916f18da4e4a63bcc771c492e965d28e2498f331e47124e019c02389263dcc7b1c4b389474c90171b5a4ee2712d0171d320cdc94950179d32405c7128021037e38ba712ce251d56357c65990169c4b3a6480b8e25004206fc7174e259d564a4c80b8e991c4a357c755901718d63e92712d16f188238926afce99202e357c01081bf1c5d38969a38ec29abf405c6af92931d3238949a38ec31d56310480b4d5f9b6a357a712ceab202e3d647124cb399663f2433d8c491d5e3d0c6f882bd1db23eac78b90da9f4b0a3c6598fc90cf631247578df1036e3e948ce85171ee92dfe7b28e831c9a2dfc9714e25962238947e4867b18923d0c7578ee91db24cf26dace991f9219ec6da8f431db13d6674c8f5922de1abc620811d0a1600848958f05206e33dc3088e49196931063578ca90af6310461f8bd31d32391c7e4867b26d231247118eaf1be243b43ea83e11cf2435c7b6910f093e10b48278bc12222426468688cd2399405e80b8eab210642845c48e771d324d1c7618bc3187942868b790a11dae3fdc7248e991b6e3f2433d91ff18d63a646db8e5f1f9219ec4df923318022f5c7f38d130fde3d1c0538ea51d8642942088efd18ea34746d190db1d62243c9e751ffa3be47fc6358df50ede4f443b78df518d632c465e8dd11d3236dc6d7809318ea39048cd93930fa94f4686d93d1080a429a8ffcec3119e1c2c63a8da31b5e3abc86d890f23fd3fde8508ed71abe392472f8fc90cf63d0c76c8ff71f9219ec7a18ed921423b5c8b78df5196232f46e88bf31d32391c9728fc90cf63d0c76c90a11dae357c5ea8e491d3236dc6be89bf246630047f393d91a2632dc1988ba115ce40dc72891ff1b664bac7578b79217a368c5bf91c49743397c5d08d5f17aa45bc74c91af203a2e9c77e8e8317ca2de2972d2e5250a30e4573928319ee4f543ea8f271d76319a942ce5f1742357c5ea916f1d32436c8d7901d250a3bf43ea93292072489a7fbcec31fee3c0c8ef4c3d8ede37d465892830c221374676919b19de30f25e1ce49181226fc9198bd727b22f0c689903712ae4ab47284b899cee392474c93471d8632c465e8dd11cbe3c4c5c48e991b6e397c7e4867b137e3d0c9a28e4f1db22e2a5c4d1df1712362c6fa8cb1187e310466387d521ae06b47d74b899abe2f545158b8916d63fe45068f9d17652e2686d8b890faa32fc9c94e779cee4b6491f90db1d324d1c76193c1246a1dbc6fa8cb101d245dc0058fa91e4e41843038c58a46b48d495f8e991cbe3f2433d8f431d5e3b6474185d1116e40546c18d6f1ec63bf25e1ce47137e2f0a5c4d3d525054b6678992d91b1732c465e8dd100162e246c54e7799623a645888e771f7a3c9c72093489d4b029c6358cb1197a37443b78ea527262d6a8efd2e5206d3b5e74c8db716223b5c76188cf215a1f1c8ef8bcb1a7a4e647b98f749a7b2c447748ca11a7942868508d3b1bea32c49368cdd197a37446c591769a77397c7e4867b1e863b646fa8cb1214249b469d916f1abe46bc6b08ec31e062f1466b922722de33dc65888f925b2002c6778fd8978b35847618bc5250544ae8958f68a46b335c9134f0397aa3c0c4948efd246a2e446ba4bc5978a3a626b0cdf5196242849368e991ac2318c793800b25b1318e9ea92829ac32b9c6fa8cb1197a37444df8c01196e4b6400587c316ae3c9c6b090391b16489c63188e5278d32de4cd8cb6a143)) (q (ReplayFast.packedGroup 4 0x46028fcce25233e1f548fc891f0d7e37ec7d1890f057a473a700ce011c4a0a3c6e88cad18d22e6c9c98b5aa6e34dc47558c7b174a420c7e4867b18f235146d48fbf1e862e3c76c8da716fd31e663d8c79174a420c7128fc90cf637ec6e58ca9233e1f5489d8d451b523d0c8428ed91a223a0c5ef8e4d1f0a3abc15e93a11d864a6c15d892922de475481b51819f9246047414fbf98f23efc7f2867b252e4212968ce251b9647529b8cba521064dc458892d11d86175c5e98b85243a3f2433d8f431db2348493a93991bf63c9c48f917d26a647ec6088e8b06aa3e549a39292982340dc8418c110c1a0eb4717517da1062e9469093991e4e247c6fd8b110bae2e1476c927522fa4dd46ae938d1a663a2a968cba51c4a48740c693711f9219ec7a18ed91a424e646fd8f27123e1f4c9688e2527323c9c48f8dfb031a486c8418fc90cf64d8c2bf8eaf25ea1da46aa8f46a437486c4729036a5a34d4c8fd92d1206e420c4d3818d17a63f2433d936318220c347578e49198a1da495a4d5da10624a42bf8d5ca6e348747e4867b1e8634847008e25273237448b78c6d19524e4c3ea4e899d12420a90ecb111f9219ec90e8f431db148765d290831f9219ec94b90b521ba48749b89352a16b420c5d290b5177936c66d890839c4a3f2433d90831d46) (q (ReplayFast.packedGroup 3 0x36945ec8bb4a6e34dc45ca90829ecb36947b29082a33f467c73e4e259c4a19028cfcb5b1c4b3a248cf8e249d1336945ec90831d12493c8d54e899d1232bc5ec8da5210646ac927d08326e202cc9274caf995e39249498cf716223f2433d8f431db236c43ab8ce304023b9467790789b6336c45d29371210638947898e4919ee31b47e4867b252e42d45fa91fb21ba35241868dcb206e223c968930d1ce647848e9913104ba19049dd8e07261d4a4e588916f170a4d066d88da526e24d04604929297b34dc45ec90829b4b4dc46d29082a6e34dc475593711f9219ec7008f431a413aae755908323f2436c85d9181974a) (ReplayFast.packedGroup 2 0xfc91b5242149b88efc9f933f2433d8f431db2460485d90db1dd242146d28e491eca3a048b7923725aa33dc8cf87571976390471290009c8339045bb9082a2df45bc5c29340a3033a248c050db9d12436a85dd0bb21053a067448e80a46f48dc8414da5a106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080000000000040080010000000000000440000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080000000000040080010000000000000440000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b117 : plus l z d 117 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,102,106,160,175,186,235,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b80,b87,b93,b117,b121]) rfl
