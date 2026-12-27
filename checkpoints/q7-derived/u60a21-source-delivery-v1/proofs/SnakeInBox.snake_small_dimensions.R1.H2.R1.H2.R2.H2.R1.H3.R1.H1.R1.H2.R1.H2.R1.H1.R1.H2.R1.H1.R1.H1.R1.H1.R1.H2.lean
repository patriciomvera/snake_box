import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4473337)) (leaf 140204578857083)) (.fork (leaf 105014032031895) (leaf 53746059))) (.fork (.fork (.fork (leaf 42817151055) (leaf 68726792429613)) (leaf 85218258313243)) (.fork (leaf 85214097530891) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 53221707)) (leaf 436126442177)) (.fork (leaf 45636067449) (leaf 466194883345))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 124801751212099)) (leaf 124801348558915)) (.fork (leaf 4424161) (leaf 13745036271621))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1257824460501553204927940493436)) (leaf 439079592649)) (.fork (leaf 64328477483107) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 464584073995)) (leaf 67626341195803)) (.fork (leaf 85214231748619) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522395)) (leaf 4596271)) (.fork (leaf 4325697) (leaf 24740957921293))) (.fork (.fork (.fork (leaf 4424177) (leaf 58384767)) (leaf 742796666782183246296282071052)) (.fork (leaf 141304358985975) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 911196409186092210183895384112)) (leaf 4260193)) (.fork (leaf 4276505) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 643)) (leaf 846815668756404478836625424406)) (.fork (leaf 935920755438411884356153589818) (leaf 4243755)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 53331750395921)) (leaf 931005867666333555936184696888)) (.fork (leaf 4588017) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 30239724199943)) (leaf 40134926016521)) (.fork (leaf 4309361) (leaf 58384687))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4243741)) (leaf 4260161)) (.fork (leaf 99516339658901) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 633)) (leaf 4309293)) (.fork (leaf 35737953558581) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 125908377215173)) (leaf 139105067163771)) (.fork (leaf 68727597867061) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 123709085573265) (leaf 26941189365777)) (.fork (leaf 99509627953173) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 50064736314)) (leaf 4522397)) (.fork (leaf 461496689413) (leaf 4473289))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 113810124972175)) (leaf 671)) (.fork (leaf 101716972740661) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 16084304263614980227)) (leaf 4358529)) (.fork (leaf 53823291506) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 85218258296859)) (leaf 4522391)) (.fork (leaf 4522421) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 66524279136309)) (leaf 4325661)) (.fork (leaf 58384725) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 132506252353737)) (leaf 46440415236)) (.fork (leaf 141302345244833) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 137996964618331)) (leaf 129207851311203)) (.fork (leaf 52212482138) (leaf 87421577519247))) (.fork (.fork (leaf 16480603444543774819) (leaf 18143888220177)) (.fork (leaf 29140078370853) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 44531361898505)) (leaf 4587989)) (.fork (leaf 106113677861009) (leaf 53401953))) (.fork (.fork (.fork (leaf 4489723) (leaf 22541666164741)) (leaf 31339772813337)) (.fork (leaf 55530505150469) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 30239724216359)) (leaf 55958169)) (.fork (leaf 4432411) (leaf 4456929))) (.fork (.fork (.fork (leaf 4440533) (leaf 49259331630)) (leaf 127008828055651)) (.fork (leaf 139100905971885) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 72019286745091)) (leaf 1158785629363639204299945443412)) (.fork (leaf 911196409186092210184164016208) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 450892194535) (leaf 119311441666201)) (leaf 4391281)) (.fork (leaf 80823433846787) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4260209)) (leaf 123709890928845)) (.fork (leaf 2631743855013002399413158475791326184317681676) (leaf 476665144109))) (.fork (.fork (leaf 453979579121) (leaf 124805778268291)) (.fork (leaf 54876693) (leaf 70926084202577))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 21 (sub (by decide)) [21, 24, 18, 30, 6, 54, 85, 88, 82, 94, 70, 118] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 841863304062557166928214507588)) (leaf 139103322218701)) (.fork (leaf 62125695672361) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4506097) (leaf 106115557138605)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 469148033815)) (leaf 122608365592731)) (.fork (leaf 4235779) (leaf 4522489))) (.fork (.fork (.fork (leaf 49796268086) (leaf 931005867666333557036501762104)) (leaf 141304358985919)) (.fork (leaf 4227373) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 66528037642341)) (leaf 40134925950983)) (.fork (leaf 4292907) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 57285435) (leaf 4374849)) (leaf 139104127393965)) (.fork (leaf 871577492225609516479488393248) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 133606435217507)) (leaf 30238650343447)) (.fork (leaf 58384693) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 67626206978075) (leaf 69825498701855)) (.fork (leaf 668530540958600925356459376646) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 66526963769429)) (leaf 107211175518211)) (.fork (leaf 53795217) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 54696447) (leaf 69827109511223)) (leaf 69827243728959)) (.fork (leaf 130) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 15971647750865510403)) (leaf 66526426882133)) (.fork (leaf 132503030833297) (leaf 4342033))) (.fork (.fork (.fork (leaf 44964896879) (leaf 585)) (leaf 56859399)) (.fork (leaf 35737416605737) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 46574649350)) (leaf 58384685)) (.fork (leaf 139103322218653) (leaf 55990941))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 66528305913909)) (leaf 24740957888517)) (.fork (leaf 68727329169461) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 5021876)) (leaf 4596271)) (.fork (leaf 76425118900227) (leaf 54319569))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 1010224360840251973481186525208)) (.fork (leaf 4391279) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 40266702889)) (leaf 70926620958785)) (.fork (leaf 444985893593) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4555261)) (leaf 53331750412365)) (.fork (leaf 30238247673863) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 140200686117047)) (leaf 4473241)) (.fork (leaf 31339638497305) (leaf 470624609051))) (.fork (.fork (.fork (leaf 57056031) (leaf 657)) (leaf 827006209390692394298373619726)) (.fork (leaf 139103053652125) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 22541666164743)) (leaf 120407194820635)) (.fork (leaf 95115071037453) (leaf 4522487))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 141304224768237)) (leaf 4301323)) (.fork (leaf 4424149) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 58384737)) (leaf 4456953)) (.fork (leaf 631) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 467805692693)) (.fork (leaf 57645927) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 62127843434573)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1168683104938148213610415063128) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 18144022454287)) (leaf 106113677910169)) (.fork (leaf 593) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 99509359386645)) (leaf 53942691)) (.fork (leaf 120406926319643) (leaf 4243757))) (.fork (.fork (.fork (leaf 55614063) (leaf 140204577906811)) (leaf 1247920940039705221737177612408)) (.fork (leaf 53331750395977) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 43435608825863)) (leaf 51944013910)) (.fork (leaf 141304358969569) (leaf 57826173))) (.fork (.fork (.fork (leaf 58384741) (leaf 87421711769627)) (leaf 35737416605713)) (.fork (leaf 56531679) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 53332287234073)) (leaf 4456943)) (.fork (leaf 58399683) (leaf 132506789404873))) (.fork (.fork (leaf 53205321) (leaf 57731139051561)) (.fork (leaf 48934106603603) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58384753)) (leaf 70926889607285)) (.fork (leaf 851768033450251791294590943256) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1010224360840251973481320742936)) (leaf 15935627749403353115)) (.fork (leaf 458543538941) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 67627817787491)) (leaf 67627683438675)) (.fork (leaf 124805644050563) (leaf 4424081))) (.fork (.fork (.fork (leaf 4292987) (leaf 1188490447982663666200514658400)) (leaf 62128917192781)) (.fork (leaf 72019286728707) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4522453)) (leaf 4530727)) (.fork (leaf 127008828317795) (leaf 56498907))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 4309347)) (leaf 4227357)) (.fork (leaf 136905372803273) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 1109271653573455062323789299776)) (leaf 4571547)) (.fork (leaf 123709085556881) (leaf 41743278143))) (.fork (.fork (leaf 57465681) (leaf 14844413698051)) (.fork (leaf 4407703) (leaf 1188499817268455151218130681952))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4440477)) (leaf 69823350956063)) (.fork (leaf 4522423) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 4227393) (leaf 140202699514015)) (leaf 34637770743823)) (.fork (leaf 4424105) (leaf 137997233119339)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 140204578889967)) (leaf 4407799)) (.fork (leaf 57613155) (leaf 102814874558491))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 473711993635)) (leaf 38655893521)) (.fork (leaf 122606352326811) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1218209169838954549289179250796)) (leaf 448073278175)) (.fork (leaf 1079557465668652625655670014100) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 437468783299)) (leaf 4522389)) (.fork (leaf 437603017411) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 23641312026627)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1228113899115946189564484649072) (leaf 124801751228515))) (.fork (.fork (leaf 58384665) (leaf 62129722466349)) (.fork (leaf 52229017165851) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 55237185)) (leaf 66526426865737)) (.fork (leaf 42686259806) (leaf 102814740209691))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 58039191)) (leaf 4505997)) (.fork (leaf 88521223397517) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 461630923525)) (leaf 16228362279233740827)) (.fork (leaf 25840603750407) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4407791) (leaf 106115288703129)) (leaf 85221614641283)) (.fork (leaf 615) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4489713)) (leaf 906244044492244896076461097006)) (.fork (leaf 4276565) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 836910939368709853920291733522)) (leaf 4522465)) (.fork (leaf 1059748007188411278803332268172) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 1247920940039705221737177874552)) (leaf 55056939)) (.fork (leaf 118208171548823) (leaf 141304224751857))) (.fork (.fork (leaf 120407060602907) (leaf 112705109794829)) (.fork (leaf 138005018599603) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 45099130993)) (leaf 62129454227497)) (.fork (leaf 68725718556701) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 99509896421429)) (leaf 53582199)) (.fork (leaf 57729259741193) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 123708011454617)) (leaf 653)) (.fork (leaf 4456905) (leaf 58384657))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4456849)) (leaf 4309291)) (.fork (leaf 54303183) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4440571)) (leaf 18143619768329)) (.fork (leaf 57105189) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4424185) (leaf 51129505521691)) (leaf 57269049)) (.fork (leaf 132507057627309) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 88521357615247)) (leaf 911196409186092209084383756336)) (.fork (leaf 132505178595533) (leaf 122609976631495))) (.fork (.fork (leaf 4571573) (leaf 4522493)) (.fork (leaf 132505178546321) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166587913) (leaf 119311441764563)) (leaf 35736342749201)) (.fork (leaf 4473321) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 470893077275) (leaf 46173003905)) (leaf 136901614280857)) (.fork (leaf 473577759523) (leaf 22541666230281)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 62126769446957)) (leaf 39035280089091)) (.fork (leaf 693292364427837485998026178580) (leaf 58384765))) (.fork (.fork (.fork (leaf 55220799) (leaf 747768376060022817247728025614)) (leaf 15976151900248694787)) (.fork (leaf 55401045) (leaf 4489709))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1084509830141125496230477217846)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 54843921)) (leaf 14844816416771)) (.fork (leaf 35738356211759) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 55040553)) (leaf 64328209031237)) (.fork (leaf 1158785629363652716749034520660) (leaf 53328528777233))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 139103053717709)) (.fork (leaf 645) (leaf 7147429601283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 136904835670185)) (leaf 4440573)) (.fork (leaf 4587981) (leaf 42414448713))) (.fork (.fork (.fork (leaf 58384681) (leaf 123705863938201)) (leaf 25839664226311)) (.fork (leaf 95111849844781) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 649)) (leaf 70927023743073)) (.fork (leaf 99509359501333) (leaf 734096635537178628))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 112705378295877)) (leaf 48185458718)) (.fork (leaf 16516627844052246619) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 447939044063)) (leaf 130304007577645)) (.fork (leaf 53330676293663) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 57432909)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 53025075)) (leaf 452368769771)) (.fork (leaf 16516663028424859803) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 51407077454) (leaf 4342113)) (.fork (leaf 464718308107) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 52642485)) (leaf 56171187)) (.fork (leaf 58203051) (leaf 47245819920))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 119311441272983)) (leaf 473980461859)) (.fork (leaf 48856629288) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 985462537371051437238592258062)) (leaf 57727112241161)) (.fork (leaf 439213826761) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 980510172086854270676569718796)) (leaf 123705863905425)) (.fork (leaf 35736342732817) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 67626072694811)) (leaf 133605897429091)) (.fork (leaf 117111747322053) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1158785629363652716749034913876)) (leaf 72018749874179)) (.fork (leaf 455456154355) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 138005018534011)) (leaf 250)) (.fork (leaf 437334549187) (leaf 16512123694669062235))) (.fork (.fork (leaf 54663675) (leaf 66526963769417)) (.fork (leaf 68725718556749) (leaf 4260111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 76424849481731)) (leaf 35737953542169)) (.fork (leaf 4440475) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 140203907735783)) (leaf 40133315338247)) (.fork (leaf 4432411) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 34636696870927)) (leaf 1030033819615609697566438064160)) (.fork (leaf 29138736029701) (leaf 4440549))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 4555257)) (leaf 172)) (.fork (leaf 58186665) (leaf 16223858129850556443))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 42334217674757)) (leaf 629)) (.fork (leaf 68727060930605) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4571561) (leaf 4260113)) (leaf 56351433)) (.fork (leaf 80814775779332) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 62125695688749)) (leaf 53332287332425)) (.fork (leaf 140204578824383) (leaf 4473271))) (.fork (.fork (leaf 4358513) (leaf 43085619283)) (.fork (leaf 58384717) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1049828770395719859609753681960)) (leaf 4440531)) (.fork (leaf 469013799703) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1208304440598833875863278780520)) (leaf 67627280851043)) (.fork (leaf 16079734143533146123) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 130306155323469)) (leaf 53330676293649)) (.fork (leaf 136905775308983) (leaf 4456897))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1105924)) (leaf 54335955)) (.fork (leaf 114912858284177) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 61027123585067)) (leaf 4342049)) (.fork (leaf 48051224604) (leaf 4571545))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 29139004465157)) (leaf 89620063739907)) (.fork (leaf 16079778123998781467) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 56875785)) (leaf 52231030431771)) (.fork (leaf 129207986053219) (leaf 4555189))) (.fork (.fork (leaf 88521357598865) (leaf 117110136316053)) (.fork (leaf 54494462076) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 112705378295821)) (leaf 45501833335)) (.fork (leaf 457201197817) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 66524279119897)) (leaf 139105067180253)) (.fork (leaf 4497955) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 58219437)) (leaf 62128917192777)) (.fork (leaf 88521223381137) (leaf 817101480593356630685620125706))) (.fork (.fork (.fork (leaf 18143082831881) (leaf 1030033818471898054197563752480)) (leaf 68725718491165)) (.fork (leaf 822053845287203943693542785036) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4211019)) (leaf 4588001)) (.fork (leaf 14844279480323) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 110512261243017)) (leaf 4268551)) (.fork (leaf 123710025162959) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 117110136348821)) (leaf 95115071070253)) (.fork (leaf 4227405) (leaf 56335047))) (.fork (.fork (leaf 4276601) (leaf 698225385127853240133640929290)) (.fork (leaf 4497955) (leaf 441898509007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 85222151577731)) (leaf 57088803)) (.fork (leaf 124802288099427) (leaf 16223910910703919227))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 124806046703747)) (leaf 69823350956087)) (.fork (leaf 1223161534422098876556561989742) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4424089)) (leaf 4342043)) (.fork (leaf 1005271995260933923337441165334) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 458677773053)) (leaf 43488321625)) (.fork (leaf 69825364418591) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 140202833862863)) (leaf 136904835801289)) (.fork (leaf 44) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4456857) (leaf 137997098901595)) (leaf 792339655980340863884071403552)) (.fork (leaf 473846227747) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4325715)) (leaf 990414901474535384244131266576)) (.fork (leaf 128108608643271) (leaf 57252663))) (.fork (.fork (leaf 130307497500845) (leaf 4227441)) (.fork (leaf 4506061) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 871548476862227120910641004576)) (leaf 69827243532351)) (.fork (leaf 57662313) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4374829) (leaf 53332555702301)) (leaf 123710025162911)) (.fork (leaf 4506001) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 827006209981051255601953849414)) (leaf 101717107974313)) (.fork (leaf 4374813) (leaf 4505999))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 55531042086981)) (leaf 55024167)) (.fork (leaf 5014110) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 103915728511021)) (leaf 4358525)) (.fork (leaf 4571549) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4374827) (leaf 89619258433539)) (leaf 122606218076311)) (.fork (leaf 69826572574767) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 112707257475149)) (leaf 18144022437905)) (.fork (leaf 1188499817268455153417153937504) (leaf 141304358985967))) (.fork (.fork (leaf 42334217707533) (leaf 475322802985)) (.fork (leaf 4210987) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 139105067032699)) (leaf 52822711)) (.fork (leaf 4210971) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4366867)) (leaf 26939175854089)) (.fork (leaf 53959077) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 141304224686305)) (leaf 469282267927)) (.fork (leaf 4489725) (leaf 4456873))) (.fork (.fork (.fork (leaf 4538769) (leaf 7129)) (leaf 70927023808625)) (.fork (leaf 940910596906454227163330347068) (leaf 16476112489837125755))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 53286355050)) (leaf 106114751766673)) (.fork (leaf 137997233119323) (leaf 133))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 125909316690019)) (leaf 87421577486363)) (.fork (leaf 665) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 990414902064898750246649167888)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4588027) (leaf 53188935))) (.fork (.fork (leaf 123709622493337) (leaf 5021748)) (.fork (leaf 4456887) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 67627415068771)) (leaf 4555181)) (.fork (leaf 55528894341157) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 138005287166179)) (leaf 455590388467)) (.fork (leaf 140204713140347) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 4571575)) (leaf 140204578889919)) (.fork (leaf 53332555767837) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 138003542139035)) (leaf 1109271653573446052925511303232)) (.fork (leaf 68726792233005) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4538849)) (leaf 72022507970563)) (.fork (leaf 53008689) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 1228113899115955198962762645616)) (leaf 41877512257)) (.fork (leaf 4342093) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 121510330736797)) (leaf 4571537)) (.fork (leaf 18143888236565) (leaf 62127843418185))) (.fork (.fork (leaf 4292909) (leaf 138001260044443)) (.fork (leaf 1015176725534081272640691126410) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 139103322218709)) (leaf 67627146567723)) (.fork (leaf 44535388905489) (leaf 4276579))) (.fork (.fork (.fork (leaf 4292893) (leaf 4260167)) (leaf 4456865)) (.fork (leaf 4424129) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4260159)) (leaf 1188499817268446144018875940960)) (.fork (leaf 128106594902153) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 33538661785629)) (leaf 136905641074869)) (.fork (leaf 434515632827) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 97318390276241)) (leaf 45631544647683)) (.fork (leaf 4522451) (leaf 478410187567))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 34637770743847)) (leaf 58384669)) (.fork (leaf 52883652708) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 72018481422339)) (leaf 1049843277800734667185996464168)) (.fork (leaf 110511187435657) (leaf 120406925860891))) (.fork (.fork (leaf 4489697) (leaf 8246941245443)) (.fork (leaf 40134925950981) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 57990033)) (leaf 639)) (.fork (leaf 4530727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4506057)) (leaf 470758843163)) (.fork (leaf 138003407855771) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4563499)) (leaf 134705544077493)) (.fork (leaf 464449839883) (leaf 51272843340))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 841863304062557166928214392852)) (leaf 58384727)) (.fork (leaf 99517413531813) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 454113813233)) (leaf 47833655336967)) (.fork (leaf 35737416622125) (leaf 39192829977))) (.fork (.fork (.fork (leaf 122) (leaf 56515293)) (leaf 4506089)) (.fork (leaf 4309265) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 141304358904033)) (leaf 467402990357)) (.fork (leaf 11545476112387) (leaf 55810695))) (.fork (.fork (leaf 53330676293661) (leaf 55777923)) (.fork (leaf 1247920940039705215139034103928) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 26)) (leaf 124808194449539)) (.fork (leaf 141304224751841) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 53598585) (leaf 26940249612297)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 105014032031887)) (leaf 822024830477183337389646970892)) (.fork (leaf 58022805) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4571585) (leaf 54499815)) (leaf 476799378221)) (.fork (leaf 138004481663099) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 127007486189767)) (leaf 123705863954577)) (.fork (leaf 990414902064898750246514917392) (leaf 4227345))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 47380054034)) (leaf 16476099295160590435)) (.fork (leaf 101716973658265) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 46734412161093)) (leaf 56892171)) (.fork (leaf 137997098901619) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 22541129293831) (leaf 4424117)) (.fork (leaf 457066963705) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 57072417)) (leaf 58006419)) (.fork (leaf 647) (leaf 58384695))) (.fork (.fork (.fork (leaf 4563499) (leaf 53762445)) (leaf 4473301)) (.fork (leaf 58384761) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 70927023808609)) (leaf 58383297)) (.fork (leaf 22541129293829) (leaf 463107498759))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 103916265447477)) (leaf 52228882915351)) (.fork (leaf 141304358772929) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 87421577420827)) (leaf 114912724066449)) (.fork (leaf 4972718) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4538779) (leaf 112713163448397)) (leaf 55433817)) (.fork (leaf 121509793341517) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 4440501)) (leaf 4325755)) (.fork (leaf 4227417) (leaf 5014111))) (.fork (.fork (leaf 72022507954179) (leaf 15935667331822084195)) (.fork (leaf 4587977) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 24 7 (by decide))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 53332690001999)) (leaf 123710025179351)) (.fork (leaf 70927023349823) (leaf 56711925))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4268551)) (leaf 54122937)) (.fork (leaf 56908557) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 673482905652448238364382052364)) (leaf 138004616012003)) (.fork (leaf 641) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 871577492225609516479219892256)) (leaf 440690401997)) (.fork (leaf 767577834835439090877182820374) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 123705863954585)) (leaf 16480616639220310139)) (.fork (leaf 140204578660475) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 476933612333) (leaf 58384705)) (leaf 54680061)) (.fork (leaf 61026049810471) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 1049843277800703140339202981928)) (leaf 137996964552795)) (.fork (leaf 95117218521101) (leaf 26941055115281))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 88521357615255)) (.fork (leaf 123705863938193) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 35738356146207)) (leaf 43432789811215)) (.fork (leaf 575) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4465183)) (leaf 4456945)) (.fork (leaf 101716973494325) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 577)) (leaf 111610833232003)) (.fork (leaf 16228415060087103611) (leaf 138004481400955))) (.fork (.fork (.fork (leaf 807196751205662003570263212038) (leaf 95115071037483)) (leaf 4276563)) (.fork (leaf 4407759) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4358445)) (leaf 121510330736837)) (.fork (leaf 66526426865689) (leaf 4260175))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1129071441495734758279226654792)) (leaf 141304224751809)) (.fork (leaf 86322065793051) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 12644987756547)) (leaf 112707257376845)) (.fork (leaf 931005867408065628105368862776) (leaf 54628696190))) (.fork (.fork (leaf 623) (leaf 4235779)) (.fork (leaf 137997233119347) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 124807791796355)) (leaf 911196408632676376074215096368)) (.fork (leaf 1010214688548219814063071363096) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 69823216607263)) (leaf 871577492225609516479488393296)) (.fork (leaf 583) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 128107668906181)) (leaf 141304224555201)) (.fork (leaf 66527500738601) (leaf 437737251523))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 70926889590881)) (leaf 136904835915977)) (.fork (leaf 24740152582149) (leaf 102814740275227))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 5218508)) (leaf 136904298930377)) (.fork (leaf 1049843277800734667185862017064) (leaf 54483429))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 737863646672391243276268879882)) (leaf 125909315919971)) (.fork (leaf 4440461) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4358443)) (leaf 42336097181701)) (.fork (leaf 70927023825015) (leaf 4334095))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53002939)) (.fork (leaf 53778831) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 56154801)) (leaf 61026049810447)) (.fork (leaf 827006209980988204657079271438) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 57629541)) (leaf 5218380)) (.fork (leaf 4555201) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 85221748859011)) (leaf 85214231765019)) (.fork (leaf 136904298930329) (leaf 792339658304644129070137147424))) (.fork (.fork (.fork (leaf 4424109) (leaf 4489665)) (leaf 54431396159491)) (.fork (leaf 1010224360840251973481320841240) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 123709085556937)) (leaf 4522491)) (.fork (leaf 112713566101581) (leaf 44025258081))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 141303419248833)) (leaf 121510062301261)) (.fork (leaf 123709622493385) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 4522401) (leaf 35736342732825)) (leaf 103915996749877)) (.fork (leaf 138004481728715) (leaf 125906229502117))) (.fork (.fork (leaf 4473237) (leaf 681)) (.fork (leaf 129208120270947) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 35736342749209)) (leaf 138001394393243)) (.fork (leaf 4334095) (leaf 4358465))) (.fork (.fork (.fork (leaf 56679153) (leaf 43433863536647)) (leaf 4440493)) (.fork (leaf 133605897822307) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 445120127705)) (leaf 114912858317001)) (.fork (leaf 123709890896077) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 15940131898786537499) (leaf 53975463)) (leaf 472369652513)) (.fork (leaf 114912724033613) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 119311307448473)) (leaf 46843117578)) (.fork (leaf 50601672770) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 70927023824991)) (leaf 4407803)) (.fork (leaf 635) (leaf 138001528610971)))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 97318389293101)) (leaf 841863303177095435342177665044)) (.fork (leaf 121509793800269) (leaf 4456937))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141304358969537)) (.fork (leaf 569) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4489645)) (leaf 140202833862815)) (.fork (leaf 99515801968661) (leaf 16512158879041675419))) (.fork (.fork (.fork (leaf 435992208065) (leaf 120406926254107)) (leaf 106114751766697)) (.fork (leaf 70926889525345) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 112706183602251)) (leaf 99513654485013)) (.fork (leaf 4522431) (leaf 55417431))) (.fork (.fork (.fork (leaf 53565813) (leaf 4473257)) (leaf 140204578398331)) (.fork (leaf 4301323) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 625)) (leaf 4210999)) (.fork (leaf 15940171481205268579) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 140200551833759)) (leaf 106115691372703)) (.fork (leaf 792339658304644129070137081888) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 86322064891931)) (leaf 70926889394241)) (.fork (leaf 70927023611969) (leaf 43354087511))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 66524279119913)) (.fork (leaf 98) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32426a881107e22b84574812900a2160c3b28bd697bb0f3c5758ae317ad2f6e30b84c717b2009c119810d0a762f3c1ec831706a60fb41488b8f05a12f66413857511121d2c5e64bd7933e00942cb8bd58b5a280c1214bd39392273c4c18bad10d2012c40e874317a30e6c22f4bcf8292104c2ec848b179b0d6c5a481b4979707ec0264bc991d22f125e3c5cb178b1b9c1d94bc39786280c505824315ba251a5e1c5ad15b62b941218a05128d2f065bf8b87177f0f0c54a86f6977b2a5c54e8bbb87862df437b4bb997722d6c5bf884b15320f0a5dcc29114d62a5c4258b8107852ede5da829116aa06d25daca6b036a2d4c4254bb3922a2ec64518baf93160be25d6c64b0aa12eae33084dc97530bf426e4ba78fa213725d2c4ab09b92e8e45284dc9743162426e4b9f8de613725cec3c109b92e6e29184dc9733256426e4b9783d213725cac4dd0d6e05ea5c9c4dd070e05ea5c8c4dd00b205ea5c7c4dd11ba05ea5c6c4dd0b7e05ea5c5c4dd04ae05ea5c4c4dd0e5e05ea5c3c4dd080205ea5c2c4dd017e05ea5c1c4dd101605ea5c0c4dd09c205ea5bfc4dd02fe05ea5bec4dd065605ea5bdc4dd07aa1cb25bcc4dd013a1cb25bbc4dd12561cb25bac4dd0c0a1cb25b9c5490b792dc60e985bc96df0dd42de4b6d808a16f25b5c72d0c8213725b4c72d05de13725b3c72d0f7e13725b2c72d092e13725b1c2d30e592d86396831f07fd2d7e39684d107fd2d76396816d07fd2d6e39688c907fd2d6639685b107fd2d5e396824507fd2d56396871f07fd2d4e39683ef07fd2d4639680b107fd2d3e396894b07fd2d36396862107fd2d2e39682c307fd2d26396879907fd2d1e26e819101792d1626e833b01792d0e26e801101792d0626e89ab01792cfe396873306512cf6396840706512cee39680c506512ce6396880f06512cde48485bc966b02f42f584dc966702f43af84dc966302f420f84dc965f0aa42de4b2d8f0616f2595c44b0b792ca608885bc964f216c2de4b258a7e16f2591c3550b792c862de802b04a52c7e2de846d04a52c762de812f04a52c6e2de887304a52c6619480890e592c5e19489130e592c5619485f10e592c4e19482850e592c4624480bc961f051c05e4b0d910e02f2585c57301792c2610080bc960f1b4405e4b05874a02f2581c07101792c0647a80bc95ff175c05e4afd8cfe02f257dc31501792be63f980bc95ef0fac05e4af5817a02ac4034af3817a24fc4034af1817a18544034aef817a0ae44034aed817a1e3c4034aeb817a11644034ae9817a04744034ae7817a219c4034ae5817a152c4034ae3817a07544034ae1817a1a944034adf817a0ddc4034add817a011c4034adb817a25e44034ad9817a1cdc1944ad7817a031c1944ad5817a204c1944ad38ce616f2568c3090b792b3e3f085bc959b0ca425b80bc95970ca445780bc95930ca42ca80bc958f0ca408c8000958b0ca42a1800095870ca434f800095830ca41b88000957f0ca44b98000957b0ca431d800095770ca41748000957310cc0bd4ab781ee05ea55ac52902f52ace0d9817a9563257c0bd4aaf859e05ea556c40502f52aae0bd89b909b92aa60bd868709b92a9e190817a954b05ec26b84dc954705ec46884dc954305ec12584dc953f05ec39284dc953b05ec1fb84dc953705ec4a984dc953305ec31284dc952f05ec16384dc952b05ec3cf84dc952705ec3da83fe952305ec24283fe951f05ec44283fe951b0eac1294a8b80f6094a544c90104a52a1e2f28252950b09f41294a838eb2094a540c3ff083605ea53fc3ff01be05ea53ec3ff105605ea53dc3ff0a0605ea53cc4cd07fd29de12083fe94eb1c6c1ff4a7387fe11743964a7187fe153c3964a6f83ae0ffa536c3ff13021cb2535c3ff0c921cb2534c3ff0b021cb2533c3ff04261cb2532c3ff0dca1cb2531c17b0226201a530c17b10ba201a52fc17b0a82201a52ec17b0392201a52dc3ff0b5e000252cc99b04a5295e0a6825294ab22341294a538af2094a528c20904a5293e36b8252949b0ea41294a4b91fa094a524c5e104a5291e13d8252948b1d441294a4384a6016c2de4a4184a6237c2de4a3f8b82094a51ec25304b216f251dc25309c616f251cc253030216f251bc253065a16f251ac253136e16f2519c253016a16f2518c3d104a528be2618806945b22f44034a2b8b4e201a514c3e5100d289e0548806944b24e44034a238c1e201a510c975100d287e31e8806943b0bac4034a1b900e1b6c05e4a19900e01e405e4a17900e23fc05e4a158bc6201a509c8070eae02f2508c80701ba02f2507c8070a0202f2506c807068202f2505c807003202f2504c807132202f2503c807060202f2502c8070faa02f2501c807095e02f2500c80708b600024ffc807024200024fec8070a9a00024fdc25305ae16f24fcc13904a527de43e825293eb15a412949f383e6094a4f8c6c104a527be1c7825293db0004472880693d700042e2880693d30004131880693cf123400049e580e600024f1c8f7000127862ed800093bf197400049dd85f600024edc7cd0001276600084290651275e000883d0651275600080290651274e00086290651274600087a30651273e000846b0651273600088710651272e000855d0651272600081e70651271e00083850651271600080570651270e00088db0651) (q (ReplayFast.packedGroup 6 0x2f1269dcc9d15a60e640cb4d119a221c7269cca8114f629045938a3f14620c7269bc1c3088e1c74699802c9a6b22ec0c54d33984627e452c8a17126601ac0e64d31950229ec5188a45147d34be5408a7d148226344d84d2d93c2225a695c323137d34a63aa80d09a4f32741ce86cd0e6a16ac247802c9a4b32ac53f8a7d0f3a1f1c3b781ed14ae10dc3828a29112d348e6378c9d198a228410d8155005a017c3b7892d0f0a222c690c197104a24dc358849a9a3f34042fd84b101c220bc3ed83c714fe29f405b81e100be07b468ec879045d346e207876e9a330cf41db4d178a5e2f1268ac8bb065d344e26084ea9a231e0430e4d0f8e7e2f12686c2b51a171da40d84d0983621da426c4d07998a078438281ec9a0b0c8c0054d03866611140044d0199f20e345368cff86ba2b1c12f4bf9940628142d689470cea2fe267ec9270a6933e65f583b50c9e07744a685b3031a23340598557130e1ba407384ed10222b845748aed15e233ec1218bdf140a19d44a389270a6a2afc67c4cfb81ce0c2c55d87010cea14d42d68a0b157e251c67cc9cb19ef25940fc4beb8a2e2fac0fc8cf5957e2b0c4e54cf399e633d439681d107fd33d667a84dd08ae05ea67ac3ff0bce05ea679ccf319ea0ffc13f817a99eb13743c5817a99e71cb42a383fe99e30d6c0da888901ad33be6778b8917261bdc55082d099df212c54f8aa50dee2e2c1684ced99da19e42138a6b153e305c143835317720a442c38b8719cd33b64258b5b17022e246768cdf0dee2a5454e8cea99db19e4213821d0b0e0a1c1a98bb899d70f0c1488baf19d30a1c1a94ce799be1bda606cc0d0825339610e828706a60f641b6853b125e212c4d28b8119c7109c2c383c299c328145018aeb15de2bcc57a85ad128e272c40881f912ca14d4493867501ce1ba44c38ac70aae097c059852b119a1afc0644cdf9316196a5d7cbaf02ad2ec65d8808a9577026c55d4bc5842a2f1266ec0851219336e2f7828099b31d842114cd781c620d266ac5110351334e1a5802099a326643374ccf896a0572666c8ad0b25332e11386fe99930f3404c4cc7924217f2662c2970ee9330e21d810099830d7c0194cbf92c218b265ec2d90f5932ee23e813a997321fc2b54cb783ee1b1265ac39500cd32ce065881899630ce40074caf935219ea656c30f0fd132ae45b85a4995308dc3884ca787be0292652c4bb1791328e0b08bc89943166c5e44c9f8e0e2f2264ecbc9076216f264dcbc9010616f259bcb37179132662868bc8992f06945e44c95868e2f22649c01d179132464ca8bc8991f19ac5e44c8d860e2f22645c7df179132262598bc8990f056c5e44c8584ca2f22641cbc90e762f1a640cbc909de2f1a63fcbc9031e2f1a63ecbc9066e2f1a63dcbc9134e2f1a63ccbc90dde16f263bcbc9077616f263ac64b00c531ce4718bc898e3170c5e44c6f84c22f22636c64b133931ae34a8bc698d30da45e34c6780762f1a632c969178d318e31a8bc698c30b845e34c5f978e008c1294a5994b22f1a62ecbc70ce2094a62dc923178d31662ff8bc698af0a645e34c558eee2f1a629c43d178d31460818bc6989f21445e34c4d8a622f1a625c1bd178d31261b08bc6988f2f2433e8bc6988b2f241888bc698871fac5e34c41978e12fc5e44c3f978e05945e44c3d978e22e45e44c3b978e1c4c5e44c3997920f845e34c37978e029c5e44c35978e24d45e44c33978e0ab45e44c31978e08ac1294c2f978e1c0c1294a3194622f1a616cbc7047e2f22615c0ad178d30a64a18bc6984f18645e34c25857a2f1a611c793178d308649085fd0171307e2fd84b10a121b8c108882f026e1f6c42f8c1d878e017a60dcbd7020d30665898b171645305e5d7898b043a196c0ab8a99153e2eea60ac32309312ece5d98baf1316009c28e8287052208740ab865b1779304e3aa8bc714b229545e54c1190fe2f245e38a59150229ec59b856b02d223143358a4116560c7430e8a3113e228fa607c999096a0a5c3378a7f14f619343e2815d0eea0a7c35d89f903fd2fae5f58abb09721f8c493809b0a6a25945e14be386b62f8c0da4c0d891606d2600c82716ae3002605cbaf1316055c143835307b214ec60284c70f22250446182d118122e2c34c86f7125e196c4d28587084d30260cc8b59180f080c0da4c0596b2300e4138c01911206d25ffc9c9139e274c4ea86ac97f72ebc4c58aa1153608740ab865b17752ff655d8a11141e28245fe8a0f14122fcc1218adb15be2fec2d64bfd928e2b7457282430b5a19d404d4bfb939619d40fc8bf9924e2fde29a896497eb27940ef4bf395760c2c04d87010cea14d42d6896515ce2fc60fc89ca97df22dc2d28246939723b44e589c3138a21a422f80690815272e5d6881d019a1d0c03488691396117a55ecbaf131608740ab865b17812b061218adb0b592fae3008abb837e1ecc0fc88ed17da2aec4e289cb17d52aee55d826b0d961ecc16e81f9128e01a4560845e95770334205881d175a270c4348abb157a117c4a385cf05ba1b2a5f6c9c7139a2fae4c18bad10d22fa63a1881c97cf28cc4a74be5850e0d4c1ec4be389161d2a5edcbaf13162ecc5ed83ed050e0c5c10e8157179e196c0868bc1046614741484be19392273c3564bdf95c22ba45ea4bd7879e0c2c07386e9130e155c05988cd102a) (ReplayFast.packedGroup 6 0x32408388cd0166155c43689870dd20864073830b178622045f6894712ca14d422089270e0219d46a98cab1aaa14bc42789f31a8e2dcc4f98abf1586272c0fc8ac5128e259429a89270cea0c2c38084690ab62a0453d8cc5043605540c988a101d6017c3b7802d03da102468388a1005a10240aa876f16e627cc64e8a99142e2b6c56985ad1a461c745278b2d1a91293e5068469150229ec39a8c5d14a628fc617869b0d59341e1218a5917f204146838a5911162cb43bf82f313621554698823b063a042428382e49a0f1cd4529839d147e30f40e64d479a8e32ac23486b5150229ec62e8a53147e30bc696824315b616b4506840d0d5a06ec44b4d478e6a351c5b98c9d142e2b6c56983990b5a28346838b15162632745208a4f18320c7428f8c8f126e1a2c65388029a0f341c65884f30e8a1c740168c6f1a4a123c690878500be14f430486ac9a0f32ac44b80ff1361351e1218a0714b2351c2e8871d1922241c6588a5913e62c545898a8114f628fc518831d164a349c4d783e3137e329c4014d479a8e29244d84d5584ce2f126a9cabf1586272c4bd86e3105e1f6c04a8a6d158e097c29586bf17ae041c5c28811019223340598557130e1ba40738bc3027e18746a98cf912f61b8c41787db012a29b4563825f0a5607c4402872b12ae1e842348d010bf612c4284821114fa29ec297884f1aaa2e14408897b0dc620bc3ed809514da2b1c12f852b0d7e032446680b317d60ed4327886d1362213c5688b730a5e2e14408897b0dc620bc3ed809514da2b1c12f852b0d7e032446680b30aae261c37480e706162afc56189cb03f22b145eb8107178622045f6894712ca14d43808beb043233e40f88b17162632745408a7b1a0e213c5c2881112f61b8c41787db012a29b4563825f0a561afc06488cd0166155c4c386e901ce2afc56189cb03f22b145eb8107178622045f6894712ca14d4493867517d608641da864f10da2f4442782c515a22dcc2978b85102225ec371882f0fb602545368ac704be14ac35f80c9119a02cc2ab89870dd2039c1858abf1586272c0fc8ac517ae041c5e1888117da251c4b285350e022fac10c8c9d15b6111c1218a5913f234e460c851f126e26d46538bee97a32fe42d6829517a22c9c697815f0639341e6838adb088e090c5038a5913f21ab46988d39185e0c7460c82f10a3e291c49b87350d06123c5cc4d07909e14bc5c28811105e1f6c04a8a6d158e097c29586bf019223340598557130e1ba40738abf1586272c0fc8ac517ae041c5e1888117da251c4b28535124e19d467c81f1150229ec5fc85ad17a228345208b2b0d5a1cd461789f718ba28fa6aac02d1aaa341c5208b2b165e1cd43b785851a51341e0168ad116e62e14408882f0fb602545368ac704be14ac35f80c9119a02cc2ab89870dd2039c55f8ac3139607e45628bd7020e2f0c4408bed128e259429a89270cea0c2c380844117d6086467c81f1162a2c4c46c82510e56255c3d0846903ca327454c8c190a3e03c449b823b0d1610442fa8d0708d2156c52c89f91a6634c438e831d0f622892683c24315b616b4683871d1a76033c1cc8b73193a320c6168c73108204dc66e844d01b20d243368a2b135a0a3461d89ba9a7734ec04f8d429aab2e1440886e3105e1f6c04a8a6d158e097c29586bf019223340598beb076a193c43689b09aa7099c5e24d51991e324418e89310e392f56085809f17a9353e5298a3e9a9b34ac42a4d2d94a632ac503839d1a5a1ab26a4cc190a3e03c449b823b0d0617d46a44d4b865e049c4354d4988122dcc64e8cb9091e1c242d58c7f1081351e51f8897185e27843564d0798de0a8c69d4a25992a200a5cccc8f0b552f465c28811105e1f6c04a8a6d158e097c29586bf019223340598557130e1ba4073830b157e2b0c4e581f9158a2f5c0838bc311022fb44a389650a6a1c0412183d708122b445b98cf903e2327454c8c1901e208ec20885f51a76320c420848f1a871cd45238d429a3f34042fd84b101c233140f08d1f123e07b26a1cb85102220bc3ed809514da2b1c12f852b0d7e032446680b30aae261c37480e706162afc56189cb03f22b145eb8107178622045f6894712ca14d4380824319f207c468085fb060a1cd46a18acf15b62fac5c28811105e1f6c04a8a6d158e097c29586bf019223340598557130e086418e8cf903e21cd462e86e901ce2f5c64e8d010bf612c40708305153229fc53e85350882249c33a85ad106e2f445b98b9b17322db435d876f1a8a00b41eb8a2507ae28345058acf18ba2a0453d8c3718aa314c51f80910e3a27dc1578c6f0d5a348414a8cc51a3d28960ec855301b6289440f8a2901221c741578c6f1a0e34825e8cacf18ba2c545898c9d1832147c078893704761a2c20885f517a22b3c62e8c9d07ae09a40cb8c8318de210438e8cdd18a6207c3574bd1805a09b42a9837f188a31543aa84db012206843b74bed93a22f445f64d4598ba09b43aa837e9a8731740838bc311020c2c55f8ac3139607e45628c9d150229f46288d3113d227ec22f839b17da251c4b285350882249c380867504862b6c2d6883703b2154c6588a250d22207c0cd802d0e3a057c1348c6f0d5a065c4fb84110d7608ec5b980f118312f0e185863106ca14d449387010cea2f0a6a0c62302dd34fe1338d3d909e))) (q (q (ReplayFast.packedGroup 6 0x21bc64e8d971116328c42080f3085a0ac449b80c1056a1ac46c68db90dea013a59fc25f18022cfa6c9c0fd0dd2159c4c387391b2611925f1cced16a22d645f14dfd8fb60f1a6fdc3170d020fb401683790396225409b4d7594b2285c6ba4da599ae36926fcc441183e1c726fbcbcf17b2369c6e682d09b5336a404a4d758ab611a46ba4df58dee37ce3e586f09be32a3c54880049bdf035c2fd8ded918612c415d85090c8a01fa6cbcc9d0dc622544bd81371282365c65186810a4e00b41f1888b051621026f5c3ed06f137a66638d8c9b9b2a745358b8317162e4c1e186f71b9a212a6f3c7911186299c5e68a9d14d62d8c263894105a22e0c5c58b9307861bdc42587cb0d321bc4497883b0fcd2f360cc86d30406035c5e64b63977a109c33c83d9094e29ac5338bd919ca2ede29d8bb6977b129c1de85870f962ef26b1ca59142e2a342d18de5947e07342b086cf08a1371e6678dc717b20db46f2892e9b8f02543ed882f0dc625ec3c888c30332131c3fa8617128200b41bc82d10afa22545a28b831716107409b8dc71b360f0c37b866903621f2c11189370de2017c15a883b04ba21bc1868977054a2d8c6b14de5934a378e2138bbb877a161c3e58bba9ac725b410181b498f331e46b14de199821a8a6efcdb71b6a02543ed882f0dc625ec4a080150d020fb42ec837906b615f444a841d026e19a4111805f00a637564708dd495932b246364ddd94b2285c2a283891ae9372e672829116fe372c6b64ddb99ca0a445db8b7f1b9714ec6e583c29bb31c2c3b74dd781a21dba6c7cb8f1b1e0a426eacc79194a1f646b14dd3812a1f6c41786e312f61e444618b4517062e2c5c983c30dee212c66f8587084e19e41ec853b17b2131c3fa8617005a0de42be88951b36107409b81b10cd224dc11182b500be21bc12e897716c606d444480d716a20d6a6d1c6691b45374611d893a9b9f2d145c18b8b1726371c1e186f710962f646e6ccdf0a76372e2c383d9084e19e26e4cbf917e136e604a87db105e1b8c4bd8941062e1a041f6802d06f215f444a841d026e19a41118db89b8f02543ed882f0dc625ec3c884c70fea185c01683790afa22546cd841d026e06c4334893704460ad46dcc05f04ba36e26e2c6990da5370e1ec853a9b8327246704dbf8ff636f6631809097bf2fac40a84d507e204a40288a030432227c4c380e70aae2aec33a8bdf0165338655f8ce09a0f341c4664dbb993a2102512cc771449369666180431b4a03426bdcbb30b3e35ea6dcc86f039d2f260948051113d2f1e65a8bc69b4b2ac44594b39926e0f8c21684991082320c2f44b3b928225ea59fc4c70c2e0de42be841d0cd22cfc59d8b39012a366c11187db0362017c41789370dc60ad44bd81cf0f2221bc6d24bc7872e1b1c5e38115179136de13a8db5829233b667682331767009c5d98abd050d36ce62485529b63110438e4daf812a1f6c41786e312f6250418b868107da00b41bc857d083a19a4111805f10de01043c482b5056224dc06081b11b1a366e04a87db1b3620ba6d6c6690df5369e04a87db105e1b8c4bd8941062e1a041f6802d06f215f444a841d026e19a46d34dab8afa10726d4c7db098e20bc30b86e306f225ec2be88950f22107409b87f50cd200b46d3c22306de017a6d2c7f50059368e111805e9b430d4c5d880909b3f2504340802c9b3b22ec3be4d9b8afa225420e81370cd2365c111825d00bd366626086429b2f2574641862a9b2b1ce46c9c4d507e136461f8812900a1363e5c18b9307862f964258baf17ca14ea6c6cad9167e2d145bc81829b17035c4614d89982a076a6c3c8cd1b0b1ba40598557130d360e26389409b031d2c2634ced838a043467683d89ad706bc5914d6380c225dc6b186bc9af70db429d8ced0e1535fe5398bb30b3e299c3c888c31afe1e44461819914e62ecc2cf8a67040635ec6768d6b0e1635f26bfcbb5036a35ec5a486d301ae0d6a6bec0d706da22226bdc53b0d322f6438584c70cf225042138d4385a22e0c5c58d429af3335c2074d77909e14bc52c8a1710c21ae46bac1cd11e628fa6b9c5b31ae325340ee8d6f8c9e0ed45f54bb79ada33b41ec81c5176e0a44245874b1ad535b65ad8cf3109535ae5338a6b06b62d2c4254d69905e1f6a6b3cb2904ce1dbc5e28a870a5d3596260817c9a1b34344bb4d638ed20ad26b0c84f04ce2f126afc37f0e69357622281089a832b446a04d5b98ee05da6acc1770639355e5c28b8d1a870f0c37b8cdf0b0d28ae361812701e934ee40881890e721ffa699caa907152fce4108a3b04e12aee55d8bf30cea251c57285ac9a532964614893303992e6667b894697a32b444fb8a7f14f633142b782c508ce00b402f84cf090e11344998137048631cc0cb4d258dd220444c38d498192155c46680b2949f317465882a30aa6314c38e4d238a6a1c041214bdf919a2f7c683c0c91021353e38e80a100bd341668289be9aa729ac6798291182e2a7c54c8ced125e1c2c4d284270be60ef42c383c316fa1bdc6a987ca93df31746178a8114f627bc6a74d47999e0e642048243005a296461486cd03993556664825d10be31c409a4d538e5611a435a8b85102225ec3718d010bf612c4070882f0fb60f1c04a8cf917d60ed43278a8114f629b455f8ac3158a2b1c4e5825f03f214ac35f81f117ae) (ReplayFast.packedGroup 6 0x285c4ed8a59039a1514144879514dd378653d8a81147d371e4ee81a3142e276c52c81cd08a2087c01e85610a8a0a2443183f3141220c428589df185e27244e28a3f090e28cc4a78cc10ee21a8a6b1c267178a213c52c8a171412068c285860913ba276c6538c2f1ac629945358a7b1b8d358e6768d630ee202543ed882f0dc625ec1338bc5109e296450b8a09034620c4285860913ba276c6538c2f1bc236e45338a9d1bce35fc5e7855b100a35d418b81cd1a5228d42178ccf1b9e2f646e682d112820fb43408379005a15f43ae81ed1a1a2dbc5394db984ce2f1442781a30a1627744ed8c2f139236e451a8a8b1bba0a243ca8a6e9b7333b46b18771012a1f6c41786e312f6099c5e2884f14b2285c50481a31062142c30489dd13b6329c6178daf1b72363c1688941098e376c253855b1aea07342178ccf1baa36dc5ac8ced012a1f6c41786e312f628246c782d11282131c6ed84a7100a35ec3048ca7036a122c209831707da0de42be875d03da34345b78ced012a1f6c4178a091b1e0b440da848b08260c5c1f68379112a04dc304857d083a19a4111805f04ba1d740f687c70dc625ec4a084c71bb6129c0bc89df194e30bc703853b07b236fc5d783c31802331c6cb4dbf8cf202543ed882f112a04dc2be841d0cd2088c02f825d14e20a1c1a985f305222de46cd81b1126e0ad44bb8cd3068a36fa6dbc02d0d02104c2458b59036937566768a091b1e0b446bd80950fb6099c5e2884f1392271c2178dd51b6e36d404a87db105e1b8c4bd89411af6005434083ed0bb20de41ad857d112a2d345b8841d0eba04dc148866903da01746528ce50446377c253805f0ede201424f8d7919a631e26eac02d1baa2d4c5aa8a6f179e212c1488795128a14ec5ed8289043e0f641bc85d311a60d4c2be8c21050e1d745d781ed078638145b98c009bab33b404a87db105e1b8c4bd8a091b1e0b444a084c71af6099c5e2884f139229bc5e781b50f2a0c5c245828907da1d2c2e9837906b622546ea8ca5026d36e62ba8413062e358c3b880950fb620bc371897b04ce2f144278a09034620c4285860913ba276c6538c2f1392271c59f8db9141202543ed882f0dc625ec654842f1c1228241338bc5109e02543ed882f0aea104c59f8b8b180a2d644e14e0985a2250460284c69b7335dc6ee8d75122e0a2425388f10e4e001c10e8c21154e0a1c6dc80950fb620bc371897b0f22230c7008c089b730b444a083ed098e1a041bc8827180600b42be88950da62d4c5aa841d0eba04dc42582910cd207b434c8353044624bc385805f134a211c2138db90b0e0ad41e18937193a2dcc6008ca3085a21043b78cdd1979378652c8a17141227744ef89db1392271454685a31bc20732686c0950fb620bc44a81370afa1074334822300be09743e3876f1c0a35e46638cd31a1a366a703cb5f1095381604a87db105e225409b857d083a19a4111805f04ba1f1c3b78d7901a2334c66e89770f120ad430882b1126e0f8c06081b103b6366c02783631b19380e1488d9390960d4c6e14dd596e202543ed882f0afa225420e875d026e19a40f6805d04461f1c02f8dd518f21dbc6698d789b5f285c50489df13b627244e28d29126637862a284510512087c431803d1bc2121a65ec37301a136961f38d6511ad2cfe18b86e312f62d04168894107da1a041bc802d112a13c409b49c397262d1c5a28b43012a1f6c41786e312f61e441338bc5109e131c3fa8617005a0de42be88951b3610743ae813706b206c433481ed056224dc11187c7076e065415a86b100be03a4027825d12ee01bc0094d63812a1f6c41786e312f6099c5e2884f1412068c28589dd13b630bc4e48d63146a29ec5468a8b1bba35d41448de70f2a29ba6b1c267178a213c52c8a171412068c285860913ba276c6538c2f1ac629945358dc69ac702543ed882f0dc625ec1338bc5109e28240d1850b13ba276c6178d631362099c5e2884f14b2285c50181a31062142c3048ca913ba276c65389c5138628cc4a783f30e4209242da8289122e0efc10f85450ba61f7448d86770b6e139c0e68d290792333c2d188bf167e299c54e8be31b9d2cfe1338bc5109e28244e489c718422a9c59f8ced012a1f6c41786e312f628246c782d1128235ec1338bc5109e27244e18b5916be2d840da884b0522122c29d841307b21a041a9802d050e2ebc1e18b7318021dbc0218d791b4a334c65e81b7199636ba59fc9c9167e02543ed882f0dc625ec5048abf15862b1460289cb098e07e430b894106f20b442be8aeb15ea10745fc88110cd2039c37d8d929ac7358c6ba84a71bce372c4ee81a313b630bc2858a091ac602543ed882f0dc625ec1338bc5109e35d46f384a71c0638041688941180a131a701c7911812230a6e3ca8115322a7c6798d75147e0a442538561043e11440e68d291b8d38065c18b8f172637fe1e182911096161c34c8dd3884e2ed64d2892e94e733b45338bcf062e0fb41bc857d083a19a4111805f10de02543ed882f112a04dc12e8bd91b9a2a745488a7319ae30046ea835b0e96122c5da81b50a762d4c37c83d912ee19e43c48611084e0ac41f18d570abe21545cb88fb127a1a5a6e7c0950fb620bc371897b1412131c4a082d11ba6373a600c0950fb620bc18b83ed06f2225409b857d083a19a4111805f04ba)) (q (ReplayFast.packedGroup 6 0xf642fd897b0a6a2f5c576867909621b8c49384411362109c41780e117be1c743b88bbd0fb607b418e8c95100a35d41e3842f00be097424f8da519a6141c68d4ddb826e2a445f18dda99e32d445ac8cf09777129c5dd4bb9951a168c6e34ce5894e0db4672853b125e212c5dc87e7171237d66fa883a9bbb28246e082d11bdf299c5a88b5915220d6c0da838d111237bc67f4dbf84ce2f1442781a30a1627744ed8c2f139236fc51a8a8b1bba0a243ca8a6e9b7f33b45048d631b820b441338bc5109e068c418850b0f020a9c30489dd13be276c6538c2f1392271c6e38ccf126636fc55f8ac3158a2b1c5898b1516322d645af8b611522272c4a3825f036a212c148838d03f214ac2458cff12ca1afc0f884130bf614d45eb8aed062e12c4493844113620fb42848bdf0e3a1dc41bc807f063a191464a82bb1186302434c892f134a109c6f98c051af614ec67283d9094e0d4c4028d75050e10bc5d783c3170a327440880c9119a02cc2ab89870dd2039c5fc8d0916e632746eb88571bee328c5784df7826e225407081ed0f8e37da684c02d0d0225044bd86e3042220bc09b87db18e2328c1e38c851a12017a6f9c5fb0962142403f86450576325426387f5128200b44bd86e3042220bc07081370fb607b463883c70f8e37cc02f873504ba36946698e0714e229644ab81791aea1fec2928c3b0aa5381e2538e0694e724bc4d282909b4b36944bb4dbf9b8e333c6b18781054e18246df8db51b8e24cc6678a091ac637041688267178a213c0d188310a161e04153860913ba276c6538c2f1392271c4ab88051aea29cc6da8933199e28246e082d104ce2f1442789c9138e34346bd8c01199e24cc6868dc104ce2f144278a171392271c55f8ac3158a2b1c5898b1916be2d844e5894704be212c14881f90a5614ec4b286bf07b214d45eb8353124e11041438bdf0e3a2ebc18e8c71078632545c28c9d19462bc46428af70b8e0cf438c4c01826e2afc5618ac5158e2d445af8b611522272c4a3825f06b6212c148838d03f214ac2ec853b19fe259435f831707b217ec29a8bd715da0fb41a984b1124e11044d88379050e2f7c38e8771085e22545d7831d01c20f0c64a81ed170a32745b98dd70f8e204406488cd0166155c4c386e901ce2fe442b8df694e700b455f8ac3158a2b1c5898b1916a22d7c5b08a911396251c12f835b10960a441c681f90a56176467f89650d7e1a042fd853517ae25042588927088225ec2848bdf0e3a1b8c108807f063a20bc09b8645192a1f6c63882bb078e1fd402f8c050a760f641a98287175e29ca6dfc4a7141237041688dbf141237041688267178a213c4e489c7157e2b0c5628ac716262c645af8b611522272c4a3825f10960a441c681f90a56339467f89650d7e30142fd853517ae131c2588927088225042848bdf0e3a25ec03f831d18e21b8c3228c95105e0aec3ed88c3078e302402f8699125e269470384269b7f04dc5b08a9105220e346728cff180a17ec26384b1128214244bd82109c0f161c5394db784be375629586be94e70f0c64e8ca3190a34265158d549bef126c59cc6b11672076a6ebccdd1116375a701cb91172a380a578cc7110ae17a4449815309320ac449b83e3018206c40ed8135059a0e7c6638d8d0a662612686cdc104ce2f1442789c91a1a26c42928af114120b446fb86bf17ae28241688a59138e3014263894112f61b8c41787db157e2b0c5628b13162a2d7c5b089cb128e212c14881f912ca14d422089270e3a2f7c638831d192a2a441c681f119fe17ec1e384b100be142403f86450576230c6048699125e26946f9873506fe154c66e8d7f18aa0f0c5d785f31a1202426fbc137180a2a446edc4c7071a250467f897b0bf6084428484b09aff32745b98ca3108235541458ab18646149a6f9cc95116a2c942f488030f8236a62228002979b325439a8db906fe024466e8d09994220b405d8d091aa9373e5cb855f0f4a0ac445d889302ce17a442b8af6952335cc5618abf139607e4562818d09da233440880b315d2155c5fc89870dd2039a686c9c915da1afc578c52b158e097a576cd6f10da02cc46688150192135440883f115d22bb45788465130e1ba40738bf903f22afc4e54cff939233fa6b1ca59142e068c28589dd13be276c6178d63199a3434664870f039a151408d845105120efc10f879504aa158426f89bb152231ac6f08dce9a1b33b46b180950fb620bc371897b0f22230c1338bc5109e296450b8a090346142c30489dd13b630bc6868a6514d629ec5408a99182e33cc5e78bcd1aea28fc143829112da15841a982a5043e0f641868451107634a46d48da717b20b4429d8df29a1b358c66680950fb620bc371897b04ce2f144278a09034620c4285860913ba276c6178d0d146a2a344798d771bba35d448b8289094e379c2108007154e2ac46d48d7f1bb60b442ba84131b4d34366768d63141218246e385a3126636a46868a671bed343667686091ac6371c49985a3141235fc1688da70826122c5ac81b49b9f27245374df3970633bc6f983c2956333443368ab1034d35fe6d48d8f180936e639a815906fd358e52c8a170346142c4ee89db185e358c38781cd08a2087c2b08de113ba068c50b89db14b2358c38781cd0ab602543ed882f0dc625ec5048dc715162a346f389c913ba) (ReplayFast.packedGroup 6 0x1e04153860913be329c6148a171392271c55f8ac3158a2b1c58a8b5f16c22a446f989cb128e097c1c681f90a5633fc4b286bf03e217ec29a8bd70e6a12c44938441166e14245ef871d00fe0c746488645164a0aec5128325137e000c15883e304761c642af89af0f8216ac3fc8ba116662bdc5cb8b091552349c2bb8905041e1fd43408ccd18e230144a0897b183e37bc5b1ca6517c537be5db884b0a760f646f7825116c62f026f7cdf113762af4632809095e32724578852b158e097a6bbcc69137537fe5c28b91172a37fa578cc2913ea358c1338bc50d7e2bb44d88a4915e2381c253821d185e35dc5408bd7109e14bc5048dc105a21e0415386091956296450b89c7157e2b0c5628b1516322d7c54889cb128e212c1c681f103f237bc67f8965084e17cc2fd853508822ef425889270e3a2f042848bdf07b201fc18e853b0c8a301415d84c70fea230c4a08c0912f61a6437182110e1620bc3ed83c700be28d45948b250ede1cd40aa889712fa245c43081cd199e168c3878bbb183e04dc0728bcc946b325461489f51ac6099c5e28aed1362292470383bd0f962bc46e082a7194e296450b8a25064a26fc00182b107c608ec38c8097135e1f043448a35197236cc6dc8a950dee2e344088af7019235c40c4897f1bad28d661489f51ac6099c5e28e07077a1f2c6e08a170e6a28d454a86f7171a2bdc3e18d08946b2cdc61489f51ac6099c5e28e07094e161c6178d77150228d42978dc10f02329c50b8bbb07862e1457b85391a1216ac5848cdd091e24140168ccd114234a44998daf0e7a20cc4308563084136e665c8c95094e161c5dd83c301ca36e46af809119ba327c306882d01752bc6427852f1956296450b84610582245c10f886106f62bc26f2c6bb18da0e8c5218b22980f301c0cc4bb5884e2ed41b64bbf884e0ef42c387cb177d2f665338a9d17b2355c2138bb693bb215c3c289049bf71a040518235005a37ec4ee4be7995627d46148a59142e30bc4e2873f178a14bc4278d7717ce0fcc14486470a8a2bc26bbc84f0a5e32ac52c8a171aee245c4be8897032613dc6f24c798d32080a6fbcb8d1c0737dc7014ddf8dc603826d9cdb30e6932965ec84c696e30a240038aa69b2f209c2634def95220e3467f85fb0962142403f86450576230c6048699125e2d8433c89a507b20a4429d8dee9b670d346d94c018ee60622686cd57084d381e427852f1956296450b86b50ab62bc644b81930399343e2978d0e9bef0a1c37b8cdf0439374e5c28dd31c05358e6b1852f04ce2f12684cb371a11375e3d587729a1332e429c87f89aeb22d439a4d6d97820f641b6853b125e35b44258d75052133b65338ced062e185c1f684c705a237345ec4df396b2104c5dc81b49a3733244dd4ddd94de2a9c30d8559030933962608186983b33643764d938afa1d740f64abd976217cc5d78abd07860a445c08d929b87370c4254c0d92de22d424d4df98936376e6a585aa9b7f204439c84d49b0702441e18baf0be52ede1b6892f0cf226941ec8bb69ba70f0c5d782869bcf2d7c604884b1bce2a5454b8bc11ba60f64168853b1b05380660284c69bcf1e444618c09094e379c7008dcb05a2360e6028d829b2b014407e81290ace36526e9cb8b171e2e4c37b829110961f2c34c83bd1ba535d64d28b89179f109c37b87cb07792f06253821d050e19e41a9842705220ef42c387cb1781371e6e5857508260c5c30b83ed098e0b444138e010da5358e0d1883113be27d46148a59142e358c38781cd08a2087c01e8dc714f629fc2434dc7939230a40d18a1713ea29646b1870f039a151414487951b8e2a2c4ef811b077e09545378df1999237c26b9c4ed1ae535c60b88d709adf21b46b74bb39766167a5f5c21917d533b66768bce9b6b36d42ec4bb999da122a4eec8571209358e5048d631b820b441338bc5109e068c28589dd13b630bc5dc8a6514d62a0454c8a9f19e634046ba82910bf62eec25884270a12269403f892f0c8a0db415d8cf111852ee65dc8dbf1412358c6e082d10f0218244e489c71bb6299c55f8ac3158a2b1c5488be31396251c12f838d098e07e42958cff1282259435f897b17ae37e26edcced1b7e28246b18dc105a2285c0d187810c12276c4e489c71bb604dc55f8ac3158a2b1c5ac8a911396251c12f838d03f214ac67f89650d7e17ec5eb84b10882142438e821112f625042638c051b96129c2ad8d29181a37ee3408dfb005a20bc3c287db1839376e6768dbf1412358c6e082d1142e068c3c0860913b627244e38abf15862b145638b591522272c4a3825f071a07e42958cff12ca1afc5eb84410e3a217c60f805f12f60f1c4a087db098e20bc6028dcb094e156c6948dfb0826122c0da4dbf9412358c6e082d104ce2f1442781a30a1627744ed8c2f1b7e29945358a8115322a7c6798d011aea0a442fd84b10a1201fc32282bb11862eec21389a5125e0db46784dbf977228246b18dc105a2099c5e2884f0346142c4ee89db185e36fc54e8ddb146a35d45de84270cf20f646728dee9bb736fc5338a091ac637041688ddb194e182415387811ac636fc6ee8d7b14ce28246e082d104ce2f1442781a31062142c4ee89db185e27244e38abf15862b145638b13162a2d7c5488be31396251c12f884b071a131c0fc852b0a7633fc4a089650d7e)))) (q (q (ReplayFast.packedGroup 6 0x28244018325137e0ac41f18719012e157c4d78def0e3a11041e78bd70616039c37489870aae02cc5ee84c70d0230145b1884b146a14ec1ec8d8f073a1b340168d27152a2a5c1488353050e087466f86f717160b441f683790afa107433486fb01fa21ec67f87349b1f2bc404a87db105e1b8c4bd89c9158e097c4e38ac5128e2b0c55f89cb03f225943c082a7194e2c5458988031bde1c742208bdd098e30145af8b63109614ec1ec832505621c6404b89bf07c6076c5eb83cf0616039c37489870aae02cc6f98681146a28246f3855b0d6a2d846b18609195627d46148a59142e07346678d8f152a2a5c2d1823501460a44297802d06a62f14143873f043a292466f88970dee33145c58b8d05a22bdc6d3843f1309363e6148a0915e202543ed882f0dc625ec6f389f5054e329c58a8b1310060c941588719012e26fc1f189af138e2b144a38ac3157e272c0fc89650f0237bc38e844117ae0f3c18580e70dd2261c2ab80b313922b1c12f8bdd098e37cc3408b63146a301418b8d631b1e0b441f683790afa107433486fb01fa21ec6dc8a531c0e099c5e24db98e6a2d7c425853b07b22d8459b85ab0ff2048c5e681231666157c5048de70ab637cc5b08b5f13ea285c1688b971282123c1338681005a2f14694852e9a4f1b34016839d14122f646c782d107da0de42be841d0cd21bec07e887b1a4e1cd45cb8cff966e0e9c2d54a359852282457880950fb620bc371897b1bce156c50b89f514b232c40e68a350b4614bc1338bc4946b32c46028a0915e202543ed882f0dc625ec6f389571be60c5c4e48ac704be2c6458a8d6314b2285c5ec8d8f146a20441688aff16060fb41bc857d083a19a437d80fd0ace21ec39c87ff180233fc5048af1012a1f6c41786e312f636e46f34cff805a1dfc39a8d9f94a636cc5f34bdd9412185c4a0837905a215f457a8bdd083a20443b286690b061bec6ca4def9bde2d8c6f78c051b3e000c11d87c1137e0f8c0ed89af0d1624dc28f834f064a0ac438c8a0915e202543ed882f0dc625ec6f3825115220e3467f8df3062e2d845af8ac51586358c3c0860913be329c4fa8c29142e212c29d83d917b60e7451086cd0102379454a8a9705220d4c143821d19be1bdc5c58b8d05a22bdc4a083ed0d020de4353802d0afa225420e86690446017c6ba89dd026e0b546af4de596be212c602853b07b2282457880950fb620bc371897b1bce09441fe855b1be60c5c4e48ac704be2d8458b8b1315862afc3c0860913be329c65589f51852285c50189c717b2363c51a881105a225041f6868106f200b42be8895083a19a44c986fb044603f402f8d750f0a277409b85e916122c2c6f88c811a120a4439a835310f60a1c0648baf119a0f0c0598557130e1ba40738abb1b5e37925edcb5f1096301429d83d9000608ec3e089bf07c6076c19282b10e32282404a87db105e1b8c4bd8de70ab61ad46f98b61158a2b0c6558a59142e07346678bdb152a2a5c2d1823501460a442978353178a0a1c39f821d1492337c44b86f7198a2e2c5c682d115ee25046d38dfb0d022c2c4c2802c97b7333c602800304761f044df83e303b60c9415887191be60c5c04a87db105e1b8c4bd8a171412363c51a82d112820fb434083790afa225420e86691326088c02f8d75026e1c3c15586bb005a21bc3c289dd161626126afcc6908f200141fc89ba9b5f00b44378d47130935d6638885f0bd12f366c78a95152e1bdc1488cdf1ac30d4c10e82869bdf367c4df83e303b6282457880950fb620bc371897b1bce156c3c887810c12329c26387f50c2e25041bc82d10afa2d045a1841d0cd2088c02f8def0d9a00b43c2898510de35826f7c4c70c2e0de42be841d0cd2088c02f8095132628243ed882f0dc625ec4a082d116862d0444a800304761f044df83e303b61a2c49b81b113ea30a452c8a17039a37bc66887850bd22614638886f026e1c3c35d4d9f94122bc404a87db105e1b8c4bd8de71ac627d46148cb11b3e294c70382671789367e658868b126e06c457886090ab6367c5328be31bde2f346ba4d9f985232c450b89f514b2156c0e6800304761f04345893703620c94158871915220e3467f8df316c22d7c5628ac315e202543ed882f0dc625ec3c08609194e28244258d9f16be212c6148cb1142e27d452c81cd0d1624dc0d8832505621c646f98b61012a1f6c41786e312f6282445a85391bde301429d83d9146a2a5454b80a3052200b41a98681050e250410e82d119be2e2c37b4d9f8e6a2f34602853b07b236e46cf8a95152e0a441a98287043a337c37b8b8b171a0b4457b894115fe37ea6f3cb610f22230c6f38a6514d62a6454f8cf105222eec5da4de78f22379c4614d9f980a37cc50b8a091b1e28d416888571b3d36e66588a1713ea156c694852f04ce2f125e6ccb115862afc4e581f913922b1c12f8ac5012a1f6c41786e312f628242638def0c2e250442b837905a22fe42be8af501ce107440886e90cd2261c37d855701fa02cc43d80c9119928d66028ac515862f6457b8d8f9b9a363a5eccbd91ba537be6148a1713ea29640e68ccf012a1f6c41786e312f61e4450484c70fea185c4a0802d06f20b4469482ab0afa22545a28137083a19a44c982230d76017c6e0c85f1b3532f63b78a8719792bc65788a21073a32c45048dc105a2) (q (ReplayFast.packedGroup 6 0xf8c45d8e0698531e044e38ac5128e2b0c55f89cb03f225941538def063a2bc404a87db105e1b8c4bd89c9158e097c6ca84c7180a2d8c5ec88111be60c5c5048b6116be212c29d83d9179a0b441f683790afa107433486fb01fa159c39c84d507e204a4028889f01ce0c2c1e784410e3a1824111805f0d0234a4366802d0f0a14d44938bdf10f60e7439a8b3714422fe45018abb176e22546f382510ab6277c65389f51852285c6938b1f04ce2f14427886f1a8e373c21f87c3074e2ce40b44dcf8786373c5d78c71050e04dc1a98df10521349e3c089c7158a251c5618abf139607e44b282a71bde0c7457880950fb620bc371897b13922b1c12f8d95098e30145b18bd9102237cc18b8a0916c22d7c425853b07b22f3416883ed06f215f420e86690df603f42b3873909aa0fc40948051113e039c18583cf08821c74304822300be1a0469486cd005a1e1429a892717be21ec1ce873514422fe45db8ca7142e349c34189af065e36bc49b83e311762df421f83a71c0d36be3c089c7158a251c5618abf139607e44b282a71bde0c7457880950fb620bc371897b13922b1c12f8d95098e30145b18bd9102237cc18b8a0916c22d7c425853b07b22f3416883ed06f215f420e86690df603f42b3873909aa0fc40948051113e039c18583cf08821c74304822300be1a0469486cd005a1e1429a892717be21ec1ce8735166e2fe45018abb176e379c2ad8b171626329c65589f5142e0c6c34189af065e0ac449b83e31176157c1a7851f093221ac5cb89dd091e2c2c6d7864d18da2e6c5914b399a961f126a3cb37005a1e04653848f1a8e2ce4016848f1a8e126a703c7af093221ac3e2864d1aea21bc3644d279412212c29d83d9179a0b441f683790afa107433486fb01fa21ec1ce87351a4e34242af8b090562224c4824d2995e202543ed882f0dc625ec5048de71ac627d46148d291482381c1338bc49a5330a45048af1012a1f6c41786e312f6379c2ad8a1713ea29640e68ccf0f02271c562894715862afc4e581f912ca0a9c6f7831d13922b1c12f8d95098e30145b18bd9102237cc18b8b6116be212c29d83d9179a0b441f683790afa107433486fb01fa159c39c84d507e204a4028889f01ce0c2c1e784410e3a14d44938bdf10f61824111805f176e35ec3408d29005a1e147018a5714a61dbc39a896f12a22cdc6fc4e0395e202543ed882f0dc625ec5048c291bce27d46b18e0704ce2f12694ca0915e202543ed882f0dc625ec6f3855b142e27d4694852f04ce2f126ebccb51bad2ede57880950fb620bc371897b158a2724563825f15862afc4e581f9054e37bc18e8d95098e30145b18bd9102215f45db841d1c052ede4e38abf158a251c56189cb03f2259429a8927054e37bc18e8bdf13922b1c12f857d083a19a437d80fd10f61824578822300be02543ed882f112a30a450486e312f6379c2ad8a1713ea296465881cd1b2a131c5b18df30d022fac4c385570166255c58c8b151ac61e0465384d50ffe0fc40948051113e039c1858bf9079e2bfc58184410e3a215c29c802d0e6a0aac529813717ce31c442f8db300fa2edc6004e038e7219a42b386fb01f92f665c68bd9152a2a5c7014bb79126359e19e80969b2b282430b894106f20b442be8aeb15ea10745fc88110cd2039c37d8d95113d37be5048af1012a1f6c41786e312f6379c2348ac3157e272c0fc8df3062e2724563825f16c22d7c5628d6313ea30a452c8c2f1bde29045928de104ce212c5e28e07073a1cd46a484c7180a14ec1ec8d6706f20fb45e682d09acf2d7c6178a5913ea282457880950fb620bc371897b1bce11a46f78a411bc2212c56289c9158e097c5618abf139607e45928c291ac6099c5e28e07073a1cd46a484c7180a14ec1ec8b291af61dbc6b386cd1be61a040168081144232c44278805138e251c4b28b61162a2c4c3c082a70c12329c2be841d0cd21bec11180fd00be21ec4378bd708821c743c28bb7152a2a5c1488353050e2ec410e8cdf0dee2e3440880c9119a02cc2ab89870dd2039c5fc843f167e076c1f189bf11ae334c4168a3509e92cfe50486e312f6379c3468df314b21f144c28cdd167e31a46994bb79bde2c9461489f51ac6282457880950fb620bc371897b1bce29041338bc51c0e0e7439a89c9158e097c2be841d0cd21824111805f158a2b0c55f89cb03f235242638c051af6359c5db8c2f14b211a46f0817916a22c5458982a713be329c6de8ac515862afc4e581f91bde2c9461489f51ac6282457880950fb620bc371897b1bce29041338bc51c0e0e7439a89c9158e097c2be841d0cd21bec07e887b185e29642348de11a92131c6028bd91022032446680b30aae261c37480e717f2271c5018abb0c12088c02f86cd1be61a040168781128e25945eb84410e3a1e1457689b1109e21bc44a8d7b01022884658852f16be212c594880504a2156c5b089df194e26fc00183e30476076c3e08d7513ba04dc5858df10f8a36bc1488cdd078632f46054dbd91ae334c4168be314ce1fec55e8dbc979b2e2c5e64a358cca02426a4ca090c2e25041bc82d10afa2bac57a841d17f2204433480e70df61ba407e898710f635226f7c9c7158a251c5618abf139607e44b28df3062e2724563825f16c22d7c58a8b1315e202543ed882f0dc625ec3c082a7194e) (ReplayFast.packedGroup 6 0xf1c2fd83050962038453f8a7b1a72331468f8a7f14fa3314329846703da017c43c89e1045d347e42786bb178a27e40ff873f1266347c0164d399a722c6458a8b13187a2b4453e8a7b13622cfc4d88a1f123e26c250fca1f19862b4453f8a7d0a5e35f469b831d1a3a0c746618a8114fe29f4005818b07c622ec4df877d13ce20e428c81ad0ede00b402f8b6f0a0e23ec17249e7845e279c43c898d00be292c317876f0a0e356268ecbef0c5e347250fc26717892cfe0f68911167e337450f8cb900ee177c5d7876f01220c74525808f0e8d287e66e8735143e02443a782790ede00b46098c4518a6314438e831d03861ec46a34b3f922224945688cab167e32ac5ea87c31196340c6084b3f8e6a2cfc66689e30e6a291c52c8e031b6607ec477802d055e1c72701c9111956380c04b82b10d0a232c69b8dee93c702444f18bcb119600b4199823b0aaa0bcc66784f1026e30ac6328e071376017c463852f04ce2f1259fc911124a32ac59f8cab13c6232c199823b00121554607802d17961cd43e18c10967f024459f8735148e29643428333056208ec04b85551c0636cc65881fb181e00b259fc8cb1a6e14bc1338bc4987b213c1338bc497632ec430e86bf04862c545898aed08d235f418e8c3d198a086c0aa80eb1142017c3b781ed005a2ca447d85070e2e18dc42a83e3137e329c0bb4c3d848627c435f8a05162a2c4c57686b519f207c46968735187a323c592877f176e26bc1f189bf194e200a61ec02d0d9a24cc61e89b0976314bc1338bc49a5f2c9c18e89b1052a057c6974abb854e182418e84db10060a6c02f4bb5964a0a9c18e4d4f96561cd41338c5d178a349c2974d319b2a323c648831d12621c7251bcb15162626c45208a39146e293c6988a4b148e300418e876f0e6a26bc6a883e3137e136c40185070f62353a5e8cacf19361a0c0048937047620941998bd1194e2fba677ca6b19e60a445528a9917721d2c26387911282230c1688cef01ae2e0c66f88890786161c5da4cfb81ce2f0c4408abf15862b145f68cfb14322aea600ca41148e1cd46a88d949a2f34144014d3994b234e413389f91a2d287e39a8a47195629644f18c55119601340058a1f11de0f8c698871d137e0c746fcc7b1144937be2978dee9c0706244bf8c8d01da10e25e5ca591972291c62a84191795278e65884470386042c016871d0e6a01d46118c5313c531b61fd8c7f11a933865358cf305222a7c54c8a6d17062e2c1e186f719be161c21389a5125e0db444480d711861e444bd86e3105e1f6c04a8ce09b5f32cc3d882a31a8d373e65c8c5d1b9d2ebe655873517aa323c4658d031b292ce642782671789293e04f8735148e20dc5274dcf903e314c2a94d4798ee200c6828bee9a4f30bc4fb8de09a3b017c0d68d1c9c0f33344378785089e1c740488c5b13c632c447785d1194e216439a861d063a2cac6478d9515a234d61978d3517dd278e65789e3051930f652c84690ab627c452481cd187a378269ec73f1a7935f652c89f91a6226c26abcd010bf612c4284807f0c8a29ac6798291154a2a7c54c8af51aae0b4421382bb134a230c4978d7c985311a46f04d2990f61cd25f3c21d0be5365659b85ab02461fe25dbcb37074e1f0c0b44bd999722cdc3fc8351099537ae191880097cb2df45c38b8907862f941484d4986f6376e36782c0981b22d465c8b3712de376c6064bdd87e211926cfcd5d001128ae5158c849adb35b454a8dca9bdf099c5e24bcd9a56076a5c9cb9310962e3c29d8bcd07b1379e57880950fb620bc371897b0f020a9c4fa8a59141230bc4e489c7157e2b0c5628ac716be2d846f989cb128e097c18b81f912ca379c2348def1b3e0e744838de110962f745af884b158a251c5618abf139607e44b28535124e37cc18b8b611412324464a8735063a35245ef84c710f6301407e853b0df60f643348bcd083a0b446f5857c97bb1c7422083cf17ae2f7418584c701ce30145ec853b10220f645e682d107da0de42be841d0cd21bec07e856710f61ce439a84d5176d367e6f78a0915e202543ed882f0dc625ec6f38957138e2b144a38ac3157e272c0fc89651be60c5c4e48ac704be2d845af8d630f020a9c52c8d9f1bde31145048af1012a1f6c41786e312f6379c4ab89c7158a251c5618abf139607e44b28535124e37cc18b89c9158e097c5b08b5f1ac60a9c52c8c911916325418e8beb17be36544c384c70aae30145b180b317b2212c408853b07b22f3416883ed06f215f420e86690df603f42b3887b0e721cd43ff8a530aa606241a68be69b3f1c7422083cf17ae2f7418584c701ce30145b186e917b2212c4c388110a76155c1ec80b3179a0b441f683790afa107433486fb01fa159c43d873909aa1ffc1f8812900a2227c18e8c8f19121cd46cf8188976f323c5e4c3f117920c726f7c9c7158a251c5618abf139607e44b28535124e37cc18b89c9158e097c5b08b5f15e202543ed882f0dc625ec3c082a70c12329c50b8a091bde0c745ef8d95098e1a046028b63109614ec1ec8bd910222f3416883ed06f215f45db841d0cd21bec11180fd00be159c43d873909aa0fc40948051113e039c1858bf9079e110438e8d29073a28843668735005a2cdc3c28c29152a2a5c554829106a60a1c10e8cdf0dee10fc3e183a702d21a0c4d7832f126e))) (q (q (ReplayFast.packedGroup 6 0x2f25e9c0bd029e0ca24eac9d313aa27945e94be193a627545f04d578cf20f645ca8b9115ea30246ab8ae915c22b1c5ff825f16b22b145618a09141e28446ff82430b5a251c6038bf71186160c3c8805112f604a437183f1105e13543ed8815012a37526abca9110960b441c6853b06ba355c2fd8699096224bc28489a500fe0a443228a6719e1354e66982af0f0a1d6a577ccdb04992fc666989029b6332e42d54b4f96ae2d3c6804d17996631dc6558d170ff935ee55f8ac3139607e4562894712ca2c545eb8d7b08820c74512871c97bf2a945518aa115362f7a5fcccdd0db12fb6657820e978731740728a4703b133ee073830b079e041c67d830b079e041c5e18881157e2b0c5628bed15862afc4e581f9158a28144a3896506162fe41e785391b612fb64e58bed128e090c0fc89650c0e36c2579c0e706160f3c0838af3157e2bbc5f84be390b224c43564cf986e6103a6edca4718ba1f4c1b9874703b2376c1d04c03958e2ffc12f8c0301fa2a6c55086fb19f230146a98be299f333e433449ef962a2c4c0d08c9709b535c60648d7099c32b1c5ff825f15862afc4e58ac50a56338435f873517ae2cac08389ef0c393636663880d1b192ce650b81cc9bef2a6454b8a951bed2f465a08b470ef534c63708c7d12092f56658803693cb27944404ded90ae1eac1d74cf1857633c44614c0996b22d44680ca6506b634040da4bbb970e2ef41488ac717fe097c55f8b8d17122ff45dd86bf084e14ac4d28095125e1f6c604882f11861b8c6b9c79112f52ef65638bff04be2e345c58b8914ce29ac5518bbd10960b4440884271ae619e41c683d906ba14ec2fd8cf11bd92ff65fe88111b0e039a693c6e3105d2f1651881de9a9f316462a831d0e6a21ec6bd4a37838e0a9c3564da19b420a426b4c0950dc635a2604c36d18121a644258a6519e12eee54d8aa1177537e66598df89583205426a83f1025201442c18a07141a2b0407386e9130e155c05988cd019220445708ae904862fdc2d649ef806a120409f8bed13cb0d944a34cf9883a131c2be861706f1337e618817913be1fea6a9ca6714ca2f7e6e58b6397ca339a601cac716b22ffc6f9825f062e03f437d8669083a15f41bc861707da131c1688c0316c62e4a5e0cbbd178135ee40a84d507e204a40288bd7020e2b0c5f5889f130e039c2ab8bc3016622044668bed019235ec40a84d507e204a40288abf1586272c0fc8ac5128e259429a892717be227c67d82429af72b844084ce1837221ec5eb8107158e2a4412f8cef8a5607c2536c9870dd136466c8858295830c2c49387010cea2b025fbc765004a1c0429a896503f22afc4e54dff95462a8454d8b8d19ce37fa674cb3719721fe25fdcaa317f633a41484d57958e2ffc604825f11860d7415d85fb0c8a12c403f850895232a446ab4aef95e62bbc5758ae306162f0c5fc888104862fb43808bf7128d350e02a8c3b0f91361e0648d869aaf06346b988cd102202cc57085570486261c3748cfa9a0334045ac8b511aad305e22283329a0334042fd84b10a1201fc322811f0b5213ec1018a6b19e60a4460b828706a60f645528a9f153214ec34c8889125e035c4d288c3084e0aec6a14d579aae204468085fb0962142403f8645154a2a7c5368bb90e962b1c12f8cef12f61b8c108882f0fb6025429586bf17ae032408388cd0166155c4c386e919f6338457182d10576230c3fa80d711120db46bd8d53094e337c37b89570f422b7456f8a6d04be20bc3ed80950a561afc5eb81071022032446680b30aae261c37480e7178622045f6894719362b6c67d8beb1ade35c467c81f11a020f1c55f8b13162a2c5c58c89cb03f204fc4b285350882249c33a85ad141a27941fe895708d227bc56d85ad146e353c56d85ad146e2f146938c5d0e6a2f546988bd116712f162978267178927be30e89ef0e6a187423489ef162a2c4c688860719222ed469889af07c626fc55d49e58d5a27945678d2f1762099c4d88bc5149e292c5228a47109e1dbc18e873500ee2dbc64785ab18321a0c3b4851e97632b6c2d68d2f159e326c5408a7d04ce26c45e28a4f052a213c4c6866302be268465b8837063a062439a8c8f1b2a0c6c34189af056224dc1f180970a3e26fc10684391646136c40180ed16de334c14d890293cb2b6c2d687a10c3a279452489b093cb06ec5408a7d136227944c64ce194da2b1c12f8d57102234042fd84b10a1201fc3228a6b19e60a4460b8aa5153e2ee43a584c7048633841688941057625ec46187f50dc6084406b882f11121f6c1b68d7b012a24bc6a9852b134a129c66f86bf0be6156c23486f717ae032408388cd1ae202cc2ab89870dd22fac0738bc3176237244fa8a59185e3784536825f0a561afc5768bd719f207c45028ae515ce251c53f8abf16262c544e581f912ca11044d88a7b13ea29646178de1148e1cd46a88a411afa34dc18e8c01135e0f8c4df8ca7100529ee2978267178929fe5738abf139604fc30e8a491361372655f8ac3158a37225d8c2430d7e2bb45eb880504a21cac1fe89570f4211a42ad81e519f207c4680882f0fb60f1c04a85fb096203845038a0513062ec44c18a0515862b145638bff1396251c12f813f0a560d9435f8c1a97632b0c56286ad1396251c0fc8bf912ca14d422089270cea2ec4680882f0fb6) (ReplayFast.packedGroup 6 0x36ea760caa90bea36ea6fdcb650f1a37ea75fca170e92369a75eca1701aa369a66aca170822369a5dbccb90efe2eda6bfcaa90b9a35fa56bcad7195a0a4a5bbcad7195a03ea60ecb77183929f653e8cd508a92fd65188cb317e9351652a8cb91a893aee65b80869d73317465c86ae9d6f317465c804c9d6b317465c837e9d67317465c81d89d63317465c855296cf33545b38012998f331c5a284e49d5f32e459b84ca9d5b32e459b88c49d5732dc59986aa9d5332e459b8168959733545b38312995332a4565889c959331dc65988029ab732cc6ad4a0198ee32cc46b4b47996631dc1274cc1996631dc26d4d41965e32ac6a04b3d967a33045a3871494b7296c6638a0112a927ee4fd84450a2a2b2263acc2d064607bc63a4ea78096117c434863114552f76616856518e927be6598b2913dd35c64088d7103112fae4d8831d17ba2faa536c9b117ba29b26b7c9b1016635ba752c31d17d602cc2ab4ea3831220543ff4ea184861c742cb84409d3f090c2cb81069ac335841484d8786b600b43a587f49b6b0d6c1688db51b0d36066c0835a9b17362c1ad49d385a211e44e9894100912a4616884131b0d2cee59d82d093af275c15d82d097af04dc0f68bd7112a03824e7c9cf042204da6efc1ed1bbe2f5a677c25f0e6a33bc5484dad84be36b407e4e9d8b5a039c33a4e9b804a16b26facdf507852f9e5f380909d331a9c23c4e978d76264c04a4dfd80be37f45f44c79909631e40da4bb390961dbc5d9853a9b8b37144254e95911206d25dccbb903693a4e01684130d013a4601688270fe929be367894514dd28fe3678561147d3a3e36783a09d1b1b3c3cd4e8b8ab2186c5374e898ab2078a743c55904412c8e093842b16453a1609389bc9d0711140788b229d0311140694e7f888a15ea73ec4450fdd39ee22286b29cf311141e94c85864601946424e778646083273ac3230fd939ce19187309ce302bc0998a3e967302bc1598b389cdf02bc4a44e6d921621dc51f4d33921611cc6994e6b92161242734c90b03f9399e485861e9ccb13a40fa8c849cc713a43b38b2295ef13a42628af69cc313a44554b97867a157c5cb4e5f867a1c6457b4e5d867a129272dc33d0329396619e80c09caf0cf41e24e558bee1e545374a158bee082c50a4e538bee1c9a728c5f708fd393e2b188611671393638e82290539392e38e83cf088139264a3861d06ca04fa723c76910ea2e5a722c76911ce3212721c7690a3e2c8a720c769047a2bda71fc769080537864e08de09c7b1ea46994e3b8d1a34ca553c0c3154d38e62738aa698870b246214e3783d628fa71ac469147d38ce3c38b389c63151459c4e2f8ab62ce2716c493142938ae0988b969c530b2c5cb4e2788de2e5a712c3911909388e41f8b229c43230457b4e1f8fce24ba70ec1991185386e3ed80949c33205426a4e1781ce0c2a70ac3cf020d2fae4c38bea975b12045d64a2b91022eb61cd8bac99933324515813493bb32bc4ee4bb198ca2ec266fca8514e210d46338cde9aeb32bc6ba4d77999235da665cccb0a41384e66480049c23335c4b54e0f99ae1a5a706ccd70c6d382e668804e938733441794e09999a08e2702ccab09a5308665588ca9bf7290c4324d5f999a08126f2ccb1097932d665a884c97b7336c2504db9999211c26d3cc9b032d33fe66d87289b1f33243d34abd999204d2605ccc9059932f6668864c9b7b33443e24a35995e0eba607ccd10935381e6688984979732fc4bb4db3995e17a2701ccdb1311278e65a813c9823336c2dc4baf99b602ea6acccb11345279e65887e49a3b33444cb4a1f995e0a3259fccd10a1d30f666883489a3f336c17b4d3999b61952600ccd701a134de66b84f49afb33443364d5199a2007a53dccd70e8d29fe53887fa95db32ac44b4de195561daa661ccc30e09355e66b803e95ab32ac0b74d2f98ba34ba6d8cb371b612f0e65c8bc29a9f300c6a74b3994b22ce25e2ccb3178934266488d089b2b32e46ca4a2599662892609ccb9182531b666d8c6c9a6332bc6984c7595aa31d2699cc5f1a65350e66d8d4299db33244048c4109bd2fce66b8bf29bf32c9c6fc4dc799da371a4f2cd5713c9374e6fb8dd297fb30bc5fe4dcd952e37325e9cbd306f930be6178de1017a0bb426e4de19bc205ec1d684dc9bc3201c1a180bc985f30bc6f08807003602f26f0c17b0dba1372617c0bd0c7e13724facb37192236c26e4ccd705c93066661891f10f206b42cc4a4f826e22544174bb19992231c20a89ba9a5f32e402682170aa52aee669875a976b32d43b94d11965e188c5688bee980b32d421c4ac195821afc29589e49be737cc18b8c090c2e0fb426382d117263012678c3230df9375641b8a471b9d2fde23c882f0d4e1b8a4e2ccc301d12a460c688cd0166155c4c386e901ce0c2c1e78a909b0f0c5c1f64ac19582361c5794ac195ea20424ebc64513a701fc4e7c50917af12c42fd8be997d20e3401786bf17ae2a460838a9097d30d745f08ac704bd2f0633c8bc1084d2eb65f48bac93ab27544e489cf13a60df2676ca97154633b2603ccf70a6a301c4eb8ac099ef301c67b89d7138a37fa603c9d117a6251a6ffc983139527965ff8ac704bd2f4e5e989e5017a224419449e593ca201c3eb80bc93cb0004454832897a72f4c4f280010b1a0ca24f2c8070606)) (q (ReplayFast.packedGroup 6 0x300461b88431cd93f6e21a8f129c9f1c3c6158e4e9fb323ec4458bbe9faf34145644fd58f62351a7c3cb4116763e1a6f1c4a7033a1f4c6f14fd3951a3d3a7e8c7b11dd13f3e2538a551d6e34bc0ce8de29f9b1d344638cec9f9706743e98b709f931e5c7438a1e9e0b333c1348ce3151a3c127e3cacf1b5d3f166b082ff09fe3bc27e1cc6f055e34827e0ca4d18a234ba7dfc74115a634827decd61029601dc7b54fbb98fa3b2a7dccd610bbe15dc7b54fb7982a3bea7dacc9f1d993ece63f8db09f633b2c6398a4e9f5f369c2184fad8ee22bb27d5c60b151a263c7d54fa99f5235827d5cc611c753ea613c82071ed53e967d28d609f4f303c6dd886a9f1727e47c54fa5911623ec7b54de1921e0e4c6f04d77918e35da7cfcf9f1ac13e8e6728da718fa36c27d0ca8301f235e27cfc3a7091e3daa7cecc8f1b613e6e0518a851c753e663aa8dd89f2b3e5c2c28f949f2f12b419f8f5e9f2b34746be85c90c163d7a7c9c1251cce17b468e8d7d0b92182c5b84f9194aa1d5475b4f8f948e314c75b4d5997b235627c6cb85171a3d827c5cc2b0e1e38ba6a4cb571a923d8a7c4cc2314753e1e66784f11c5e30ac4e74f8582163bda7c1cc531c953e060ce8f5e9eff2f7c5c98b3a9efb386c59d8d269ef71a846004f7997062e2c5df4a398b4628e27bbc3dd1eeb31a471d4f73971a2e147b64a39984627e47174f67951a38ea517c9571ec228bc74d8d231ece3ad475c8a39187238ba7b8ceb7149a36fc5e44ab992ae2e2c5c18f6115713dbe5c58b831edb35847b5cf6b19d5360e6c18be71ed72a546734f69933e3a847258a031d3528ee4fc89331c5d2ae67b38eb51d7228e45238c391c5e24cc6874f679ec2255c7b38f6111b2255c4fc89331c5e35446208c3915723adc6738a3b1e9e338a7b3cd0f148e039475b8ce7187630e467180a31c5e28f471d4f65884a35127b1ca47106e3ad2517cf6111b2255c6a885c9145e339c75a8eb919c628ec61d8e3a9ec313fc17f8f5f99ce338a7aec6a11af13d6e304853d14553d664168c769eaf129c27f82ff1bc53b5e76684d9175d392672489c7139a274476b4f5594ce361e5dc8d8696bb299c63ccbb91b012d5e52480ff15d9387670e8b4f16ae2d7463c4f53969236027a8c2df073e382a7a7c60b09fe38ea7a6cc971981278e4d089e29e972d545dc4f49869a3aca7a3c57517be29945dc8b491b692e7e5cf8ba71385307e5d58ba11385394e5758ae9172d296e591818a9dbb385c7738cfd1c963a744778edc96c71f4c0ce8b629abf37f4693861716760de45608dab1b45384e68d8e131abe0fe41738e5314b5357e68d8e1307f2357a5f4cc1f17d13d165398dc49e87293c6fe4f418b9230f279fcaf11a593cf634d87810d593cee58a868b194e2b2279ccad31d953cde6958e229bdb0abc4bf80ed04f23c6c6b3889302ea37b46418aee9e6b391426c8aee9dc7385c67e840d073a3b8a799cae915c2374e206839d1e5937de5c68b851bee3c446e94f3195d22b845028f2f94163cb674d8d229e572e345c28bbe9e53307467f4f279c2a267c74d8a031d3d3c964e389cd13063a9a4ebcd7313ae349c70d8ac09e47212453f4f2192ae2a3430584831c7630ec75b4d338b4634ca78fce1919fa3a945e48d071c2e2b845748d2314063a7278ecc6b14fd37ce30b8df317be380278dcb19162a03b46024f19867e38ea78bcd3f007237ba5dfc4a7177d3c565ac8b5114ce3c4e74a8d8a9e23338c54e8ce69e1f2ef47488f0b17be2cea786cca717dd3c2e5ac8bb91d253c265708e171a0e3612773cabf19ee3b9c4e389cd1d4d3a467488b591d292f966048b6116be2f946e180171b413c1e70e8c0916b22d7c63c4bbd97fe2afc6b989d71a4e2ff470d8efc977730245b08b5916be255c5dd8bbd13ae38747828a7318f13c164ab84a71cde338c5f3801718c238f25bbcc6f15b62fb45bb8efa998f34f401c8d0e9db32d645af8e1d154a3b6463c4b7996f2331a76cced915462a8454d8e1f14e62dfc5c38df49e073bbc4cf8a11141e28247738f019c963a8456d8e9a9dff298c52e8a87090d3b965088ee51dcd3bf65638db69df731bc6d94ef99ac23bc67788cea9def28247778a11141e3a6c6918ee69deb2a8454d8ef397ce360c778cb7d19cd3b9e5628ee6985f30bc7728d851a0e300c6944eef985e1d946c88eed9806159c6df4eeb985e28445048c0319ea159c7248dbf1d3e36443b2899e9dd331bc5938ad3144a36bc345856f1d953b9e5cc8cf49dcb33f45078a091c2e3b8e76e8e9c9dc3323c5644edf95b63a6c7258c6f17da36cc5bbc91d16ed3b7656d8d229db7284c50886ac9db32a8454d84a71bc536963b28a0f1d3638545088e4919e931de65f8c771b49348650b8c9b1a412eb6025845f10d2251c30e82290ef21a3c5d64d47964e32cc6a34c0d965a33446064a2b8096117c434894706ca28aa76bc04b08be21a430e8035175937b66578c8b1bd936be5938c951b5d3b5662e8cb9069a154a696c9f1140a34b26ddcaa9024e24646dd4a33946602bc0b9894e9da728cc48588cf129d369e50b84e904e6369a768ca330bee0fcc4a74ecf9466158c390894e9d9b2aa43b4842d1b753b2e50b8769104a369a53fcc3102f229fa764ca330492253a763caa901e636ea762caa9051636ea761caa9011a) (ReplayFast.packedGroup 6 0x357c5f4825d12c6141c0958c76a023324480889631b521f046ba50619a0e35ba82fcf1f1dcd41766838d6e9cd32b442338e0493931d546a84aa593ee2a9455185850eaa3bfc171836b1cd2272282dcc491da9381e0828d311b12381a82cccdd1afd3ece6728fb31d99415e6278d70a0ab33346be5053951638d259acb31166a220c0a18e42a0a3291c5494abd9b06315475b8d2f1579413e5228c51106e3ac2676ca5d14c2333442f8ced149d3dee5438a4b1ef541366508c0a9f5b29240758faca09732cc6288f70a09334146ad4e558a0e356a4e4c9c9150e161469b84351ca9411e54385851801411640b8b3e9b1b161469b4fcb948e33141fa83831bb2377c5438fcb1ef538ae4378785116a381a792c7851c0d370670d8a4f1b5637046d14faf91422bb26aacad318de23ac7d78d54a0832b4c8204ebd925a3af25b5c68b1e4a2daa75ec7851d792dd65248837081a3ac2820c9cf17d241025b5c68b1a5636a45b58b751c5536566488d949e232e246ee8b7d094e372c54c8ce2952f2a5c7884b63833a2d8c6714ebf99ba2b4c5c08aa907322ecc75f80db0fa636ec64f8ef2957b005c7af504191d63eda5b2cb6f16ca3fba6b6c40d16ad3f7e1b68fdf1b97372c54b8d6c9fbf2a7c5e78fde972b2e545c28ddd208237da72cc9b51a161a1472c8db99b72363455e4fa1964e042c6478d949bbb0db433c8dc31fbf29ac6798a729bcf2f2464a8fd497e7292c5df88051f2e128c5f94b9394923b9c5ab8aed1d3627846918de717253cbe60185671a4e2bd46df8d910eca3c9c6b98f0716c230247bf8f1514e62efc35a8ee7158a2afc30b8379198a3cbc6938d731e0e2d8478a8a73177e201435a8ee710de04ac7488dd91cd63e5c7ef4f2f9abe14f43048f2f198a29246938d731e0e2d8478a8a73177e20146048bff16b22d447f98ddd1d221f1c6c986a11f423a546c54f2f9bb21e747488e6b172627a44f88f2f1eb53d767ae8d929cd71d143668f2c972729247738aed16ae27ac74d86ad140a348a789c28f1e2537765248bbf100a195c7cb8bf39a6e2fcc5428a8306e63772625cc4b17252fe615181c31ded2f565ea8bf91cd6110a7face1b1a4e35cc6d58cc50c46194c2338dd91b26368c52586a11fe9410e72185371b91330e662812b093e37646618d929b9b10247da4fbf98de3efa5c9c8b117892e3e5c78b8b17060db45c98dcd14e6410654c8a9f1ebd2bd657a8ae115d23bdc59d4fdf94923314095849f1bb2364c3b886a11fbd3f5e77390331d36348c5028a0717c540ce5058a0d17c5395e72b8d6720653e662338ad116c23b644ab8bfb162a3e647eb8d4716023bda5ccce9b11de348a56ecb13162e3274792cb731c853bae64d8b13162e2dcc80f8e8319063b027cccc9b15a23c1c5898b15162e18bc23390391a8e1a2c65883d71c863e3c7488b6f1f3140c61a690309f0b027c7c24da5958a369456d8eea9dab0d347928ed49d7b2b4c3a08fb798de3edc75e4adf95be2b745cc89caa07f400459d8d2515e535666ac8ce89beb32745b98e829faf2b44233862f1fae2b5270fcb151b52329c7704e29991e38a26e5cbc1094e0db46e18dcb1c3e2e045c48a9d1be935b62538d6ca07b2d9470849e3989a0c644f1503b8e820f5c7dd4e299c523b8281ccac91c530a6c6604fbb97de351c7dd89b4a06b119c81a4da795a6326c5b08b1316be2c5c63988eb203a369c80f8d951c5140de5b08f071e2a29cc64d8b1916262c545648d470d162be41eb8e451d22036403a89cf19422f9a81acc8f0c5e351a819cc05176a024c56b50319bb2036c759502f9406341c7738d851d3a33f2816cad1058a16745f7502b95a208c48138c1719220024674502999c6005c5f34a2b88920f6c51550179416405a813c46717dd275672689d51b6e38646c88765204a285c7b48ee6a04b3b9c7258f091d41408e7f78dd8a0432d845898b5f162e324459b901318de2b4c303901d1b2a407c7148da71e2e398a80fcad307322dcc591cb231d7d40765698b13162e2cdc00486831d063c5c765501b9c2a3a7c7848bff1b6d40660ce8d0c96f733f46038d071e3e361451b8a0b1d392dd65ba8b7b1c493fbe5b78fee9fff2b4c496874110de3ffa80bcd07202b361474e50139a4a40125b2ce430a6d2dae5b58b651c8540464b18ee0a01f31c40e58db2a01b3c1c6048b6116be2f046e18f151d223d5c5394a9398923b526ebcb19162a375a65ecdbd053e32f2547ca8f1526310a5f2cc0916be370c5b08d611b422f940ac8ce6a0172fd41ed86aca0132c6458a8ae9196e0d346b887ab19162ed2803cea11dcd401670b8d231dcd3f8664a8fe09e4b1a447594b999e4a2e62801cc1b17c236da800cd251dc93c06777899f141e28247804fff99a21e146378d209ffb1db47fdca8b14fd3fe61558e2e9fef2a2c78e4ff59f423c4a69acb2b13ea0b6c69a4ff381f23c4a7f8ca4f1c35367e5968c8f0a0e367c6d84fef8256141c6e44fed895a0dcc6004feb8bba229c68e4fe9961227726cfcd9f1b9130363c28c0c9fcf19946754c35986e30d471a4f7597823dd46754fe5854237227f1cc511d6d3f863d88d169fbf300451e8aec99871dc43508cc2967327e45238eb71d6a30ec61c80e5167238c45b88e3d951a38f2699cd331c653f766f18a5518ba399c7348fcf1d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc7728bfd1dfa386c6938af51b7e36446d28a6d1dce329c50d8a5f14ba2afc5fe8bff1dfa386c6938b61177a3b6446c8ee51806159c6df8a11142628dc5e48f3d1e023ccc6d58ac51dde267c5048adb1d3e3d6c6d18b3f185e294c64a89f3100a1cac1fe86b515463c1c5398bfb17be298c58a8d51165234fc6ec8cc3150e055477f8cbb13be3b6c4f08aed09063a443c28c7719a620b469b80db1de935467738ca71436297c52e8abf17fa2ffc77e8e1b1a4e2d845de8ed911b23b9460185671b7e28445098a3717923cf47808f331b562b14777899f14122b6c74f8f5b1b462cfc617872b12ae36145fd8bdf14c634fc58a8a251b521f046b282a108c6294c64a8f071806159c6618d511d22215c3c289dd16161eac6de8d3b19ba408a817cbff205e2bac5748b3b1a4e386c6db9061158a2ffc8178aeb1676349c70d8db7180e35a455f8ac3139639245748adb20263d6c6af8a3720be3f746f78ca715e21ad446c880520e22bac59d8ae913ae30245b08b5916be2c5429c8b251c52404480d868b064a34ac6d489cf1a32396c4d787c11b2a34244fa8d3f1c8e2c345848b1119ba052c56e8d3116ce050c1378ccd12e227144e98ddf01d63dec5d98e91089a4112838ccef20e22ca469f903f1e7e341c6c24f3f92ae1ad45248aeb1676349c70d8adb15d227cc4eb8ee7200a3b8c7d68f8b15263cfc6ef8be91ae2331445087ab1d22215c7c38e06a0e32b6c82f8c9515d2404c6578d7b12ae292456d8ae91dce341c6c290051dc63e2c54989cf17d235c4638907095e329245628bff15d62cec6938e1b1b6e301c6b48abf15d22b6c8098f5b1abe28dc82f8fdd195e37bc4f989d71e0e329c7738c0916c22c545e08dcb1e2a341c5398d85200a2bc435689e11fb22ffc5758b3b1a4e386c6db8def13e6275c58a897d142a33bc29c8b2520223fa44e78e910d9a393a7ecce131d22215c3c2901b19de3b8c6968fad198a05546ef8dd9020a2ca47ec8bcd1af5408e6248f489aa322842418d5119ba1d548114b3f962a14e45928e29203634ac6d48f0f135e1f044508d0913ea2c2466e8d31199a2cfa799cee71426284479e8f011dca300c2b38dbf146e2f245b08a1b177a3b6446c8abf17fa2ffc77e8e1b1a4e2fec7778a5d141e297c6538ac51b563bdc74d8e151eb6368c7998c6f1936325450d8b13162a2c5c3038b251c5234fc569901d1b2a2daa799cc2f1e6632545de8f07165234fc6ec8ebd02aa3c3c24189c89e67325446c8d27162a28943458f331a7d3cbe3c28e909e67326c5de8f0716262c5c5698ebd1c863c3c5b788a1090627246ec503f98122d7c5d98d0702aa36148028af11a59406e5928fe89c2727cc45086cd15d940be5618abf13962b146b48e491fba38646c8876513ae3b9c67e8bff205e2b8457a89e51e56384c80d8d270d6a255c6af8e1b1b6e3c7c64a903f15c2384c7738bff15ea349c70d8db71e3e2d845c68b951e2a3dcc5c28b331bde27cc7838ca7162a292479989f3162a2c947148d2b135e33a45ec8cb11d2222845c94f3399de3ccc55e8b93105a22840aa8a011d2237646b287b916520a847f78d3ea07f29b4839502f95862afc4e58ac51ad239247ee8def1c3236443b2902f1c36349c81f8b3b15c62bcc79586b512ae384c5e48a6d1a7e349c59d8ae32036357c5b089d718123dfc78a8f6f17162e0c5a18b411e5e292464a8e1316c2275c7838f1514e627cc6538ee718062c546e989f313ae3b9c58a8b251c5230346b28b9308c639ac8324dd39a52374c55e8b930c1a20b4450815518ee28047488dd90c6635943dc8b291fc940be5618abf13962b146b48e4917fe36dc82e8bff1fba2b046db902f20d23b9c5bd8ac519fa405c6b48abf180e3d6c6af9003164a408469f500399de329c8018b3b1bde275c6a48d3f04a2255c35a8ca71dce33f480b8b7b180e28dc6af900313e6275c6048b5f162a41d464a8caf13e633f46838d851d3a3b8c5ab8b75114205540c989ad187630e462a8bb31be235d283ace911142120c5ab8e9d1a0e36126a4cbff1b6e40bc5608ee719fa37bc6838d851a922c948108d3e9a933a74677840d1812372c4f98e91201a22846a450739d3a280c802501b8c1214f48364e13854e071c8364df19be2384a801cc951d7a34fa6b4cd6915d63df48014d699c3236443b2899f1e4e2b8c50b8b3b1ad2406a7eecee717fe3f745758ae915b62cec6938e1b1b6e301c8098f3d20c53f7670c8d910eca267c5b88ae315c22cec6b48ee719fa2ffc6db89d5180e405c79e4b719dce3da43c0869b20d92f365e68dbc942b294c5748adb202627cc6038a1913ae3c1c6048b610d6a191c354897d094e2f046e58e671e2a285451b8a73073a417c7278a93192a273c6b88c7116e22f9c08b907113de376454381551fb941c63d583251b52359c3e08dd7160628d25b8cc551a5e3adc00b8b709fd3324481c89631a5636a44d787c11fd23422809ca052025303664889d71e0e3314450821b02aa3a446af8c0d1bb141be57a903ea0db3b9c7bc8e9b1a462814835ca070d593de65058a0d0d593866601856717fe38646db8e1b1a4e2bd46df4f2b93ae3c1c6048bff16c2372c78a8a731e563de459d8d271c3636dc834d02f2025419e6398ca11c4941967158e909a97352c4e150639c96349470b4d75939e) (q (ReplayFast.packedGroup 6 0x357c7738cfd15c2405c7be902f180e35a45628b15157e37bc7e88a2b167d3f461518fd09c7b3df481782a3159e31bc64d8b13162a2c5c5a88def05b638f45938df91b5e3ba46fd4e3d9a7e2cfc71e8957205e3df416d82a318de2b848378d271c362b044eb8bff16262c5c6f7902119de31445269041163e2cbc82e8b9b1d7a3ffc6458cdd1e9235c25cdcae11dce33f45cd8a4d18a230245ac8b5f16a2413c41b826d1d663a446ee8ebf17663d545b14b9b9d3a341c6c24dfb8d1634ac1fa8ecb1c862e6c6fd5041959e326c81389b51d9600e47215021942e2b8459590209c7b34fc7738cfd15c2341c6c28e9d16c2275c7838c091b963c54539902f1efa0b6c1518acf20de2d645a88def1c7a3144526904118fe32646458d551ae2273c0d5900d094e2f9c6328c510f2e39bc744902916fa2f3c0ac89291e26380a806ceb319ba3ffc806504196c2275c7838c091b963c5453984a7197e3af4820900d1d2209b42268eb71cce39bc2f68d33154e338c7a08399199a3eda71eca1715c241bc6938e1b158240bc6558bff19c24084677502997ce3194671902907ba38f2699cc691c793df67738bff1efa2bac5748adb1676349c70d8db7180e418c8098d3317fe3df45758b3b1a4e386c6db8adb1dce2ba48318c0720262f8c82f8ca7205e2c546f7903519de308c69f8b2715b62ba450c8b13162a2c5c5688ad5136a002c695903918f631f463f8e430c6600e472c89cf206e341c6c25037a00a3b747c54c2393ae3c1c6048b611b963c545398d3f164e286456d8ae91dce2c545688ad5136a002c56e8d2b1846325c81c4d339abe043c05086aca06b40d469f4f7d9c3236443b2899f1dce3df470c8d910eca3b9c67e8bff1a66043c050906d15c62b8459d8d271c3636dc60390170d5934ce8178d33167e2c9c6538e191b221d944eb8f071dce30246018bff16c237bc6af903718f631146478eff1b6e34a470d8d271efe2cec78a8ae317062e2c7b78a731e563f744ab8d3d15a23cdc6ec8b991f013bfe6998b3f206e323c6228c7b1abe40bc5938ca71c3236443b289d71e0e35a47738bff16c237bc8378d271c3633bc77f895720d2255c6538ee719fa2b845b28b27159e2b846e78f151e0e3b9c67e8b1508ce40ec74881411a8a349474e4b659a7a375474e8d071b0941a68348b8d13ca2d945ca8d3d1e2a2b4479b8f7313953bfe6998b3f206e323c5ff906f1a4e386c6778c971912311463d8d5f205e2c9c65389d71e0e3b9c67e8c0916c22c546f784a71782372c7958f1515c22b3c6838d7114e6361474e881f09923bfc728881f16c2275c7838c091b963c545398acf1782129c5938b1508ce3cdc81d8dd91d2240347e7858519863e4a728cd3d1baa049416087971ca23a3c7438fcb1866287c6618e9107ae3c147dd4c33986630944f18f78a06f357c8178d33167e329c70c89d718122ffc5b08def0c2e0de481b8db71c36349c7bf8b3b1e2a2b8c5a08b4517062e2c5798f6f1e5634fc46c8b611e0e3c545398b27162a40e4695800b0d16342c6c887651dce300c56890271cae32c45688b611e0e3c545398b271dce2cdc0b18f371d2237647cb8d9b0b0a3e5472d8d7c9caf34a47ee8a6ca06f34fc8378d271c362b048178d33167e2c9c58a90391a5626bc192868b194e275c7838d691c322ffc5b08b19158a2c4c5618b17157e37bc568846715ba351c658903712ae23644028e5712ae40bc2338b1515a2351c6588b2720721a2c56e906f1a4e386c6d48f0717fe2d8458c8b13162e37bc64d8ae12076027c57c8e251e6e390c6778c471486314c6e78f151d223d3c6758f911bb1395e8398e411b0a2ccc5988b8d13ca395c79b8e43172a3a8c3198f15189a3dcc6ec89e119de2f64748905514d940de8178467162a2b446a38cb120de349c70d8b2713ae3c1c7738cfd18122ffc5b08def094e2f046e58f2b206e3c5464d8ae12076027c6838a731e6e3a446778d851bb23d5c2c28c531d3a3e4c7e74e5b9d3624cc6914d19959e027c6a84d339c3236443b28ee719fa2ffc7eb8ae315c22cec6938e1b1b6e301c80b8be29847418c2538ce320522f9c6838a8d18c236148028edd13f2308c2d18d32a0372b4422382c51841404658789c2a0e30b047478d3695e3323c56e8af10d06052c6d84e5382162cdc5688ae915d6391c72989b50d0635ac6748883161a3082578cc8f16b22c545a88add0d161a0c36f8cc11b6215dc5f84ad588ce2b448138b0115a940d6568810b20693df67b489d515c63df27c0ca551a5e3e0475b4fdd98a6255c5238dd51d36348c4778a391a5e3d7a6cdcccd01b2366a82acf970b0a2a1c6598a4b1fda34dc6738cd319c631dc3059054939737644f08b99903e2e624f0ca551a5e406475b4f3796262c5458b8f3696cb255c6298a471baa3a6c69188ef147234bc6864d4596c22c4c58b8eff1d72351466e8fc516ca37626e7cee719fa341c6c28e9d1baa34f440f8c5318122c4c5af8b171dfe373c75c8a5519ba2d945d94eff96322c5455f8cb7035635c46448e57064a40e279bc50716de3cdc6ad4cc396c23c1c78a8a73159e2c9c81b8075192e2f9a81dcacf164e40ea6a8d0351a7d41ce773907319f92cfe70c8ee717fe2f2478f8af31efa36da799cbff1b6e41a26d2ce57038140be601856717fe2afc6f7861706f2) (ReplayFast.packedGroup 6 0x3e8277bceef141e3b9c6d58ef71d36385452e8c2f1e0634fc6378bf91806159c6df8b6114362ef476c812d157e2ff45ff8efd1c36349c7838ee51b0a2fec5ef8a1314222c4c5ac8b15162e2d447e88bc918a229346748da305b641045978a6d1bb23f6c6258bf51a763b6c64589df1d7a2a947874f039e0634fc6d58ef7157e2ff45ff8efd1c362d8450d8bbd1db22fec69389571dce29746178ee51806159c6df8a6117923e446d180a1021e3b6a7c8cb2718a62b3c64d8bbd1e0e2c54233862f20763cdc7878dd902823e42530ca1314222f8a52ecd3f16563e1477b8c9b16c22a8c50d8bbd1e0e29cc5508a9b16262c5c52e8c6f203a407c6ca8f5e94bb2cac6d58bff1f0a3bdc60185671b7e286c5de8ed904a22afc5fe8efd1c363b9452e8a61162a3c0c68c8f03142628445f14d19979234646478da31b4e3f345274d578c462dbc5978ad116b22df456e89b509f214dc6108d5712222b2a746cb071a6127765268c511d663adc4ee8e8c9b0f40146838d84a0e329346288a3118ba255c0968adb15d230245af8ddd1766341c5438d85200a27e46098e3520e229346288b5916a227744ad8bc5086a361a838ceb11d6628745478b62977710fc65e4a59991625fc6eb4cb9868a37226e5c4091f6a1ac46074fe1949a31445188c5d12ae2f0c75b8ce7143a2a3c6b04a5b96e632745688a5b15a940ae5958ad115d22bac5b08b5f05b640ac56a87c3136a2b747234ce19a7e33846af8bff20de2bac59d8d271c3636dc7be902f038635a45898b15162e37bc568905f15b62ba48098c07158a2afc515505fa0be2c9c64a8df90f623f846a3868b1b522c1c4418e430f822fb66408bec9bdb322c6f64e8d83f63a42799cf3320bd338669f902f1efa0b6c5ff906f15d62cec6938e1b1b6e070c4eb8b151bde2b442338ce11d1a2ba48308adb15d2341c6c2900516c23c1c6048dcb1e2a29cc25381c305b632e467185a3151a2efc5268c5115a22f045758b13162e29646ec8b2f16de34444da800b1c86305463d8c8117da36cc3d5860d0f0a35c45dd8ed51d213a366f1905e99c340bc5688f7d05b62d844eb8f071812372c78a8a7317fe41bc5758b3b1a4e386c6558cef19c240ac56a87c3136a2b745df4de3992a351a52cca4d18a228c456d8ae91a0e361480289f914b22d847838c091b963c545398b5916a2378c7ed8e8d182616148384e8d9d22277475982c11d1a3a3c51f8bc506ae29ea4eecae920120d346b38d7111261eac64589dc99732d847838c091b963c545398bc116262d6458b8b5116fa2f3c6ed8cb91add376e5b98c9d15a22cbc52d8d10997303946288cb91bb22a1c7ed8ddaa0df34fc601906f171a34a45ff8db71c36349c59d8ae31e5623645b089d71e0e30247bf8f1514e62e2c5c18b4516823df470c8d910eca40bc7738b151bde185c1bc906d205e2b44601906f171a34a45ff8db71c36349c59d8ae31e56255c5b089d71e0e30247bf8f1514e62bcc5c58b83168a2d0457a8f7d1c3236443b28ee7162a37bc30b8379197e0b6c2338b3f08ce0b6c65f8ad112ae2d847838f1514e63dbc5798b8b17062d145a08ae31b221d945ac8b511aa23c947488b430aaa1ac460b8e791a16409c6888dc1163e37645e88a871fb632ec78e8e951b152cfe59f8c951bf2351c3458cb10b3a342c7488dc11ec23e2c6918e9b1ec629b2836cd5f20da2cfc5938df90f621a2c6958d0b001640b474883b91ec23cb455c8a2f1a4611343058e9b149e338c6388ce70b9234747f58ccd209a360a792cc030ace3b9c7b08f2d20952d0e5a18b411e4935465b08f071e2a29cc6018567196216748258f611d212e3669f8f7d192240bc5958231166e2ffc8378db71c3638645898b15162e37bc5688b8d205e2b445958f7d04622cdc5ff906f1b6e386c6938b3b15c63cac4028b6113ae30247bf8f151ede2d0c5a08f0716262d6458a8b1716a237bc16d8d5108ce409c59f8d35136a344c66e8e4308c6290c5b78e2b1bb23a445288fdb1b192e365c68d5f1a4e2cec5718d910eca41b25c6cb3f1e6737e43d88d470d1638f64418e42a0db11241ed906ca0df34fc5b0906f1a4e386c71e8f3313ae2e345ca8f151ee635a44f28ee71c3236443b28f31170a2cc48398c071efa3c1c8178c0917fe2c4c5ac8b15162e2d445688ff3205e2b445998b6120de349c70d8e3d1e66275c5c68b951e2a3dcc6b489e5170a2cc479589571efa3c1c70c8b13162a2c5c6f782db08ce2af416d8c5d19722d845c68b951e2a3dcc4ab812d20e636443b28f0716b22d445188c51149a3e3480c8b2f14da37645438fdb17ea2f1483689f71d2a38d46c5895b19be376c6865019949a31445188ad118ba32e45b08b8d172a3c547b98b3112ae04b48398d910eca3c1c5898b59162e2d4481389b51c86290c5b78dd91fb62fd45e2906d13ee38d4536895b1d66376c80c4abd967e2c9c64a8df91e6e351c3458dd91962390c52a8abd0c663d627f9cd5f19d22cfc5938df90f621a2c6958e4300162dbc8168dd914da3a447f98bf29e5b09b40fd8f2c9eef2a347bb4ce9958a2afc5154f598c1a3d627c6ca4d18a22e345ca8cb10b3a3adc7c68e90966741bc6938e1b1c7a3ccc5998f7d205e32ac5ff8def19de33841188c9119d200243418d3f182e2c4c5688b35194e2fba71ecd3f1c7a))) (q (q (ReplayFast.packedGroup 6 0x3ef433c4f9d964a3e72714cb251c512f965f28e009dc32c9477050179e62405a4e6cea713992b7e67b8ade9ee72e447b94c439c2a310c74f4f11a05e318462f8e011e2204b45ac8b51146231644fe8bb91b022a241478a9114fe2fd44ef86ac98f324b46378ad30e821f1c76586b113853ce663783991e71338654b8ce11b692d2e8178b4b16a631e2671d02f094e3c44671857514e62d346c04d979b2e40be563902e994b31540ac8bc293a309b40fd814113ff27fc7254ea79c96281450589ff9d42310e56d8e9a9aef0f746bb4b4f8dd634da7aeca4b198a07847ae4d7398aa3aca5a3c963168d3db608289c29e97391c5b98dcc9ff72ab47fd5053994e2b22618cc3120a52a464f689e91c693dae6b0874f0daa3daa4e3ca8b138d2e3e5c78a6715223d2c5dc8b531eda35ca812cb8f1ae52dc66c88b709e4f36447934eed9dda4092803ceed200d275677689d49e8f2e3c7a34f699b223da26dacb8f1b6937666ec8b4e9c9b3bb47264bad9dda2eb257bcb8f15ed38865c78e209cbf2e3c72f4e9b9b223a6a713cb8f1c4d391e5c78e469d3f3bb474f4e41971e390254bcb8f15213a867768ea094e729cc5a74edf9b223b7a7decfbd029601dc54b49fd93fa27fc6214ff793663fda5c7cb8f1c0140062418eb6938f318c147833114fd312e5228c4a9bff39246ff4ff98d9a3fe277ecc6714fd29a60b18db0968f32545a34c1d991a30725efc37314f5275e2c58ce69ff705ac7fd4d2782823e3a791ca8318c63c8a6e2cc930c7236c26eecc030ace37747738c4918a634ec7258d851c2d38765ac8b5116b935ce54885751e8e370a5a7c36d169e2d4c6b98e1d205e3a546cb4b4f9ae638748178d9706da2d3c6e24f31939a36447984eed933e36463b28eed1b2135ce6b98d271c36275c5ef8a691dfa271c8008ea702f6067c4034ea79d4e02f424a88069d4f1374309817a938f40044e38ea709ba0adc0bd4ea7817a1ef440349c782f6141440349cd939a271c4c189d11d4d29a653489d9194933ce5358cf3169e29cc1b64b4f94ca2d3c652cca5205d3bb67768ddd9bba30246fb8e009bbb38045af8ddc9fbf38046048b5f1b8538065638e01205d3d165328a671e8936b66838d2917c236b2788cf111fbd33865a48bb8a05f185c1bc8def157e2ffc8178ce117fa3bf470d8d2715ea34fc60185671b7e3b945368ee71806159c6df8ef71f0a3c045688dab17f23bbc4cf8a0915b63a7c5b08a1b177a3b644028f07157e2ff45ff8efd17f63b945ef8a1314222d6458a8b511fea379c5a88abf17fa2ffc77e8a1b177a3c1c5b08ed9100a2f7c5fd8b591fea2b447738f851e022fe460185671b7e3b9458a82db1bc63b9c7c28f0105b6300c2b38dbf1dee3f546178a4717f22d8450d8bbd1db209444ab812d1e0e2afc5fe8bff1dfa386c7728d8517f62f7c5508a9b141e28246558b1916262d645a88c51152634ec3d58c8b204e2c6c5978dd9150e3f6c5fa8edb13be3a546768d8b1a6229fc78e8f1302a5409e16d8ad116c22c4c5af8b17204e296c3428b971ace29626f1cde31791379e6d18ce91bcd338669f8ce117fe41bc5758b3b1a4e386c6db8f7d205e070c6b48b13162a2c5c6f78ad120be2b440e18b13162a2c5c59b8b2b192240ac6af8f3315d22b6c8098c07158a2afc515505f99de417c5748adb2026301c5758b3b13ae2b1455f8bd512ae04b40e18adb15d22bac7838b6116be0b6c689846705b631444ab8ae915b6404c60381c31e0e2d845898b1716fa2dcc6ed90611e2a2df46288a3118ba30245b08b5f1b862ecc6838d85200a3f8466e87d31afe339c4e78d6118562a3a78acf151d2229346288a3118ba255c0968b5916a22a1c7ed8bf5178a1ab44fb89df1d2a38d46c5895b1e3a3acc82c89ce9d2337646b08d0719ce36147e08bc3200a07ec66e81591d2236843c28dca9a27344c597906120e23c546c390091c8e277466e8e8d15562d847838f1514e629346288ae916b22d447ed8c1301b606746258e911de637b46b84e8d9bb23f147488785087e32f42aa8463182e36647468e68a0130b6c5268c51038626d40a983cb1cd240245838eb11a6207ec7974d1388ce0b6c0e18ae915d62d845af8ad50d0a062c6898d67172e3674231906115d229646b88a4d18a2255c76a8a4d18a228c462e895715b62ba46048b5f1bba341c8048d851d623acc8028a1d19ba2a3c5f28b6317662dbc65c4ed5869a3b547598e9119ba1e145dd4bd59456357a789cc47149e31c47224a9398a2291c1a68c4b1daa2a4c7598fdb1e262f527eacad11b562fe4777899f14122b6c74f8b6114362ef476c88051e0e2afc5fe8bff1dfa2fec7728bdf16b22c545a88a6d192240ac7fa8da31faa284c5088ac5157e28aa7eacfd517913e1669f8ee71806159c6df8ef71f0a30bc55f8bfd17fe3bf46d58a631806159c6df8ee514da2b446298c030ace36fc5b08a1b177a3b644ab8aa31e0e29cc7728d8517f62f7c5098a11148e2f8c5e48b270c5e3e6463d8c89192e3cdc69d90311de9298e6d180a1021e3b6a7c2cd3f1dca28445098bdf14362ef45b08ed9162e2d7c5898a6d17c62f246478b2b1b562ffc7c288050e563c1c55f8bfd1dfa386c5fd8a6314be2d645a88ad118322c5481a8be3179130666d180a11db63fd460c8d9315e224447298c211a06) (ReplayFast.packedGroup 6 0x1dea52bd02f142e3f7c6f983791b563dcc7738cfd1806002466a8c7d18de3aa45638d291b0a306c7768db519ae33d2745c74115a6326c3ce8b6f16262c5c59783d71d06398c2aa82a1173e38426bdcdf306f236ac6bd8d651e460a847458da29e47306c6038ac5157e3d6a6bdcc07194e3cf46bd4b7f87ae30827f3ca451e2133868178b611fbe36846048b5916a22ecc6708b7f1fcd33868178d3f16c23f7c6d08c09176633846f983791b563dcc7918a4b14aa3e7c8178def18122ecc5b08fdf1b42300c2b38f731b7e2f045ac8b1516a229045258a5714a229b45f58e17191e2fc470a800919ea2b445348f0b1f5633ac56e8e289e4737bc5438fdf178220145ac8b511a6e370c7914f9f958e35ba670cb5916a23382534d02f1fbe2d847cf8a689e473c8c5dc8d809c531a2c36f8e2897e3323c5ac8b1516a236a473f8e29998238a45f84ce1977221246c04b1fa05e31fc7ef8b611f3e2cdc6b08b13162e3f5c3bf8b811d5a34fc6f78ce716222a546758b7308123b0454c8e830d62050c4e14fd7a05e323c7ef8c030ace3dcc6df8ee720e63da45e48d911fad371e66e8dc7205e337469f8a69166e2d847ef8d6118122c645898b1f165a2ecc670877f176e3aa46738b11152a162c6758da1193e10246e68ec5190a1ac463a869d197933865b88bfa9b8f29a46d8877f16e22fea59ccb5916a20a3c5f04d1f941a282c64b8be31d4929ae8178a6b1a3e255c7e28b389e8f13f46bb4a978b0a3fb2554d02f1fbe2f044ab8b611f8a31445e14be1977236026dace9d15b64012692cd231806385c6948d249d77226c75d49d7964e2faa7d7c9f31f5d370e69f89ad1bdd2d763a28b56944f3adc5138eb29fe33fc46db4cff813e33fa572c23119fd37fe68f89571ba92b9e4c18ae715ca37fa680cdbf1a3e04b46c28bc9189634ea828cd1f12ae41424e7c44d149d33ce6518b6d025617345a98d5d1d81299e5258a871a6e064c69f4dcd963e37327a1c44f0d3a3d0a764c0cf11f2347267fcb2b1b612e765d78b9d19fd3f2650c83791b563334227869d0f76368c6fe8a4f17ee275461387f718a6375440f8fc89c1b383458f8e0e9d173fbc69f4dcd9b9a34fa614ce8510d52ce60fd8b389a3f2f047ef4aaf97b62abc68f4a8f9946206c7664dad958e3a9270eccaf19f540be70e902e958f2b1c6d649d5958e2752785cf0b205d36066c0902e9b6f2b1c6db4cef958e33ba54ccb731d993be64148d38953f01d44538c6317b53d8e1368f6294d729ac54f8a991df12d2e5a58a8f18523a2c7644b4ba05e2d2c5e08a6719e6273c6c04b818efe1f0c7564b7f96fe2df45c08d0116ba370c6b089d71b412e165c28d3e95ef111c1eb9072970b327c5c28b7308123ed476186b1181e2b0c562844707ae2bda5c7c58f0cce2e046808dc3171e0de45be8b7f16ba35846738bc1100a114c5438cd31b6a199c5c0858f1a02370c2298cd316fe33140aa858517c22aa45be8b811782201454d8cd3152e3d1c6e38ce71772338437c858f151637646cb8f230b1626b469e8a4b17bd2f861bc8be09b6b33e46bc8d3d1b6a40bc4378f0a9b6b295c5f04b8f95362e3c6da4b5d96ba40ba5f0cb811a02370c5e08bb9205e2f846c08e931fee33d45638c1b1b6e386c527881b15421dfc3848f2697f73c9c67a4aa1993e303c23186b119ca3b3458f8dc49c932b1c5438dad1a523a9460d8a511af2055467acabf158a392467a4a9b8cf22a6c5508bfb16fe2e1c7af4b8f8cf22ee454b8bfb16fe2e1c5c74dd99bb238045fd8a96979f3ad45e7895717823f7a5e7cab7084a2a7c62e8d2f188a30dc6298c55179e3b5c5038e6d17653b5e4028aa11a7a343c76b8a9f1a7a343c51e882318022eca76bced7150e411c53d8e351522334c7698e2d153a273276bca9f17652d6e8178a871516360454f8dd916b6380254ed02f153a2a545b08fdf1e1633ac6d084091f520abc5b98c9f1dad2d6e54e8a9517022d6c6754bb396be2d645d94e6d9a1e2a1c61c8d3d13f239b476885d31c6e38c2736cd0f13f22a1c61c8c371a7a39b47388e330ae238de0c98c009d933b2471b4a7196522faa5a4ce0f0f3a34fa5e7cbc11fbd29961578cbd1a7d299e5e08a6714ca2f3a679ccf31782299c5a48a711b862f3e54c8a9f179e338a679cbc114ce33cc5c08b89177d299e8178a6714d62d2c4e78f531b8529ce7078ba71b7933ce6798b5514e52f3e5be8b7f179e29ca5aacb5b16aa370a5c7cb8f15362a847af4b5396da052c5968dc89b2f365c5a98b55175a3d145338da11dea409268dc70f1856346a5d6d02f16aa2d4c5a48d811b6a3d1c5fd89ce99af28345058f3c9f8724b46688fc29dd72b4c1cc8eea9f7f33444968fbe99f3292c66b8cf89e43294c27f8f2097a72f4c4c18bac9ffb318c0b58ffc9ff327c47fc505b948e416a540ca8114653b4e5408ed29da32a047684ecf95023b3a764ca811d912b6656c8ac716f13cc6798901296d32da45668b3c9767365c5d98e949b87365c6e18e949c032ecc2ba49cf9b8615d274cce99139d31de6598c769a433344690501f993a407a68bcb271a2d40ee162903a98671d8c6194fed94963fb27fccc2b1ff129a65958a689c3f2c9470f4fad93e63eb26ebcc8b1bad3fbe5948fee9f370cfc7cd4f19950a3c6278dcc8d1e35408e52390229f7b)) (q (ReplayFast.packedGroup 6 0x3b8c7cf4e7d9cfa2b1c52bcb391bde3b9c67e8d851ade3a944e38e171b6a385452b4f9f9c2a33d252bce0f19e92f968178ce116c23f7c6d08df306f236ac7b98ee719fa300c5f28a57165a2ca45978e7d1f3e37bc5638d291672361460d89c719ea383c6da4a57a05e2d847ef8da11ac2295c5be8ce7114e3c2c6708bc11be60de46d58f7317fe2d645a88f311a0e36dc55d89510f3a368c74b8ffd1772360255dd02f15762f946f983791b562d847ef8f731e622b1c6d08d6114ae2df467388a71e1633845b68cdd1806159c6df8bc1064e34fc2048d65155e40bc66e8a5716c23f7c6d08d6116fa339c4538f0b17ca37cc1bc8dab1ee63cc45638d65158a2b0c6478cc11c821a0c7ce88b51b8d2abe5e48c59155e40bc7ef8f73158a2b0c3bf88b51c823f5c3418dc6955f2c7c00486831a2a3574766886b1b92311c6078cd3199a2aba55dd02f17fe3f7c7b98f311a0e36dc70d8e171576356469f4abba05e385c7ef8f7316c23cc45f28df306f236ac5638da11ac2295c5be8ce7114e3c2c6708b6d193a33745898b1720e61dfc58f80091d0627ec660902f16c23f7c6d08df306f23dcc7988d6114ae2df467388a71e1633745f28dab158e2c7c55d84091a7d27ee391879d13f52c7e6d889f5163d2aee8178b611fbe36846b08a5716fa339c4538f0b19c22db466e8bc1064e3b9c5ac8b5100121a0c68a8d5d1cfe3b344358dc9188e303c6698abb199a1e145578c5b1c9533068178a5716c23f7c6d08d6116fa339c4538f0b17ca37cc1bc8dab1ee63cc4563877f19ba3e7470f80089e6340bc5b08fdf1b42358452b8b7d19ce229c7858ce116da33745ac8d851e6234fc3ce84091aca41cc3bf8cc1205e2d847ef8da11b0a385c70a8d6114ae2df467388a71e1633845898b1715b61dfc8028e0f19ea329c6ed4cc19d4a3e740048d151aba3a044358e11138604145654d658e123baa707ca07140a28da798cf311a7d271e7ef8bc1025a2d645a88ea51a9e29145dc8bf51b02271c7bc4d6b958a2afc7ad4f31a05e2f946018d29180e2ffc6778e1b1b0a385c70a8b611fbe36846b08a5716fa339c4538f0b19c22db466e8df306f22c543ce84091ab23cc48398d6b15a233d47078d65205e2f946018d291e623b9c7ef8c0717fe33bc70d8e1516c236846b08a5716fa339c4538f0b19c22db466e8df306f233048178cd317ca300c6948f311dce3f7c7b98d2517fe33bc70d8b611ac2295c5be8ce719c22db466e8da117820c9c6f98c651702118c3588d991d9a31fc6419063205e30ac6708b611fbe36845e082511be60de46d58d4f0a0e368c5d88deea0c72abc66682770952418c5fb82d5146933065278a8f0d62303c0e58f3d1c9535966e482a10a6e35747308d65151e3b342aa8a4f18fe270c6608b0b16723a92585d02f18ca3f7c5e083271ee637cc58c8b1516162c442998bb517ee35c42548c4e9ad740bc70b8bff17ca33bc70d8d5920e63b9c7ef8f731a4a295c5b08da11ac22df467388a71e161024670879d180634a45b68c9d19ba2f041938df306f22c645898b15162e35ac7418e631ace155476082a1188e31fc6518dc9149e334c82b902f19c2295c5b68cdd16c23f7c6d08d6116fa339c4538f0b0f3a2c4c58b8c9d1cc60a846e484091d063b0463f822d0aaa388c73b8e4317822d645a88cb1160a3e2c79d8e0b0d26223c55d50579386303c5858b11199a2ed482b8aae9c1f3b9c42b8f3d1c952ec63878bb0989f313c5574b81a05e334c5f28c031a52301c5ff8cef16c23f7c6d08d6114ae2df467388a71e1633746708bc1064e37cc1bc8dab158a2afc6078ccd155e353c2838f5b1b4535668178a5716c23f7c6d08d6116fa339c4538f0b081233843ce8b6d193a33745e083271be60de47738b13162e2b4c7758e831cc624b476082a11c96311c6518dc918b6293c6698277155d295e8178be51fbe37cc1bc8dab1ee6295c6ac902f19c22f9452b8f9f1a7a2dbc6878b611fbe3684675898f1e16358454a8ce719ba3dcc5628b1315862c5c5c04d59958e35ba7cfd02f1be60de46d58fdf1ee62cb47cf4c7b9fbe2f045ac8b511ffa2f826bdcb151b52329c6ad4a57a05e33845f28b611fbe36846758fe71cfa263c7858d61152a339c66e8f73158a2c4c5618b171bde34fc5b78b81205e2d847ef8da119c22f947f38e7d19ba37cc1bc8dab1ee6300c5ff8cef158e34a47528c1b14ae2b445698cf51e6235ea52bd02f16c23f7c6d08fe717ca37cc1bc8dab1ee62b1c7528bff19de263c7858ce116de37bc73e8cdd17822c4c5ac8b1716a2295c8178fdf180634a460d8c071be60de46d58f73158e36145ff8cef0f3a2b1458a8abf18f6326c7988ca7159235941508fef1b463d6c67a8af71a8d295e73182a11fde368c7fe8bb91b012e0659b8d951d0600242aa8b811c421c2452b4d95a05e1e745b78fdf1ee62b145618ad115a60d9c6a58e211c82357428d86831c2236545d48fd71ab1365645a8d949a972e0421f877f1a9539f68178df306f236ac7ef8f73165a2ca46d64e7995b6285c7738cfd18061c244968d29180e306c80b8eed1e7a33d252bd02f19c233745b08fdf1ac22a546738da1131e3c2c745874115a6326c3ce8b6f17ca2c4c5ac8b1716a22e7c4e18c0f183e214c52b8e791aba39f473f8e831c1e2da45948abb111e) (ReplayFast.packedGroup 6 0x33ac0fd848304da34148178b611fbe368462a8be51782255c6b08b7d19ce2f0c69e8ce116262c5c6538dda9a0b310c67a4d7da05e33845b08fdf178236847d58ceb16da32745ff8f731442341c6db8e1b1cfa2f9460185671b7e255c6f983791b563b9c5898b15162e35f466680750bba20a46d18a4f194634fc2e68d7f1c96393470b8d05205e3b9c7258e1719c204ac5b68a211cfa2f945b08fdf1b42300c2b38f731b7e2f044ab8df306f236ac62d8ac71f7a3bac6cf8ea11c1e2f22682ccf515a234147418bc91d82412c7de8ac698b731545298eb69aff40bc12e85cd19462d847ef8d6116fa339c64e8a2117ca33845e089571be60de46d58f731806159c58c8b131afe31c47de8cc9158e31146458eb90a2634ea4f5cfdf17821ad47738e4d19ea27cc4508a4916ae2bb44ff89eb1c2535f669f902f16c23f7c6d08d7d18b62f0446c8be51ac23eac6758b7d19ce3d0452b8ee71872348c74d8e9f1442338419389571be60de46d58f731aae40bc7ef8bc111b22f945b08d611b423eac6758b7d19ce295c61c900519c22db45ff8f731442341c6db8c030ace36fc1938df306f236ac7de8d1d198a064c1dc8c3d1b462acc6cf8d4316722f226abcac71d6e3ae45298ab519ea350c6698d569afb40bc52b8fdf17822d846d08be51ac23eac6758b7d19ce30e474f900511b233845b68c9d17fe3dcc5108d071b6e386c73e8df306f236ac5898b17200e34fc6be902f17ca33845b08fdf1b422f044ab8f731806159c5898b1718aa3adc7b88a5319ea1ec46ed4d7d958e3ef44fa80090d063a0c568836719ea3b344508ca3139e35f268ed02f1fbe33845b08fbd1ac22f046d08fab19d62df46738bff1ee628846838db71c362f9419388d91be60de46d58d7d1a3a11345598a4f1a86334c63d8cf31b4530e619388d9126628ec61e8c4118722acc69c4a57a05e3f7c5e088d917ca2d846b08da11f5633ac5be8ce71e8239f47738cfd16262c5c50b8adb1b6a3a6c52b8d3f205e2d847ef8da118b633845b68c9d144239f45f28bc112ae37cc1bc8dab1ee6300c2b38b13162a2c5c5698eeb203e390c7de8c7d0d162b1c8298f7094af392c637901f1a7d3d062e48f410f6e3472510cd6f1b0a385c70a8e7d19c22d847ef8ee719fa288452b8fbd191e288452b8d851b2a401462c8ce116de34fa62ccc5913f6002262ccd851dce33f46ca8db5141a282c5108a57200a1c247ef8ce116c23ef470b8e7d1f3a27d47528be31c95323e7858c8f205e3f7c6708b611f7a385c73e8be51b422f041938d611be63b9c5ac8b5118b23f9c59c8ceb1772329c5be8d8119ce318c54f8bdb1c96333432f8829192238744fa89af182a3bec6988db320e60b546388e98991f3a946478cff162a36a46538ee099ff00247ce8eaf1c3a2c0c72590731d3a33fc5058a0d1e7a33d24fdcb371cfa2c4c58b8e8315a634fa6cacfdf19c22d845108a571f7a2cdc6c28e7d1dce33f45898b59162e280c50b8e9d0efe2c7c0048d151aba3a044358d951fbe33845b08fbd1cfa285c7738cfd1b0a280c74e877f163e002459b8e171c2a2c4c58b872313f633d47418e0f028a35ec7524d959a7e37bc5b78e831c2236541b38f6d159528868178d8517ca2d847ef8da11782255c6b08ee719fa291c62a8eb7144e2f0c6da8ce714422df46758c611bdd2d765ae8db49c2728145248fdf17821ad4709852d1ac61ab24e3cbb91b01350673e8ad115ba26d46708ee719fa3a746538d4094af40bc6c28e7d19c22d847ef8da11dce33f469f8def14ae2b444e3902f19c2188c5688b6f17fe33bc73e8b611fbe36845e08df306f236ac7738cfd16b22c545a88d2514063a7456a8da31ffa2ee46c04d25a05e300c6948c0717fe33bc70b8e7d19c23f7c6f983791b563dcc7738cfd16262c5458b8d251b6a326c7e38e231c9634ac72a8a0b0142043c3564e559b4618bc72a49c79d4a3f9c59c8ceb138e2b746538e9d136a350252bd02f19c234fc5b78c031a52301c5ff8cef1b0a385c70a8e7d16c23f7c6d08df306f236ac67a8a571ab63c8c5028d6b1b46141c8178ce116de385c73e8fdf1ee63b9c67e8b13162e28948178e7d19c23f7c7738b610d9a17447858e4b1f4a2d1c6a68fee944b34946da8c9b15a613cc7118e4b1a562d1a791d02f180634a45ff8cef1c2e37cc1bc8dab1fbe3dcc7738cfd16262c5458b8d251b6a326c5698a0b09e6388c7918e4b1a56368c4b18a249ab7338469f8b6f180634a46038bff19de385c73e8df306f236ac7738cfd1ab634fc6f983791c363f7c5e086b51bde3eb46c982f51c2a36ac7738b15140a35ac7c58d4f1b46293c725850704ba32544b18c769ab736d46ad8a0b0a0e3c8c6d14d5ba05e3f7c7b98ee716262c5458b8d2519362b4c7118ca71a56356a52bca571d4935065898b171bb62c046a050498b46318256ac62f0a0e412456a4c6198c23d9a682c62f0a0e356c6828d1098ef217c63b4d4f940a1e0434d86ac9cfb40bc6708b611fbe36846f983791b563dcc5968b29165e39f48178b611fbe33845968da11652353c5978a4117ca300c2b38f731b7e2f044ab8ee71d6e3cc48178b611fbe33845968da11652353c5e0895714822f945138def1806159c7b98dbf1ac23b9c67e8bc319ce2df46758c611e222a345e48e3b0b4636d2798ca6d1c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f7c5e08ee719fa2d8458c8b131ade3ebc7258d7d205e35bc70b8e151bde34fc658884504b636847ef8bc10c4e07947b98df306f23b9c67e8c0317fe2c645898a39200a36d464d8adb15f22bf46ff8cef1a5235c468f8c4d202e13246198e2519ea287c6508af7001a2b646cd8f0a9afb33ac64e8c9f1cf22bdc7858f89200a36d457c8d1f1c492bfe6d08c8d16322c545818aff176928868178fdf1ee62b145618a211dce385c70e8e4b1c2a37bc6588fdf178233f47c490051b6a027c5058a0d1e7a33d2510cf0b13cf1dfc3848e209cf33b9c70b8faf1c96385467a8e7915b640145038d4e9cf340bc7738e171f5e392c0778fdf1ee633f45628ac31c423a7473c89e69f5f40bc70b8e151bde32c47ef8bc10d6a3dcc7738cfd158a2b0c7d7902f1fbe3dcc5628ac30546070c7104faf99ea29247d78adb10ae2f948024faf9c423a7449680ff1f5e3c2a5f2cf0b140e384a80bcc071dce33f480b8f3c9cf33f7c5e089571baa39e26d0d02f1806159c7ef8f7316c236fc5e089571be60de46d58da117ca28846be8cb116e22b1c62a8eb7148e29b48178ce11e163f7c5e0895716c236845f28d7d196228846f983791b563dcc5b88ac718b6385c57b8f9e99c340bc6708a211be60de46d58b611fbe3dcc5b88ac71b4231546be8cb11782255c5f28eb7148e34f45b78d0f18b639f460185671b7e2c4c58b8fab19d6327455a8e8315a233d470a8a6d1c2d2ad68178ab51442300c2b38b611fbe3dcc5f28da11be60de46d58b71158e31546be8cb11782255c75c8d611d6e291c6878fab19d62df467385131a7610946688d3d196e2c645628ac3162a03bc1128e211bae2bfc6f28bb519123dc46a04ab5a05e2d847ef8bc11b4228846f983791b563dcc5b88ac718aa35f4658895717ca3adc5238d0f1f5633ac5ff8d071b6e386c1938eb91ac22df46738ab51df2293c6518c030ace144c69d8425193a338469e8b6f1cfa3b9c67e8b1916262c5c50b8af915f636d47418f71191238925b8cd3f1afa2dc48178def1fbe33845b08fbd1afa32c45f28da1178223646b08ee71f5633ac5be8ce71a0a30e48178b611fbe2f046d08fab19d633845b78d7d19622ffc7b98a211a0e36dc70d8e7d1be60de46d58ee7199a01d42ee88291b46293c6bf8ec51d4230b451d4c3998723d0468e8d2302163a6a68ed02f1a0a2d847ef8d61178236846f78fab19d62df46738d7d19622f9468e8c3911423a7c67a4b719e161dfc3848163116a2dc45fd4d05a05e2d847ef8d61178236846f78fab19d62df46738ce116de3ef46be8cb117fe3dcc5108d071b6e386c73e8be511b237cc1bc8a1715f2027c7628a4f105234747a088a11a0935f68178fdf1ee62d845108e7d19c237cc1bc8dab16262c5c6be8f0b1f4a41245638b37173e318458f86831a7e2dbc72183671bdd31868178b9f199e35f47858bff1fbe3dcc5b08a211a0e36dc5f28da11be60de46d58bc104d21d046758c611d2d2e7e8178a211be60de46d58b611fbe3dcc6708d7d1e162ffc6838db71b422f045ac8b51173e1e744a88e971b463ff45dc8d80973f40bc5108df306f236ac5b08fdf1ee641245638ce11afa3c2c7d28e7d173e15542318ce5163e3e8c59089fa973f40bc5108df306f236ac5b08fdf1ee641245638ce11afa3c2c7d28bff1a0e36dc70d8e7d17ca35845e08ac515862e7c8178df317fe3f7c7b98b611442341c6db8e1b1afa3c2c6708fa5181e270c20b8bf7199a0de46d59049158e39f45f28da117820c9c54a860319d6350c5b68cd31b920a847d98536973f339c5be8d4b173e307c6758ead00121a0c6ae8e411c2237bc5908f771f6141268178b611fbe368460185671ee636fc5e089571ac241246738ca514da40bc6be8f0b19c22d847ef8da11782255c6b0904919ce329469e879d1f4a39f454a8ceb1dd6102470b90731c2a40448178be516c23f7c6d08bc112ae3b9c7718c5aa02333d45688add136a1ac4808901aa09340bc5ff8fdf1ee62d845108d071b6e386c73e8be519c2368460185671b7e2f044ab8df306f22c4c58b8b7d19d6412463e8d3ea09334ec8118d0f1a7a41246308f7716de333c5918a4e98fb40bc5b08fdf16fa33ac5ff8f731442341c6db8e1b1cfa2f946708da11806159c6df8bc11be60de45898b1716de31f48178b611fbe2df46758da118aa2f9460185671ee636fc5e08957148e3f9c6b98eb7144e32dc7668c8b19122f2476e4ecda05e35f47858ce10f3a2dbc5b08fdf16fa33ac7d28bff1ee628846838db71c3639f45f28da1178237cc1bc8b19162a2afc6f78c611eee333c5278ecd173e270c6078e11087e072c6d24c7d9a1e41246308f77199e293c591ca6d200a326c5698c7316453b3673e8ce116322c542aa84631aba39847088ba3180935f66f78d3f205e3f7c6708b61144237cc1bc8dab1ee635f45638fbd1ac22f046d08fab19d62df46738b6d17fe341c6db8e1b1cfa2f941938c030ace3b346d88c7d1d8a31146438a4f1a7624a477c4ec5993a2c4c58b8ca30b9a3b0c7628e631ce62ac44b38db89df3319477c4ecda05e2c5c6708b611fbe2f046d08fab19d62db45898e7d193a00247418d5d0d063ef45ff8f731442341c6db8e1b1be60de45ac8b5106ce050c7668b531946334c5278ff7138d35f68178d7d16c23f7c5e08da11f56) (ReplayFast.packedGroup 6 0x3ea45e0895718122ffc5af8e39191a279c6028b031c4e2bfc5d98a4b196e27548178da11c7232345628ac31fbe3dcc71089e7180a32dc5b08d611606339c6048fa916be389c57f8bb306e6292c58a822516322b5c65a828319b2285c5e089571be63b9c5fb8bb520a23acc6f08c5313fd2ed68178df31c72368458a8225163232345628ac31fbe3dcc71089e715ae32d41418bf706f2419c5278c0916c23ea45af8c051606389c57f8bb3193e09a47608a4319b22ed45e085bb1b563b9c67e8c0317fe2b1c6778d291b0a306c7848e9d144628a472584f319ea1f3c6658f5d089e368c050847b1ef13d768178da11fbe2d847d48a210d1215545e088051be60de45d78c0f19a63d724eace1b19de27548288c531d65279e8178da1191a326c7ef8f7316c22c645898b5f055e31bc4f38e25193e389a71cd02f176a2b145618fdf1ee6388450b8a210d1237cc1bc8dab1dce33f46018bff1c7240bc6d08fdf16c23ea460185671ee636fc5e086271be60de46d58ee719fa2ffc64c8c9715f23f2474e89ff1b0a34045e48d071a7611d46698335093a36dc1a68bc695f340bc6d08c97193237cc1bc8dab1fbe3dcc7738cfd18062b1c6948d851d4a2be47764e399c7240bc5628ac31fbe3dcc7108a210f8236845e089571806159c6048a4715be10346ee902f15be10347ef8bc112ae37545628ac31ee638846d08b611f522d7c57f8e27189a33d47458d3e9bbb2ecc8289023144e34ec6ee8c511b0a0abc7528e171df638543d88cf49c732b1c6778d291b0a3a7471c8c1b09e640ec67a8acf1be60de46d58b15194e351c05b8da30142043c7bc4e399dda28843e08da1055e329c77d50679936368458c8b1320cd40ee8198ea495ff327c1348afe989b40bc5628ac31fbe3dcc7108da114421f0472682af194e3bea56fd02f158a2b0c7ef8f731c423b9c67e8e9d205e2ffc7ef8f731b0a341c6db8e1b1782255c60185671a76408c1a68a171886288434487c10b2220146f983791b562a6c6048b15157e329c56f856d08ea33d45678c4d1a8e40ec05b87231d2e368c5d98a87033a1f4c7ae8e3901f229ba56fcedf15bd41468178b611fbe35840ce87d31de131368178bff1fbe3dcc5b08d851a0e36dc60185671a7636847d48dbf1782189c6f983791b5634045e48cd3066a12745e3cda3178e113c6264fc9a05e36847ef8b611f52300c2b38f731b7e2f044ab86271be63b9c6ea88371446392c70b8d851a022f2469d8cd3066a12747e48bc7189b33646364bb5a05e2b145618fdf1ee6388450b8da11be60de46d58ee719fa300c5da8c451932323464b8c4d205e3f7c5e089571ee63b9c67e8c030ace41445238eb11a7620dc80a4c4d958e34a46c28ea515f23bb25dad02f158a2b0c7ef8f731c42368451087c1176a0abc6538efa976b40bc5628ac31fbe3dcc7108a211782189c0f28df306f236ac7738cfd18062ffc58a8bb51b0a385c74e8e151c9637fc6778d29189a0afc6028b031d5531366b88c4d202e13246198a1f19ea329c819800d159e3a946d180b71a8d2be68198e9c93cf40bc6d08fdf16c23ea45108555044a3c6c69f8bab19792b5e8178da116c23f7c7b98b5f180a2c0c7138c9f1f521a242c88abf00622b5c3dd8aee980b08942c88da116322c5455f8c04976b40bc11285911b4237cc1bc8dab1fbe3dcc601856716322c5455f8ac720a2291c69d8c05205e2b145618fdf1ee638846d08b611f522f044ab8d6118122d7c65b8eb51606339c71387d3193e09a457f8bb2980b30145da828315ad2bfe5b68ec0960740bc6d08fdf16c23ea45108555044a164458c8b15157e03b45d58d3f196a32f43dd8ad6944340bc2aa82250b22368460185671fbe3dcc5b08dbf1be60de46d58bc118122ffc58c8ac516262d7c5618b15157e32c469f8def144236145368d071b6e386c5818f0b1f522bfc8178b031e163f7c7b98ac51586279a57fcac720a234ec6468aff1c42326c57c8afd125a389464f8ca119d6389c5278f1b01da3ddc5d58cb5033a2b5c5d987bb0f3a382a581d02f1806159c7ef8f7316c236fc5108a6d1b0a37bc6588009044a36846f983791b562f045628ac31f5e2b1c6498fb9160640bc5b08da11fbe28846c28df306f236ac7b982251962300c2b38dbf14da3ebc5638fb919262ffc6838db71c3637bc69f8bc104a2302458c8b13162e326c57c8afb013e181c71289eb188e327c6508ceb149e182c6138f471e32368c5d9834502562dbc596904296073884581810b0a723abc4f58b251f122f2474f870d19e93ebe8178da11fbe2f044ab8b611ac23dcc601856720a2291c7e28d3b1d6a32dc0728f1b19cd28868178def1a7e08946d08df306f236ac5b08fdf1ee62f046048b19158a2c4c5af8ac3162e28847d78c8d15fe388473c902f1fbe3dcc57b8e171c2a33d47738cfd158a2b0c7108e9d125a282c5068f3d1c9539e664d8af915f63c2c7128c47193e33ac713860b1fa63c6c78c8ac717422ea45d98d6f16de39e4597862320793ebe8178e171bde32c46f983791b562d847ef8d611ee62f047738cfd1806159c7d78d3b158e312475c85130356339c74e8db516fa27e467585a3147238bc7258c4110ae3f4c7854eb9a05e385c70a8cb11fbe2f044ab8b611d723ac47e28a531e162bdc67a4fafa05e385c6f78cb11b42)) (q (ReplayFast.packedGroup 6 0x3dcc7108df91d4a385c70a8da11a4e326451086890cb21f045e0812d1be60de46d58b59157e35c46258ca71456334c6d1860d1a6236cc16a8c83173a3ca25adc9b518412a5e5ad8a969fc740bc7ef8bc112ae2d847e281fb1fc52dde6d08d27193228843e08591157e329c5bb4df99bde416c6c28e171c2a2d7467a8d3f205e2c546938df90d162c9c3d88da1193228843e08fdf1ee62b145898ac3162e2b447e88d471a2e38844418b0717da390a7fccff9149e328408b8de896bb3fc471c8f0b1fbe2f0435a8ee719fa22844f98b5d1fe238e45f2505ba05e3fc471c8f0b044a300c2b38fdf1ee62d846df8bc112ae37cc1bc8dab1dce33f4563905b1f8a3ebc69d8f6303f6120c6218db519ea27448178b611c723c2c7ef8fc51fe2291c1128da11782255c6b08c5115523acc6738cb71e3527465e48def1a7e40bc69387b11b42326451082251fbe3dcc5628ac3162a2b447e88d171c422c346eb4d27a05e3fc471c8f0b044a37cc1bc8dab1fbe3dcc7738d2718d22b1c4e88fae9a4f40bc51080091b423f7c7738b611b0a385c70a8e4b1a4e324c7dc8db11f3a2cac752870d19e9349e7738d851c2e392c6938e391e163f7c5e08c0316e634a48338c571d4a2b247c48dee9593301c7738e171c9638545108cfd16262c5458b90051b6a326c5058ca71e7a33d45678b271a8e2b243458d3f1c7a37ba833cb731b0a419c71c8f0b1fbe2f047c48deea0cf40bc7f88e391e1608946d08fdf178207947b98df306f23b9c67e8c0317fe2c6458a90051b6a419c0678dff19de34a470d8a4f01b2309c50f8cad09921fdc5fb8d7098d340bc5ff8fdf1ee62d846838db71c363fc471c8f0b144200246d08bc1100a35846f9837918122b145618c931f7236c47548b2d1bde2ecc2c28a871fda339c5be87c319d638846349067149d349e8178ff11c723c2c7ef8bc112ae2d847e28d2697ef2fdc1418cb496e736146d08c971d4a21645b98ee719fa40cc6da4b73940a281c49886ac9fe338e47858da11fbe2f047738cfd1a1e3fc46228c931932325c5b9902f1806159c7ef8f7316c236fc5e089571be60de46d58ee7158e3f144e88eb7149a2faa5b9cd851d4a385c7258f89206636d27f8d02f1a7a38e47858da11fbe2f044ab8df306f236ac5b08d611ee63b9c6048b1916263fc464e8b7d193e2dcc7128ce7185a285c1cc8c6f1d8233747dc8f6b176631c46c28ac714aa2f3c0a0826d13fd31c68178d0f1c723c2c6048b611fbe36847f88c9f1a7a2dcc61683991d823dac5d985851f7233745898b19193a38946378a1704b631c456c8d6116fa339c4228bc111b2255c6f983791dce33f45ff8e171b6a392c2e480cf1d923d046cd8f6519dd30b68178c7116262c646d08ff1193e32747128c2d1fbe343c71c8f0b001237cc1bc8dab1ee62f045ee8a3b205e3f7c7b98c030ace36fc5364a3b9c2e401470a8a3b03f61b3467a9007205e36847ef8b611f722b92803cac71add31c68178b611fbe35847f88b7d19ce2c4c58c8da1193e32747128d3d16e6343c71c8f0b1ee62f044ab8df306f236ac60490670b9a31c47608d8f19ba3ee47b58e17176636145638a55179e05040fd90069fe340bc69e8d0f1c723c2c510884504b61f046d08c030ace3f7c7b98dbf158a2b0c7f8902f16c23f7c6e28cea9fe33fc465090671c4237a46c78a6d1c2d3fc68178b611fbe33ac6878f731be60de45ff8ff11add363e7ef8bc11dce348c7c48e4a9bd331c451a82d51bd2363c23b8c0a9fe3341c6348ff09b8b40bc6878e391e16368460185671fbe3dcc6df8bc11be60de47738bff1ade29b46838e171b6e386c6348a4f022e419c72590051f1301ac7c44c69a05e38e4785860b144200246f983791b563f7c7b98bc1181231a47bb8fd31e3233745638bb3165a36c271cd02f14421a242aa80091b42300c2b38fdf1ee62d846df8bc1100a3b9c67e8c09158a2d7c5618fa91c72324c6e28f9d1d52290458e8b2d1a7e37bc5d9905d150e33ac71387c3174a2eac7108cbd20ce1d0466682af089e335460f8c83185a33143e38c1119a635e45eb86a117d629b470b8e9d2066392a5ebcfdf178209446f983791b262f5c6bb8dfc9c7340bc6d08fdf16c23ea471c905d1a7d38e68178e3914322b6c6d08fdf16c23ea45108f7316be33ac7138a651d42333434e844f1472346c6f74a3997fe36dc51c8cee9d4340bc6d08a211fbe2d847d48e391ee62d7c713843f0aaa32f469f4a65887e15545324a39a05e3b9c67e8fdf1ee6341c6c28db5178237bc5018e171dba28e47258ee69a373f7c5e082511be60de46d58ee71c36368c52788c71aee31a468d8c271d41417664f8b7308123b0271cd02f1b423f7c5b08fa914423dcc5628ac31c4238e469e8ad30e823354641905d16e63b0282ed02f18122b145618fdf1ee6388471c8d0f1a7a4174776902f1be60de45698a210e8233546398e1b149e30b46d08fdf16c23ea42aa8bc104a236ac57f879d13ce33aa776cbb31be60de45698a210e8233546398e1b149e31bc6168a171b422d847d48555178209446d58ee719fa300c6758f7720a22b1c6948d8518363bb474e8cd719ea0b144f3505da05e3f7c7b98e3917fe36dc82e49e7981e33342278d771b45289e7ef8bc112ae29548288a269c7340bc5628ac31fbe3dcc7108da116c2) (ReplayFast.packedGroup 6 0x3b9c67d902f17de285c04f8d271c3e300c2b38fdf1ee636fc4e6902f1a4e387c60185671fbe3dcc6df8a0d0e1a2f22506ca171dce33f46da8a0b141a3cf24e6ccf51c2a310c70b8a0b141a2f8c5e44cfb99f639344e689ff179233d45068a3697df2fbc6f74ef1a05e2d847ef8d61095a0cfc7784befa05e2fbc5628fdf1ee62d846d08fb9192640745958db10d062b0c56d8e41159e2c5c5898b371a4e3a0c78b8d1510d62dfc1628d3e96ff40bc5628fdf1ee62b0c7208acf1a4e305c5bf8d3f205e270c5628fdf1ee62b0c7208d271cf62d845af8abf1dd6391c4298ca897df40bc5628fdf1ee62d846d08fb9192640745958db10d062b0c56d8e41159e2c5c5898b371a4e3a0c60b8c091e162fbc8178ac51fbe3dcc5b08da11f72324c80e8b2b1b621a0c5618adb1c822b3c58b8b13166e349c7418f171d9631cc6378c83135e37ac73a8c171e1a0fd40a28baf1c1230425f7cbb31e3234f44418ca717dd38263a98e0895b740bc5b08da11fbe3ee4649901d165636c43418c0915b6418480e902f16c236847ef8fb919262cac6d88d1510d62cdc6938c1716262c5c69f8ad1058a406c7418b0f1e2e270a830cf0b1e322ecc8308b6f1a7d41865958b371a4e2c4c58b8e8315a234fa56dd02f14322b6c5958b611b423f7c7dc8c93166e349c60185671ee636fc5e08df306f23b9c67e8c0917fe2c645898b5f162e34f45368ad11c2e36d48308add1d0636dc6758e531486331c5b788831c36168c6a58bb31e160cfc7cd8d8f1eea3c4a729cb2b1ca54076693901d1c3e2c9456d8a191dce33f48358e171b6a38547258a071a9e33d2835d02f1806159c7ef8f731b7e2f2474fcee71d3e1c340e382a7139a41ac4ff4e9f99ea393474f8859126228145038bd2964b40bc6938e1f1806159c7ef8f731b7e2c945e48b2d1d36282c5069033146e393467a4b2d9dce3854725870d19e92c967738cfd1c2e3a7470a8e4b1416283479e8cf4a03b40bc5b08da11fbe3ee460185671ee636fc6048d3f203a385470b8a6d164a40bc70a8e1716c236847ef8fb9165a33c44fa8f391e4d2c965d98b25176e40bc5928a8716c236847ef8fb919262f044028d611ee6300c2b38ad31e723e747548d011132339c54a8cf919d633142c283991f863c2a5dbcf27176e3d2c7da4bb7a05e2d846d08fdf1f72324c7b98c030ace3e74754857f1a0140768178d3f16c236847ef8fb91806159c7b98dbf18122b145618cf5203a29b45db8e45205e2edc5ff8fdf1ee62d846c28d071b6e386c5248da11f72324c5e088051ac237cc1bc8ac515862a1c0aa8fed1e160abc72f8da119b63f7c5e0880518d1397e6738b251af21a846c987c710a631e46de8e5f070139165d98b2d13ea1a0c79c8e40a03b40bc67a8d3f16c236847ef8fb919263dcc6048bff203a341c6db8e1b1c8a2b6c8028e3f1b6229648178b611fbe358467a8e451b42324c7dc8d3f17fe3dcc80e8d071b6e386c56d90051c7e3aa43e18ce7152a33ac5038a0519b637cc1bc8dab1a1635ac7098da306e62e3c54e4d0ba05e2d846d08fdf1f72300c2b38f731b7e3e7451b8bea94b32cb45d94fb59e163c662c28fec964b40bc6938da91b42300c2b38fdf1ee636fc58a8cd315ca2f245928f4c95cb2d645a8843517c12ede8178b611b423f7c7dc8c9319b635847b98c030ace30246788bb302aa3fb47858f4b1f3a3aa45db857f19ce2b946804feda05e2a1c7ef8bc1100a2d846b08b5916a23fb46738b7d19d6182c78c8c6717c133c68178b611b423f7c7dc8b371a4e35746d48f731806159c5898b5f162e2cb45b789ef13ea3a0c34189af06ce050c6788fb51b92391c6698a591a0138fe8178b611b423f7c7dc8c93178237cc1bc8683135e38fc6858c151e963fe47854f4ba05e345443586831b423f7c7b98b6116be3d2a722d02f17fe3f7c7b98b61203a341c6db89f31a7e36847dc8c931806159c6df8ee719fa30248398e9d1e7236c47ce8b2d176605547228a0d14163f7c5e086b51be60de46d58ac5157e2d5c3a28ca71eb63c2c75e8da29c8b38e45f54f39a05e2b4c6378da119262cdc7ef8bc118122d8458c8b131e721a0a80ed02f1a7e2d846d08fdf1f72324c59b8bc118122c645898d6f203a1a0c68a886b1c8a40bc6d08fdf1ee62d845af8adb200a281c7098f4b1e1539168398c6f15a63ce280ed02f16c236847ef8fb91926336c5e088051ac23b9c67e8c091b623e747548b2d1d4a2ecc54381551c723a746da87c3140e339c7098c689e733ce480e8e451d9633ac5968c47199e1d045d98f191e153d2e1578cbd087e3d2a634ccf915cb334c54e4e399416283451b4d27a05e36847ef8b610012349c64c8e391f722b946348d851bde385c5ae8f9e9c7340bc6d08d27193238e47858a21044a3f7c7b98bc118122d8458c8b1316be2c5c82d8d851c2e38546f78b5d19ea388464d8c6f159e2ddc7128cd5188e327c6678f171a7e33ac713856f1e323c6c5d98ba117522cbc81e4e21a05e416c6c28e171c2a37bc5ae8cf51a4e28841128b611fbe35847b98ac516be2b0c7108df91bae296469f8b0d19ce389c5688ff1165e188c56e8b5a9fe33fc471c8f0b1fbe2f044028c0916a22a5c5d94df9a05e300c6f78e391e16416c6c2900512662d847ef8a9b1fe229ac6948bff19de281c5028ac51586))) (q (q (ReplayFast.packedGroup 6 0x37446f983791b5635845e08bff14ea29dc54889fd17c528de5dc8d8097c72f8c51b8b191b922cbc5d38da119b62cbc67a8d3f1c9a326454e4ba799ea34fc6f78ce7183639345d38ba31b6e0abc6368da31d0a2f2c4358f50963337cc1bc8dab17fe1c8c4a88cf51b4636dc60d4cb396c23f7c6d08c0915ca2ecc8178d0f146232cc5e089571ac23dcc6f983791806159c5ff8b1916262d645a88ac518ba31447e28ca71e162ee46c08bf516a22d647ef8bc11a1e29145628bb91b0231744f689e9186237ba5facbf5141627f45028c47155a31ac53c8d851a0233ac5218d07191a32745be8db719ce386c7e08a4f1962206c547869d1d86054c3588e65201e303c63987231d3d2fd65a88b591fbe2f040968d0f148a2b146288bb91b022fd480586ad13be276c53f8a8b1bdd29fe6048ae517662d445ac8fdf178204b46878a45158a31445dc8d8114862d847e28f0b178a31746d0902f1462255c6f9837914fe3c7471a8c47155a3d0c4ad8ceb1d6234fc658879d08123e9a521cfdf17822d845218b6d14fe2ab46754ac598122b945d98c0716de34fa603cbef1be60de46d58b611fbe3dcc5638d85140a300c6948c1b180e2ffc6778da118122b945d9902f1a4e35745628abf146e28ac67a8da3165e0fd465c4a059dce33f45028a0b1b692b966878fdf178220145b08d6116b22d445728cc5150633147ef8bc1025a343c5728c4b148a28c45f788051be60de46d58b611ac23dcc7738c0317fe2d645a88c5f152a2a146738a911a6e35e466e90511de22ab43508ac719de34a47858bb91b0a386c6b88d811c2e364c53f89df18ae214c6d080ed191a386c6f983791b563f7c5e08b1916260abc6f69073193631bc63c8f351d2e32847fb8a4e98af392c42c8c5713fa1ab2541cceb16fa339c67c8a8317723602662ccc51bdd39268288bc2998b33147ef8bc1025a343c5728c4b148a32cc5f78da1100a37cc1bc8dab16c235847b98c0317fe3c6437588391e163ea453d90510fe22b1c6778d291c92361470d8da31ae2364c2278b851b42323457b8fdf16c23ea407688531b7a118c0ed8e611bd63c6c5778d3f12fe320c56890730e8234825c2cce7152a2e146754a7b950e343c7ef8bc1100a2d846b08b5916a229ec1b98ce717722df46c08ceb18ce299c71d4d0f9fbe2f0440289571812343c69e89f318ba38e45d98a8720a229544eb8a3115ca31445488d3714f63acc4118839156e38d453e8a8107d1275e4f98c091c722ecc52a90511a1e2a1c4eb89f91a4e36a46d08c030ace3f7c7b98dbf1782201458a8beb13e6302471c8bb314aa41446878a8713ae349c6d48da11806159c7ef8f731b7e2f044028df306f236ac5ff8b151c2a306c70b8db71792325c7a6903919a62d3c6d14beb99ea055469b8beb19a63d3271ccd271b52368460185671fbe3dcc6df89ef17d634f45b78b611fbe368481789d71a4e357471c8cc51b920d144fc8c030ace3f7c7b98dbf1be60de46d58bff1ade29b46838e171b6e38546d185a119e938e64f989f91806159c7ef8f731b7e2f0435a8ee719fa29b470b8e1519ea38e46da82a71a5927ce7ef8bef1be60de46d58f73158e35ba4ebcbef1fbe37cc1bc8dab1ee6275c60185671fbe3dcc6df8a6d18ba29044fc8d0f1806159c7ef8f731b7e2f044ab86b51dce302470b8e1519ea27cc7718b29186e31246288a7117662a1c0aa9051186a2a445768bcf1d6a3b3c5168eba96533b9c4fc8e171c2a33d47718d0f18ba290460185671fbe3dcc5b08dbf1782255c6b08c091d6e34bc8288ce717662df45948ceb17d62a345568a3113fa2a4451b49d7958e35ba4fccd3d1a1e2fbc6938c171806159c7ef8f731b7e2f0440289571be60de46d58ee719fa30245ff8ad11ade29b46838ac71b6e386c4fc8a41165e275c5d98ae518a22a1c8288d37144e3adc6538cc510723a746588e051222364a4fcc9f91b4237cc1bc8bff1fbe3dcc5b08d6f1a0e36dc70d8d3d15a237d46758d0f17822fbc6d58ac7181229345d990511eee293c6508c030ace36fc5368e171a4e3b9c67e8b1916262c5c64d8a1711d631cc7418db50c66289c61d8c4518a63f4c6648e4b055e3c2a4fccbef1be60de46d58b611fbe3dcc6b78ac7181229345d98a5520a2343c69e8ad11bea33ac5468c5d1806159c6df8a6d17822ffc8028a0713f2168c71d8c3b187e31046338b4a949b343c5b08fdf1a7a2b446fa8ceb151a300c2b38f731b7e29b470b8e1517de37cc1bc8dab1ade2b1c62e8bff1a0e36dc6938d5d1b5236845e08ac516262c5c55f902f13de188c5b78beb1b923a0c5188a4d068a326c5488da3200a2814515502fa05e3daa7e2d02f1f893ea68178fa89ee740bc7b94ceba05e33aa6b0d02f1ac137d66938b13162e37d25f7d02f1806159c7ef8f731b7e2fbc67d89cd021641cc6f78a6d205e3f7c7b98cfb17de273408590731dce08c47b481631e1636846938da91806159c6df8c091b1e3c6474d8bb313de40cc5e449cd99f62fbc6588fdf17821ad44e68def17f640bc6f78e1d19f62fbc6938c030ace3f7c7b98dbf143214e470f8e9f17912fee5fd8b2513e622d478588a11b222e4a4e6d02f1806159c7ef8f731b7e343c5368e1d99f62fbc70b8e1d20e6363c3bf8f0a99f740bc6938bef013e181c70f8a171fbe300c2b38f731b7e) (ReplayFast.packedGroup 5 0x311461d8a451a4e36a460185671fbe3dcc6df8b151d6a2f246538a009f5336847ef8b611f523b9c7258d23055e3efa75acd0f1b423f7c5e086b516c235847738cfd1c2e38547258eb519ce2df46758a8d1c763f4c66785a300da064c7858db5200a3ea46b68ad31f860b1467a4eb59a1e368466d8fdf1782255c7738cfd01ca2a7475a8f6303f636d26facdef1a4e36a46d08b611fbe35846048df5148a2fbc6938da91b42300c2b38fdf1ee62d846df8df306f236ac6b08bc118122a546738f2116c23f7c6b08a9519ce2a346878bc1100a255c78c8f0b1c3641445138eb71d66408c6008a8d18be343c7ef8bc116b22d444218bb91b0229dc618806d1c75300660081551bda05445938cf5148a349c6d48da11806159c7ef8f731b7e37cc1bc8dab17fe2c5470a8c1b1886385c6db88ef1792368c7268c9712c62802790cbb313de38345e48ea50f3a188c70b8ac71e1638547908cf49beb33ac5be8ce71bea343c7ef8bc112ae392470d4df5976627bc6978b2f15a237d2697ca4517de300c2b38fdf1ee636fc5e089571be60de46d58ee717923a9470b8ac71c2a34bc7718cf49bdb29146d08c030ace3f7c7b98dbf1dce33f45e48ea51d3a3b746f68d3a964f349c6d48da1162a2c9c7a64e1b948a2fbc6938da91b423f7c6f983791b563dcc58a8ac71d4a325c6538a009c1b29146878bef1a4e35746d48da11806159c7ef8f7316c236fc5e086b51be60de46d58ee717fe40bc4f78b6f1c1a2f247528f1f1b921c5c70b8ac71b6e2cbc70a8e1b19ea364c7718fac948b343c6938d5d1b423f7c5e0895716c235846f98379181229145728bb3205e32cc8008ac518a22f0c75b8ce719622df46758f7718122b945d98d2919662b147ef8bc112ae343c5228c511d6e120c67a8cb11a4e305c6538fe29eef3c2c69f8def16de3ddc62e8cd317c238347a18ba318da29ca62ecb611fbe35845628cb31782255c6878c511786339c5be8ceb1bde2a3469f8a451d663174518812d16b22d445e2895b177238d46c085d51df931b66148c6c9fc7344469f500198122b945d990011e161e7469f50019966343c5228fdf1782255c694900118122b945d986231a7d400667a8ac518a24002694ccb31a1e29145f78fdf1782255c6018c1b1a523d8c7f18c42993f349c6ae8b611fbe36848178e0d1a7e35845ac871719ce2a546758c9f08123b1c6dd8a991cba21ac26c8e0b175e31b41b18c1c97c32d645a885f917c132ce6048ae5176632cc5b78d3e996732cc5b08fdf16b22d446038fc5146e334c6048ae517662d847ef8da1205e349c6ae8f0b1692301c62e8651066a329c6878a451462)) (q (ReplayFast.packedGroup 4 0x37540508ca71b6a3a745038d4f15ce111c688502f94f62ecc81789ef179232bc5028f0b1ec636d44998a6a995f343c7ef8bc112ae32bc6ea8edd1f1d28166f983791b563a046d0834517fe29147738fdf1a4e36a44f78f1f1b6e368c60185671ee636fc5e48e171c2a28143ce8b6f1cfe305c67e8b1316b22c5c5a88e4b1f5232646a98a03140e35ac74e8cf510ae2b445978c211d062c1c5878c81146a362465e4e81948a349c7408d5d1b42300c2b38fdf1ee62d846df8d611dce30245ac8b151bea386c5208bc91c2e3d345d9902f16de37bc8118fc51e162d243ce8e0d1b92339c5658b2f193e34bc1578f82a0472c546f78a451bea29047528c030ace3f7c7b98dbf1792386c6878da11782255c8118d3b191a3adc61d8c531d693ade58a8c091e9a2ecc6f78a451806159c7ef8f7316c236fc6fa8a411792385c70a8e1b1a1e2f044ab8d611dce3adc5e18ee319ce33d43118e0c9e9b2c546fa8e1b20a229ec6f74a419c362c546938da91b4230244f78bb31bde414453d4b15948a343c5f78d271b5236846f983791b563f7c7b98b151482291c7a68dac9beb386c6fa8def188a29146938da91b42336c60185671fbe3dcc5b08dbf1ac23b9c6048c53140241447e28bb31e1627bc3ce8bc91c1a385c6738a9d1c9528066fa8c531bde) (ReplayFast.packedGroup 3 0x69f8a451a1e2fbc6938da91b4237cc1bc8dab1fbe3dcc6048e8119a6291c5638ea513de2ecc5258a7b1a1e30246d08d271b5229145f78df306f236ac5b08fdf1ee6291c5638ea513de2ecc5ff8cef1d0220b46d18cd3178220146b08b5916a237bc54386eb19f2339c5be8bb919d63fec6c04a7b94f637ba523cdef1a1e291c7408cd3148a349c6d48da11806159c7ef8f7316c236fc5e0895715363b9c67e8c09205e343c7408a451a4e36a460b8da11806159c7ef8f7316c236fc5e089571be60de46d58ee719fa30245ff8cdd20a23f145d98f0b13de0d145e48f1f1c2e36dc70a8da3140a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40080000000000000040000000000400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40080000000000000040000000000400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5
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
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b81 : plus l z d 81 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  exact peel_all [9,34,58,102,163,174] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b51,b81,b87]) rfl
