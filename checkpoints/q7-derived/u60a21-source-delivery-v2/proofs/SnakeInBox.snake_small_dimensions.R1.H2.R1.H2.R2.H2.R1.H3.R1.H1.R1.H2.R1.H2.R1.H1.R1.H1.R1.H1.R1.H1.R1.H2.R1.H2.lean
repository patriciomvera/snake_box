import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 56335047)) (leaf 4424149)) (.fork (.fork (leaf 70926889525313) (leaf 4424089)) (leaf 4440493))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4522393)) (leaf 4555181)) (.fork (.fork (leaf 4407767) (leaf 53332287348761)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 48933972287513)) (leaf 127008023044231)) (.fork (.fork (leaf 123709622509781) (leaf 140204310323383)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1163730740281207899548793618518)) (leaf 58383297)) (.fork (leaf 4260169) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1134023806189564056888371396682)) (leaf 138004481663099)) (.fork (.fork (leaf 56548065) (leaf 55040553)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4506097) (leaf 466060649233)) (leaf 114912724066449)) (.fork (leaf 120406926319643) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4424137)) (leaf 58384717)) (.fork (.fork (leaf 99515801968661) (leaf 836910939368709853920291733522)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4538779) (leaf 119311307448473)) (leaf 841863303177095435342177665044)) (.fork (leaf 133605897822307) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4473271)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 17043571204103) (leaf 85221748859011)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4506029) (leaf 55974555)) (leaf 53332555767885)) (.fork (.fork (leaf 53823291506) (leaf 138003542139035)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 693292364427837482149534138376)) (leaf 68725718556749)) (.fork (.fork (leaf 4473239) (leaf 53332555702301)) (leaf 56859399))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 127007486189767)) (leaf 99513654485013)) (.fork (leaf 67623924883483) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4473299)) (leaf 141304358772929)) (.fork (.fork (leaf 4473237) (leaf 88521357615247)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 688339999733990172990103502854)) (leaf 67627683438675)) (.fork (leaf 52212482138) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1158785629216065251710269030484)) (leaf 4522397)) (.fork (.fork (leaf 99516339658901) (leaf 99517815234611)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 454113813233)) (leaf 4424093)) (.fork (leaf 91818818592899) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 476665144109)) (leaf 437603017411)) (.fork (.fork (leaf 44535523156041) (leaf 58219437)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 673) (leaf 53331750363153)) (leaf 35737953542169)) (.fork (.fork (leaf 44535523123217) (leaf 657)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 119307817394313)) (leaf 4505993)) (.fork (.fork (leaf 124802288099427) (leaf 66524279119897)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 443375084243)) (leaf 101717107974313)) (.fork (leaf 140204578824383) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 137997233119339)) (leaf 139103053652125)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 117110136348821)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4473337)) (leaf 47833655336967)) (.fork (leaf 4358441) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 54712833)) (leaf 98416693764227)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 437468783299)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 4342099) (leaf 4227369)) (leaf 4358453)) (.fork (leaf 4555201) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 123708011454621)) (leaf 80814775779332)) (.fork (.fork (leaf 67626206978075) (leaf 70926084202601)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1238016210762704572061983604852)) (leaf 464315605771)) (.fork (.fork (leaf 4588017) (leaf 4407779)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 66524816023605)) (leaf 4391267)) (.fork (.fork (leaf 136905641205941) (leaf 29139004465157)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 53926305) (leaf 140202833862863)) (leaf 129207851311203)) (.fork (leaf 83022322917507) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4407687)) (leaf 54303183)) (.fork (.fork (leaf 53330676293661) (leaf 1010224360840251973481320742936)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 42145980485) (leaf 52642485)) (leaf 461765157637)) (.fork (leaf 1228113899115946189564484649072) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 53332555735117)) (leaf 16408510665058967587)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 140200551833759)) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 40132468775) (leaf 67627817787491)) (leaf 56138415)) (.fork (leaf 101716973658265) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 54319569)) (leaf 455456154355)) (.fork (.fork (leaf 136901614280873) (leaf 124801348558883)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1188499817268455151218130681952)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 45636067449) (leaf 16079760531812474907)) (leaf 471966950177)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85218258280459)) (leaf 457066963705)) (.fork (.fork (leaf 4473321) (leaf 135804250415303)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 4325761) (leaf 136904835670185)) (leaf 15971660945005240323)) (.fork (leaf 53331750035473) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 47782756376)) (leaf 55401045)) (.fork (.fork (leaf 4489697) (leaf 58384737)) (leaf 4268551))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 133605898084451)) (leaf 130304007577645)) (.fork (leaf 4243811) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 29139004497941)) (leaf 4440531)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 1158785629363652716749034913876)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 87421577420827)) (leaf 4555235)) (.fork (leaf 58384761) (leaf 54548973))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(monoC true 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 440556167885)) (leaf 86322065793051)) (.fork (.fork (leaf 4227361) (leaf 577)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4489695)) (leaf 4325661)) (.fork (.fork (leaf 31339638497305) (leaf 4489665)) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 455858856691)) (leaf 4587977)) (.fork (.fork (leaf 4571529) (leaf 4506057)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 55630449)) (leaf 56892171)) (.fork (leaf 473577759523) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 116008879808643)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 623) (leaf 62125695688749)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 51809779796) (leaf 55237185)) (leaf 39035280089091)) (.fork (leaf 631) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4440541)) (leaf 123710025179351)) (.fork (.fork (leaf 4456839) (leaf 132507057823917)) (leaf 54172095))) (.fork (.fork (.fork (leaf 4506083) (leaf 92919001325703)) (leaf 70926889394241)) (.fork (leaf 747768374289135386171611070478) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54628696190)) (leaf 57449295)) (.fork (.fork (leaf 4587973) (leaf 136904835915945)) (leaf 4227445))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 70927023743041)) (leaf 4342049)) (.fork (.fork (leaf 4235779) (leaf 4473333)) (leaf 4555199)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 136905775440055)) (leaf 138005018599603)) (.fork (.fork (leaf 58203051) (leaf 4440525)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 476933612333) (leaf 76424849481731)) (leaf 111610833232003)) (.fork (leaf 16079734143533146123) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 226)) (leaf 4309361)) (.fork (.fork (leaf 4292909) (leaf 4505991)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4260137) (leaf 4407723)) (leaf 4210999)) (.fork (leaf 72020360519683) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 58384687)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 140204578660475) (leaf 1228113899115955198962762645616)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 122) (leaf 4358445)) (leaf 112713566560333)) (.fork (leaf 55204413) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(endC h 22 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 38521659407)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 64328745918563)) (leaf 54680061))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4473305)) (leaf 4260161)) (.fork (.fork (leaf 136904298930329) (leaf 841863304062557166928214392852)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4555249)) (leaf 137997233119347)) (.fork (.fork (leaf 99509896388629) (leaf 125909316690019)) (leaf 4571563))) (.fork (.fork (.fork (leaf 57793401) (leaf 123705863954585)) (leaf 4456953)) (.fork (leaf 30238247673863) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 112706183602245)) (leaf 58186665)) (.fork (.fork (leaf 21441483431939) (leaf 46173003905)) (leaf 4506063))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4440477)) (leaf 114912858317001)) (.fork (leaf 141303956250817) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 141303956250849)) (leaf 443509318355)) (.fork (.fork (leaf 4374789) (leaf 4407695)) (leaf 55777923))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 141304224686305)) (leaf 53331750412365)) (.fork (leaf 141302345244833) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 5014111)) (leaf 131407143526567)) (.fork (.fork (leaf 136905372803241) (leaf 673482905652448238364382052364)) (leaf 4473301))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 140200686117023)) (leaf 4587989)) (.fork (.fork (leaf 15940171481205268579) (leaf 85218258296859)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 26941189365801)) (leaf 54494462076)) (.fork (.fork (leaf 16516610251866202171) (leaf 58039191)) (leaf 4555191))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 85216110796819)) (leaf 70927023743073)) (.fork (leaf 4538777) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4407707)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 7194383321030331514884) (leaf 1247920940039705221737177874552)) (leaf 4407803))) (.fork (.fork (.fork (leaf 470893077275) (leaf 881482221023039860632889884708)) (leaf 58384685)) (.fork (leaf 29138736029701) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4489709)) (leaf 4489643)) (.fork (.fork (leaf 48051224604) (leaf 58384705)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4243741)) (leaf 95115071070253)) (.fork (leaf 4497955) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 43354087511)) (leaf 16516663028425121947)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 123708011454617)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4538837) (leaf 43891023967)) (leaf 136904298930377)) (.fork (.fork (leaf 55761537) (leaf 112705378295877)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 66527500738633)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4522423) (leaf 4465183)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 55941783) (leaf 53286355050)) (leaf 52231030431771)) (.fork (leaf 53959077) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 124808731320451)) (leaf 4538839)) (.fork (.fork (leaf 42334217707533) (leaf 53332287234073)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4374829) (leaf 4588003)) (leaf 122608365592731)) (.fork (leaf 118208171548823) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 100615985504407)) (leaf 4309253)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1129071441495734758279226654792)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4391269) (leaf 625)) (leaf 4227333)) (.fork (leaf 37934560485379) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4260121)) (leaf 4342093)) (.fork (.fork (leaf 4424109) (leaf 70927023808609)) (leaf 53582199))) (.fork (.fork (.fork (leaf 54139323) (leaf 478275953455)) (leaf 114912455172233)) (.fork (.fork (leaf 124805644050563) (leaf 53975463)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 54155709)) (leaf 29140078370853)) (.fork (.fork (leaf 70927023349823) (leaf 4456841)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 140204444672215)) (leaf 67624193450011)) (.fork (leaf 85214097530891) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1247918824308831417896466317432)) (leaf 35736342732817)) (.fork (.fork (leaf 72022507954179) (leaf 5021876)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4563499) (leaf 58384753)) (leaf 87421443301511)) (.fork (leaf 137997098901619) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 132506252353741)) (leaf 134702322458677)) (.fork (.fork (leaf 44) (leaf 112713163448397)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 72019286745091)) (leaf 91819355463811)) (.fork (leaf 4473315) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4440499)) (leaf 4424161)) (.fork (.fork (leaf 107211712913411) (leaf 56875785)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 42817151055) (leaf 39058595863)) (leaf 4407743)) (.fork (.fork (leaf 57613155) (leaf 55089711)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1138976170883411369896697168012)) (leaf 54876693)) (.fork (.fork (leaf 57662313) (leaf 47380054034)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 438945358537)) (leaf 55056939)) (.fork (leaf 1223161534422098876556561989742) (leaf 16512158879041937563))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 130305886871629)) (leaf 53331750395977)) (.fork (.fork (leaf 105014032031895) (leaf 106115557138605)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 911196409186092210183895384112)) (leaf 1188499817268446144018875940960)) (.fork (leaf 57416523) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 469416502039)) (leaf 4260193)) (.fork (.fork (leaf 4571549) (leaf 1105924)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 469148033815)) (leaf 671)) (.fork (leaf 35738356211759) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(monoC true 13 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 62127843418185)) (leaf 35737953558581)) (.fork (.fork (leaf 44964896879) (leaf 445120127705)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 54368727)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 443643552467) (leaf 106115288703129)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 16404006515675783203)) (leaf 4456887)) (.fork (.fork (leaf 461496689413) (leaf 43433863536647)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4456857) (leaf 45099130993)) (leaf 55958169)) (.fork (leaf 132505178595533) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54893079)) (leaf 4522421)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 138005018534011)) (leaf 55433817))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 451026428647)) (leaf 1158785629363639204299945443412)) (.fork (leaf 129207986053219) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4292929)) (leaf 44535388905541)) (.fork (.fork (leaf 137997233119323) (leaf 633)) (leaf 53002939))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 46574649350)) (leaf 103915996749877)) (.fork (leaf 4555177) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4538829)) (leaf 4309265)) (.fork (.fork (leaf 88521357598865) (leaf 4563499)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 441898509007)) (leaf 16480616639220310139)) (.fork (.fork (leaf 439213826761) (leaf 49259331630)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 1084492905179650891422031331382)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 120406926254107)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 1084509830141125496230477217846)) (leaf 1109271653573455062324326301760)) (.fork (leaf 583) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4972590)) (leaf 139100905971885)) (.fork (.fork (leaf 92918464454791) (leaf 812149115899509319876720754696)) (leaf 4506089))) (.fork (.fork (.fork (leaf 55450203) (leaf 40266702889)) (leaf 138004616012003)) (.fork (leaf 437334549187) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53385567)) (leaf 85216110796811)) (.fork (.fork (leaf 53330676293663) (leaf 56515293)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55220799) (leaf 53328528744465)) (leaf 67627280851043)) (.fork (leaf 85214231748619) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 4456855)) (leaf 123709622493385)) (.fork (.fork (leaf 135805190037703) (leaf 70925010313249)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 475054334761) (leaf 16084238292916330507)) (leaf 123705863954577)) (.fork (.fork (leaf 127007083520135) (leaf 103916265447477)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4571565)) (leaf 57645927)) (.fork (.fork (leaf 4276505) (leaf 123705863938201)) (leaf 4538755))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1257824460501553204927940493436)) (leaf 134705544077493)) (.fork (leaf 136901614297269) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4243797)) (leaf 468879565591)) (.fork (.fork (leaf 47834058006599) (leaf 35736342732825)) (leaf 57269049))) (.fork (.fork (.fork (leaf 58384681) (leaf 139105067032699)) (leaf 436126442177)) (.fork (leaf 4588027) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 95118829920301)) (leaf 35736342749201)) (.fork (.fork (leaf 117111747322053) (leaf 57432909)) (leaf 4456919))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 43435608825863)) (leaf 112707257376845)) (.fork (leaf 593) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4505987)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 130307497500845) (leaf 133606435217507)) (leaf 4301323))) (.fork (.fork (.fork (leaf 53598585) (leaf 70926084202577)) (leaf 448073278175)) (.fork (.fork (leaf 4456905) (leaf 4473257)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 132504104607917)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4440475) (leaf 132506252353737)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 4571523) (leaf 97318390276241)) (leaf 250)) (.fork (leaf 48856629288) (leaf 1104319288916514748262167855166))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 467671458581)) (leaf 141304358985975)) (.fork (.fork (leaf 141304224751841) (leaf 113810124972175)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4243717)) (leaf 62128917192777)) (.fork (leaf 76425118900227) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4391297)) (leaf 58006419)) (.fork (.fork (leaf 141304358969569) (leaf 732911281978543932467369508872)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4292993)) (leaf 473980461859)) (.fork (leaf 72022508199939) (leaf 4456937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 124801751228515)) (leaf 52883652708)) (.fork (.fork (leaf 85216110829595) (leaf 461630923525)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 4276485) (leaf 673482904471784551806394269704)) (leaf 4440573)) (.fork (.fork (leaf 85218258542619) (leaf 70926889590881)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 141304358969585)) (leaf 62129453998121)) (.fork (.fork (leaf 4227457) (leaf 124806046703747)) (leaf 55827081))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 70926621089889)) (leaf 4399639)) (.fork (leaf 138004481728715) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 140203907735759)) (leaf 4227373)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 137996964618331)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1109252612881106658073752371264)) (leaf 4407719)) (.fork (leaf 464449839883) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 16476112489837125755)) (leaf 98)) (.fork (.fork (leaf 64328477483107) (leaf 4571559)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 107212249784323)) (leaf 139105067163771)) (.fork (leaf 55073325) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 53332555800609)) (leaf 69826572574767)) (.fork (.fork (leaf 31339772813353) (leaf 30239724216359)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424189) (leaf 101717107974297)) (leaf 4456961)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 109410601984131)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 118210990497927)) (leaf 99509627953173)) (.fork (.fork (leaf 457201197817) (leaf 99509896421429)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 66528037642341)) (leaf 4596271)) (.fork (leaf 112711552868493) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 688339999733882083300511727622)) (leaf 35737416605737)) (.fork (.fork (leaf 453979579121) (leaf 57219891)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4489723) (leaf 124807791796355)) (leaf 822024830477183337389646970892)) (.fork (leaf 128108608643271) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4391293)) (leaf 57088803)) (.fork (.fork (leaf 55269957) (leaf 89619258433539)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4571585) (leaf 42334217674757)) (leaf 467402990357)) (.fork (leaf 57039645) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 141304358985967)) (leaf 121509793341517)) (.fork (.fork (leaf 4424097) (leaf 140204578889967)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 127004935774343)) (leaf 140202833862815)) (.fork (.fork (leaf 136905775308983) (leaf 33538661785629)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 460154348287)) (leaf 53778831)) (.fork (.fork (leaf 42686259806) (leaf 140202699514015)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 54352341) (leaf 62127843434573)) (leaf 653)) (.fork (leaf 70927023611969) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4211027)) (leaf 434515632827)) (.fork (.fork (leaf 58384665) (leaf 4440501)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4227393) (leaf 1049828770395719859609753681960)) (leaf 131407277777123)) (.fork (leaf 123709085556881) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4309289)) (leaf 55253571)) (.fork (.fork (leaf 58384725) (leaf 713101823203226734181224775704)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4424185) (leaf 123709085556937)) (leaf 123709890928845)) (.fork (leaf 55530505150469) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 472235418401)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709622493337) (leaf 4522395)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 57809787)) (leaf 45631544647683)) (.fork (.fork (leaf 88521223381137) (leaf 4456849)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4374817)) (leaf 129208120270947)) (.fork (.fork (leaf 106113677861009) (leaf 4309347)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 970595771292620742025836265480)) (leaf 990414901474535384244131266576)) (.fork (leaf 59928820162629) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 432904823479)) (leaf 4407759)) (.fork (.fork (leaf 4358513) (leaf 56302275)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 35736342749209)) (leaf 673482905652376172523805573128)) (.fork (leaf 4407711) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1025081454921766890906921844766)) (leaf 56171187)) (.fork (.fork (leaf 112707257344069) (leaf 124801751212099)) (leaf 4235779))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 105014032031887)) (leaf 136901614280857)) (.fork (leaf 665) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4456911)) (leaf 635)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 985462537371051437238592258062)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 985452865374135659451705769998)) (leaf 62129454227497)) (.fork (.fork (leaf 113809185431687) (leaf 136904835899561)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 62129722662957)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 693292363247137775041065943048)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 56154801)) (leaf 136905372803301)) (.fork (leaf 1188499817268455153417153937504) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 133606166782051)) (leaf 24740152582149)) (.fork (.fork (leaf 54663675) (leaf 72018481422339)) (leaf 4506085))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 990405230067978467210733617168)) (leaf 4522491)) (.fork (leaf 4325697) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4211043)) (leaf 124808194449539)) (.fork (.fork (leaf 54909465) (leaf 455321920243)) (leaf 4473223))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 14844950634499)) (leaf 4571537)) (.fork (leaf 130) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 29140078338053)) (leaf 56531679)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 141303956119769)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 95118293082253)) (leaf 136904835801289)) (.fork (.fork (leaf 128106594902153) (leaf 4276581)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 43433863553039)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 53795217) (leaf 140203907735783)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 43756789853) (leaf 43431850270727)) (leaf 30238650343447)) (.fork (leaf 99517816021045) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 134702322327605)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 86322064891931)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4588005) (leaf 134702859460661)) (leaf 141304224555201)) (.fork (leaf 110511187435657) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 92919001391241)) (leaf 70926620958785)) (.fork (.fork (leaf 53008689) (leaf 87421711769627)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4538769) (leaf 53221707)) (leaf 85218258313243)) (.fork (leaf 70926889525345) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 132506789404873)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 53017886822) (leaf 4571575)) (leaf 4456945))) (.fork (.fork (.fork (leaf 4522401) (leaf 85214097530899)) (leaf 4530727)) (.fork (.fork (leaf 4489725) (leaf 473711993635)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 475188568873)) (leaf 123705863938193)) (.fork (.fork (leaf 141304358985951) (leaf 138005287166179)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4489645)) (leaf 53942691)) (.fork (leaf 132506789388457) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 4506027)) (leaf 122606352326811)) (.fork (.fork (leaf 51407077454) (leaf 53025075)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 841863304062557166928214507588)) (leaf 110512261111943)) (.fork (leaf 130303739076653) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 72019286777859)) (leaf 52822711)) (.fork (.fork (leaf 4522451) (leaf 4489631)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4571561) (leaf 114912724066501)) (leaf 911196409186092209084383756336)) (.fork (leaf 101716973494325) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 99513654517813)) (leaf 114912858284177)) (.fork (.fork (leaf 16480603444543774819) (leaf 46734412161093)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 78624276406403)) (leaf 4588001)) (.fork (.fork (leaf 4432411) (leaf 4555257)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 123708011454623)) (leaf 48934106603603)) (.fork (.fork (leaf 4530727) (leaf 54843921)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4424153) (leaf 57482067)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4424129) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4538781)) (leaf 4301323)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141302345474265)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 57072417)) (leaf 931005867666333555936184696888)) (.fork (leaf 123709622509721) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 136904298930391)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 66526426865689) (leaf 54499815)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 57056031) (leaf 62126769446957)) (leaf 140204444672231)) (.fork (leaf 473846227747) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 113810124955783)) (leaf 100615985488007)) (.fork (.fork (leaf 56122029) (leaf 140200686117047)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 2698708711537573147103288501221146424141955106)) (leaf 69827243532351)) (.fork (.fork (leaf 56187573) (leaf 4456903)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 70926084087873)) (leaf 136905372803303)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4268551)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 67627415068771)) (leaf 85214231765019)) (.fork (leaf 56482521) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 59930430972003)) (leaf 4210967)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 1049843277800703140339202981928)) (leaf 4309293))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 55531042054213)) (leaf 72022507970563)) (.fork (leaf 4522431) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 56695539)) (leaf 140204578857083)) (.fork (.fork (leaf 127008828317795) (leaf 72020360585219)) (leaf 5021748))) (.fork (.fork (.fork (leaf 48453926946) (leaf 1218209169838954549289179250796)) (leaf 4596271)) (.fork (leaf 4424105) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1183547452611514839356069363806)) (leaf 132507057627309)) (.fork (.fork (leaf 53565813) (leaf 4571571)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 67623924949019)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 641) (leaf 56924943)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 53689057392)) (leaf 4497955)) (.fork (.fork (leaf 647) (leaf 18144022454287)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 127008828350631)) (leaf 4571547)) (.fork (leaf 4211023) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 50467438656)) (leaf 68726792233005)) (.fork (.fork (leaf 4571573) (leaf 141304358904033)) (leaf 4260225))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 85222151577731)) (leaf 469282267927)) (.fork (leaf 95117218521101) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 42280214599)) (leaf 66526426865737)) (.fork (.fork (leaf 4972718) (leaf 16408563441617887363)) (leaf 681))) (.fork (.fork (.fork (leaf 49796268086) (leaf 767577834835439091427274276902)) (leaf 53332287332425)) (.fork (leaf 4432411) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 66527500509225)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4440533) (leaf 15971647750865510403)) (leaf 4260129))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 140204578824415)) (leaf 439079592649)) (.fork (.fork (leaf 58022805) (leaf 30239724199943)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1143923699357457876775989264462)) (leaf 4506061)) (.fork (.fork (leaf 44535388905489) (leaf 53762445)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 57990033)) (leaf 4456927)) (.fork (leaf 70926621089897) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 58384719)) (leaf 114912724033613)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 121510330736797)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 54696447) (leaf 26)) (leaf 629)) (.fork (leaf 58384693) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 137997233135739)) (leaf 139103322218701)) (.fork (.fork (leaf 4555179) (leaf 66528305913909)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 58384741) (leaf 4440571)) (leaf 18144022437905)) (.fork (leaf 4506001) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 51132995575837)) (leaf 54532587)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1109271653573455062323789299776)) (leaf 4522465))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 762606125262424593148619816980)) (leaf 46843117578)) (.fork (.fork (leaf 132503030833297) (leaf 140204577906811)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4391285)) (leaf 132505178546321)) (.fork (.fork (leaf 575) (leaf 4374849)) (leaf 172))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4489713)) (leaf 137996964552795)) (.fork (leaf 56908557) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 911196409186092210184164016176)) (leaf 99517413531813)) (.fork (.fork (leaf 469013799703) (leaf 4366867)) (leaf 54335955))) (.fork (.fork (.fork (leaf 435992208065) (leaf 112705378295821)) (leaf 445254361817)) (.fork (leaf 4227417) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 70926620958809)) (leaf 87420906365063)) (.fork (.fork (leaf 57105189) (leaf 1188490447982663666200514658400)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 21442020302851)) (leaf 54122937)) (.fork (leaf 123710025212113) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 125906229502117)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 442301211343) (leaf 53331750395921)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 460020114175) (leaf 123709085573325)) (leaf 639)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 871577492225609516479219892256)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1208304440340565946931072008296)) (leaf 645)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 643)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 56367819) (leaf 35738356146207)) (leaf 4210959)) (.fork (leaf 58399683) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 132506252353681)) (leaf 615)) (.fork (.fork (leaf 123709085573265) (leaf 97318389293101)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 56679153) (leaf 137996964552763)) (leaf 51944013910)) (.fork (leaf 448207512287) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 127008962797667)) (leaf 134705812644067)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 110512261243017)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 4538849)) (leaf 599)) (.fork (leaf 140204713140347) (leaf 72020360470531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 139104933028021)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 57465681) (leaf 34636696870927)) (leaf 1104319288916514748262704857150))) (.fork (.fork (.fork (leaf 455724622579) (leaf 30239321546759)) (leaf 120407194820635)) (.fork (.fork (leaf 123709890896077) (leaf 55531042086981)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 42951385169)) (leaf 46732801122309)) (.fork (.fork (leaf 4587981) (leaf 464584073995)) (leaf 55024167))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 5218508)) (leaf 42336097181701)) (.fork (leaf 101716972740661) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 123709890863261)) (leaf 5014110)) (.fork (.fork (leaf 53205321) (leaf 1208304440598833875863278780520)) (leaf 56351433))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 109411541508227)) (leaf 4473241)) (.fork (leaf 121509793800269) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 67627683438643)) (leaf 67627146567723)) (.fork (.fork (leaf 112713566101581) (leaf 4260113)) (leaf 4522493))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 130306155323469)) (leaf 132506789159081)) (.fork (leaf 136905372803273) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 55810695)) (leaf 80823433846787)) (.fork (.fork (leaf 55614063) (leaf 649)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 132506789388489)) (leaf 106114751766673)) (.fork (.fork (leaf 66527500738601) (leaf 585)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4465183)) (leaf 4407731)) (.fork (.fork (leaf 132506789404841) (leaf 57629541)) (leaf 4489627))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4522453)) (leaf 103915996995637)) (.fork (leaf 655) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 140204578791547)) (leaf 66526426767385)) (.fork (.fork (leaf 4473317) (leaf 4260209)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 119311441764563)) (leaf 53330676293649)) (.fork (leaf 1158785629363652716749034520660) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 4555259)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 50601672770) (leaf 141303419248833)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4555237)) (leaf 4456943)) (.fork (leaf 138003407855771) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 17044242358287)) (leaf 72019286728707)) (.fork (.fork (leaf 120407060602907) (leaf 990414902064898750246649167888)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4325665) (leaf 88521223397525)) (leaf 4276521)) (.fork (leaf 4342091) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 123709622395033)) (leaf 128104447402121)) (.fork (.fork (leaf 464852542219) (leaf 137997098901595)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 67626072694811)) (leaf 1054795642494563965795006758954)) (.fork (leaf 46734143692805) (leaf 124802288082979))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 4342021)) (leaf 61026049777679)) (.fork (.fork (leaf 62125695672361) (leaf 443777786579)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 57285435) (leaf 66526963769429)) (leaf 127005875314855)) (.fork (leaf 18143888236565) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 138004750229731)) (leaf 107211175518211)) (.fork (.fork (leaf 35737416622125) (leaf 7129)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 16084304263614980227)) (leaf 74225826193411)) (.fork (leaf 1059748007188411278803332268172) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b4429b826f010d35ae52a8d669ad31b1c6b3c80508dd35966b28b85171e0b1463e8ab49acb1a9c63d8c83058a2e1c55a4d639a4a34ac6b0c485183220626afcc1b184635762428d231031356e6ad8cef1a4a269460e84849ab70c845f88c1b134a349c2424d59950a355e5088d5595fe0e3a6a9c4c3111a21626a8c4c309e221626a7c7590c6535363b185bc9a970e442de4d49922e16f26a3c19b0b79351650985bc9a8719fc2de4d41853616f269fc8130b7934f623e85bc9a77180c2de4d39807a16f269bc7330b7934d612b85bc9a6716f422081d89a6316f452681d89a5f16f416c81d89a5b16f442f81d89a5716f426381d89a5316f44ae81d89a4f16f42e181d89a4b16f40ee81d89a4716f41e781d89a4316f424c88589a3f16f405f88589a3b16f454d88589a3716f438288589a3318ac35b4d17847a1ada68ac4270d6d344e02d86b69a232ba435b4d0f90b21d3c2de4d0d90b20e0c2de4d0b90b223fc2de4d0990b215b42de4d07934e2162682c21d10b1340e20288589a031ce442c4cff86c6216267ec55310b133ee267885899f31e5c42c4cf790b20f042614cf590b225242614cf390b216c42614cf190b2072c2614cef90b228f42614ced90b21aac2614ceb90b20b1c2614ce990b2212c2614ce790b212cc2614ce590b2035c2614ce390b22ae42614ce190b21c842614cdf90b20d342614cdd90b2233c2614cdb8b7a07cc0724cd98b7a0f7c0724cd78b7a00640724cd58b7a2c840724cd390b221941e54cd190b2132c1e54ccf90b203ac1e54ccd90b2258c1e54ccb94ea1ada664c3370d6d331e45e86b6998b147c35b4cc3828e1ada660c9bd0d6d32fe31086b6997b0ffc35b4cbb8d6e00ec16a4cb98d6e0d6c16a4cb78d6e237416a4cb58d6e152416a4cb38d6e058416a4cb18d6e190c16a4caf879602ac42c4cad87962a0c42c4cab87961bac42c4ca987960c5442c4ca78aca0392652c17d01c9328e4f980e49943196c0724c9f84ea039264ec7ed01c9326e22d80e4993302340724c9794c2039264ac6d301c9324e00e80e499231e340724c8f927e0392646c4ab01c9322e0728aad12ad3226072834112ad321e072852f12ad321607289c912ad320e072862d12ad3206072823f12ad31fe072842912ad31f6072805d12ad31ee0728aeb12ad31e60728869079531de07284d1079531d607280ed079531ce0728967079531c63bc86b698df0e8c35b4c6d92561ada635c3cb0b320392634c3cb035e0392633c3cb14420392632c3cb0d160392631c0f5079531864b783ca98bf17541e54c5d83ea0f2a62dc3e10795316600d83ca98af2c8c1e54c558f120f2a629c3b10795314649d83ca989f0f2c0a68000989b0f2c4e1800098970f2c312800098930f2c11a8000988f0f2c3d78000988b0f2c20f800098870f2c029800098830f2c5718000987f0f2c3a58000987b0f2c1be80009877141c0ec4c39824e076261bc73703b130d60ec8b370b7930ce0ec879d0b7930c60ec894f0b7930be0ec85b70b7930b60ec81cf0b7930ae0ec8a430b7930a60ec86b10b79309e0ec82cd0b7930960ec88510b79308e0ec84b90b7930860ec80df0b79307e0ec8abf0b7930760ec87290b79306e0ec83550b7930660ec88d70b79305e0ec88ef098530560ec85610985304e0ec89f10985304623382d4981f026416a4c0d8dbe0b52605c88b05a9302626184ef03b1301e261810d03b13016261898703b1300e26185ed03b1300651c84c297ff1a942614bfd8586130a5fdc84709852fe6261863110b12fde12184c297eb130c3df885897e7130c579885897e3130c3ab885897df130c504885897db130c33a885897d7130c148885897d3130c401885897cf07640a4895697cb07644df895697c70764311895697c30764118895697bf130c354800097bb2c4c16a4bdb92ae0e840ec4bd992ae249c0ec4bd792ae16540ec4bd592ae06b40ec4bd3830a0b525e8c9fb05a92f3e33182d4979b09fc16a4bcb8fea0b525e4c46305a92f1e53482d4978b1b6c16a4bc385fe0b525e0c88505a92efe16a80730d6d2ef616a8a4f0d6d2eee35e82d497730b542e286b6976f0b540ef86b6976b0b5400486b697670b5406d86b69763125416a4baf8b4a255a5d6ca2f12ad2eae41f895697532a9c4ab4ba78e9a255a5d2c37f12ad2e8e4ab809701c92e864ab8a6b01c92e7e4ab830301c92e764ab888901c92e6e4ab84ed01c92e664ab810b01c92e5e4ab898501c92e564ab85eb01c92e4e4ab820301c92e464ab83ed01c92e3e4ab802701c92e364ab8b0501c92e2e4ab876901c92e264ab839501c92e1e4ab891b01c92e164ab858701c92e0e4ab853300012e064ab89cb00012dfe16a83670d6d2df60b782d496f7278c16a4b7984ca0b525bbc7dd05a92dd622582d496e70004361895696e315a40004b6f830200025b6c9f700012dae32f800096d309e40004b678fe200025b2c3e500012d8e00084ff07952d86000811f07952d7e000899907952d7600085ff07952d6e00083fd07952d66000803907952d5e0008ac707952d56000873107952d4e000835907952d4600088db07952d3e000854707952d36000815f07952d2e00089d507952d26000864107952d1e000825507952d1600087cf07952d0e000843f07952d06000807107952cfe0008a4b0795) (ReplayFast.packedGroup 6 0x34b46998819184e0d826adc9a5184a30bc40c8d2f06c13ab6756877f09fa2fc46128dc7062e0fec6ad83210cfa34ac7534ead934a33bc6938d2d1d5a3a7440c8c1918463aaa756c77f09fa0a6433e831707f6356a755c48506423554754c31707f53a9e74e88189b7b087c05a8921131620045768aaf0b5236f44d28be917e635c41db84ad085619bc279876f103e04bc16f8ea599c633ac6c14dbd843e02d4490898b10022bb455785a919ce33c46de8ce719be2fb46c14dbd85be04bc40f876f09e619bc21584ad076e36f42714ea385320c5c1fd849d0832187c54f89a51636349c750c4fd0cfa121274fc21f016a24844c5880115da2abc2d4865d1b62138c1db84ad085619bc279876f103e04bc16f8bed1af13a7657f87609aab35540cc4d579aae02b274dc92d1b25363605e8d8c9b2326d46c84d678526359a74cc0a314f13a5e37383089d2b04444c64e938bea0832748c3f300613a3e58887749d1b0e7c4924e8b8b2606aa744ca1f0d0d3a1e15388249d0b123c05c4e83951e1bea740c327115d39fe28781349cfb102c0224e7b959a1cf273cc36911cd39de2ab81709ceb27943274e7384d21f82738c44f010539be078896c9cdb173c0f84e6b87ba0052734cb1f0f05399e1d689349ccb28a434c4e63856e20e26b5c59d1ad539860da8d6a9cbf1a446b54e5d856235aa72dc82f1ad539663ac87d49caf35ac23686b69cab35ac05086b69997332c6b54e538be635aa728c2091ad5393e1f88d6a9c9b00b46b54e4b961a35aa724c7711ad5391e1ce8d6a9c8b248c6b54e438b2235aa720c1a71ad538fe1728d6a9ad335ac4358d689c7b35ac26a8d689c7735ac0778d689c7335ac4b58d689c6f35ac2e68d689c6b35ac0f78d689c6735ac1ed8d689c6335ac0098d689c5f35ac58e8d689c5b35ac3c08d689c5735ac1d58d689c5335ac2cf8d689c4f35ac40786b69c4b35ac23b86b69c471d6403e4e2194a235aa70fc6c11ad538761708d6a9c371d644d94e198eb2184a70bc759081d38563ac85270795384e3d38d689c2301346b44e0f95ae35a2706c7451ad1382e6b4803305a92f765ee8d689c1335a43bb82d49c0f2a446b44e058dfa35a2701c3291ad138064588d689bff14446b44dfd826e35a26fdc60f1ad137e61118d689bef10346b44df59ad61e146b44df39ad60ebc6b44df1926e35a26f7cd690b4235aa6f6cd69057235aa6f5cd69107635aa6f4cd6b094635a26f3cd69018e35aa6f2cd69154635aa6f1cd690e1a35aa6f0cd6915c235aa6efcd69055a0b526eecd6910560b525d8cbb11ad1376e6b482c11ad537662578d689baf03446b44dd5956235a26e9c7171ad137461a28d689b9f23246b44dcd8eb207f26e5cbef1add372637c858d0be22004146898b02d224844e0848900f135f64d488a9103e0b7c3b78bed09e635f4215866e9b8f355457f82990ec2066460e8c251ab937160088dc3878a15ba6accd591aaa2bfc01b85fd062e0c8414c81990ec2357a6dfcd931b1a166c4968a97017a18545688d649b83356467a8cf119d6338c6e087150b5236c467a8ceb19c6187c24e8dbf1aaa2bfc6ac8cf519d60a640cc8b8d0ec20d846af84ad06420edc2fe84e3056a05146de4dbf862e00dc1fd82b5064205146df4dc1934a2fa45f88c2f0806086c19083610bfa12b415a83b7137623d436a4dbf97d6360e2018d83043536f62b3821a9b6325ec6758db09b770a9c4128ccf19a626026dccd5515fe066418b83fb093a187c6da85a9118e2abc51a83611b7234bc3d58819153e1d8458d867d09f936e60fd8ced1b6f09dc10d4db599da36ce4bd8db193ea086a6d7cb47169e2d545ac87c09b5b303c0e48944971b355457f8c27183e0a640cc87611ab92e566c68b99172a2e346d68b95171a36841628c7b18fe36ac3534dad956a31f464182c50d4e1dec05e4dab9b321dec1378da9952e369e30a8ad09b4b353c4b88af5173a2e640318431139a14dc55a8873082227ac2294da38d1a00d46ca4da19b1a0e9405e88290ef618543538ad1190a367e1378d989b3b197430f849d17d600dc1fd82b50642051467485670435366e51486990591366652d8d99167e2d044e68537010e136a6cccd4f12e203dc4398087139a2d2429b4d6d9aaa2bfc14c81990ec2358a6cbcd931b1a365c2cd8a970c2a24b405e8d6515a209bc0438d6d0a6e2e1463f82c49adb1c042cd8a970c2a02f44968d6c9b2f36346c9892d0b3602f45c48b911b2b0b1463d86a69b271c046c6c2271b2323b41378a5b1b1e36445a08b491b1936466c882eb0fce23b41b6826f156a021c62285369b2303dc26d89711a9e2cfc4e68c3d187e14dc55a86cd06da1f9a6c7cb431696363657a8d8b9a9e27346c4c87312e1361e18b83fb093936166ac821f016a24844c5880115da2abc2d48d7d085619bc279876f103e04bc16f8ceb19ea086c19085fd056a338c0a284031b07159c43e4d7d9aaa2bfc6ac8d7d095a0c5c1db8299033235c43b081451ac60ad42fe83209b03091c4334d7f968e2d3c5ad87c1038d35f638a85a91af200dc15a81450c3e35c424e83b707f612b46bdc3211a620d826bcc97b0cba27d443e8d6e9aef1a9c5c282c49aeb2d1c5a78af51a9e2734031897110e635ce22985369ae305fc27186d50ace35be2018cdd043535b63538d65190a)) (q (ReplayFast.packedGroup 6 0x19f448a8d5e9ecf13f47b2c4790cfa24546ae4f6395ba09dc10d4f6185761bba7a9ce7d0f6d3a8e75183211a4a3c3430f8f5309093d7e41988a69ebb0c343bd4f1f9a623c7c1904f5b8ae213ca7acc89f0f893cb63b78f2c9eaf0aec5544f559d3a187c7a9c67d093a13f43bf4f518f561fba7a7c49d0c3d3d362568f329e97395c4ce4d739c4a35ca7a4c4351e8f0f9c1804f4582ae3d0e03586769e83055c79fc06b14193cf65578aec9e772c9c79cc2f71adb05fc756cead056a356601b8d591ada0c5a794c0b512423ca44c54f378cde04bc2798f358ede207a799c76f08563cc633784f29e5f36cc4a080409e5b0a8c03c4d5787f6355c0594f2b945a22e2794c66f140613cc0b4876f1e4a0a8c16e80789e4f168c3a84f25959235a439a4f23909a2342790c4b502ae01aa78fcd291a6612146c3c9a51aaa361c30f4c7998f2334c66c8d1f03c13c760808a349e37370c1244f199012036431c8afa9e2f21f42d44ead845e0514756849c9e2b0f9c1dd4ed7842a32f2785ce9509bd36fe03f83d90d5e2aec125875d08e217dc6df8d97168a2d3426d8eed95ea2732786ccef1af62692787c16900f2280c2448dcb9316248277dcb930d4e3c2432684d3078621344688437032630c46168c2918422e7c5cd8b8b1902322c6948d2f1a6234cc1628537090a206419089a51b1a1a343668e9d1df61dec09e867d0856104427e866f13d62c6c2798d7508a62a7c3b787ab0fde372c6218c4f1db609bc5688615105200d453f8d8a9b970b7c6e58035105218546c88ad104de19546cc8c4115ea2d140e3830d0cee15dc0358157069e12d42da879b12d21f6c4f08609016a0a8c490898b10022bb44638a3503f60404047827700a20cd406183a9132e204448a806f02ba15147878cdd04353bae2d181da9e1f100c10d8f0f1dd62f145964eeb95ea2dd46ee8bdb17aa303c5dd4f0f95ea1c747878af51bba31045ed8bd5199633145968eeb1e1a3bb462d82e71ace26bc5bd8c0f18de2eec5e38bc11e16229c1de86b51a2a389476b4eed9e1a331457a8ddd17b62f5460782e71ace26bc5bd8eed177600445e084a7077a2cf4712891312a53c3e78788669e270f144db4f118a360502787cddd17b62f545968bc316f6303c5dd4f0d95ea3774329826d0fca01e41de88490dee2f047018afc9dc331bc7704f0b978e2f04453829f07793c1e71281d49b971fbc6148b9f112a29fc33b806b02ae12d42da89690fb6182405a89211316200457688c71b7228d40e381fb020209dc6e54d8b838e2d145a68d8a9e132e7c5cb8f051d3e0d84784821f016a24844c5880115da231c51a8c31173e3c1474f83611a6626946168d31064230846948485185234bc40c8e9d0cfa13f458d8a9f0f5607ec13b8efb085619bc279876f103e04bc5c58c81058a1a3409e8b9b082227ac6ba8f0705bd3c266448ab49e0f33ac10d4f059e061274117861f1b793c0e6168c2918421dfc27e8f03186230a46108f051d453c0e1908d251a563c0a782ce9d07f6206418b8d231aaa12126d1c49317262e2c58a8da29e07121440c8e9d0cf93c064b485b5096a055c0358677061a36ae5cb8b93171636aa77fcc3308893bee38a85a912f61fbc3d58a9f163613f477d88191d3a3a8c33e865d090a138c69483b7095a0d8277ec97517720bc277dcd231a5e12141b08d55095a0c5c1db83fb09c6127430f865c9df3134c3cd81e69b5736841628c7b18fa31fc3538dab156936866c68da10ef62ad464186a69def16ec62a82d0975306445d4828e9deb364c55a4eed98de33144a581cd056615047764eeb9c923bac5e083bc9de730f429b4ef18c2a20a41624eed90923bb403c4ebb9d762cf2777ce8505ba270470f81669ddb37445bd8ddd0b5e3732775cddd1be6392472083bd03ce288c31d4ee9879a3b640e64ee79da626da772ca2d10593b8e1e88155139d35ce72789529b1f2d446b98d8e9acb0e943a084110c2a2a5c414877b1ac93b8639381cc9dbf0b9c76ec9af1acd3b6e6218c491b313b5e1e38ed70f413b6651681ea9daf0cec55289590c0216fc65e4ec798de14741a98ed51d8e0b2276acc6f1a32135c1a988b49da70f1459e4ed1913e2a62767c1f912f22a943e285749d9b1e64765c3e708e53b2651683d09d8f2a6444f8b329d8b168c2e54ec38e4e22d2760c89f042d3afe3e289cf154a28b44bc83d103f238cc3514ebd8e263aee1e280109d730f5c28d800a9d6f2cf41e28b289d6b2b4455a4da9970a2e1c3538ab50ef636a2759ca970c292fce08a83a51b1a20a42cd877b0c2a13e435381c7171e310455a8d991b272b441374dbf8bee36fc4c881b11b2536fe6df81c704de356e6208c471b3135ee6bd8d5b10b208ec2614d5b9ab616f429681d89ab7130c37081d89af735ec6ad84c3060a07626adc5bd118607626bdc8590c52130a6decdbd1af63ab424e822f1b7a356c74e821f016a24844c5880115da231c51a8bf3134a337c6738cf11a660d8460f8ea31b6616a438a842b0cde13cc3b7881f025e0b7c5f68eae9af735ec6778d33064230ac1b04d7b934a2fc46178d7a97e7087c05a89211316200457688c7146a2fa45f98c1d185e0d8469484850cfa13f458d8a9f083235e42d48715085619bc279876f103e04bc16f8eb199c633ac757c403043627d40804d5b9ab6) (ReplayFast.packedGroup 6 0x1c9c0e6837120673cac0f55031974208da817ccd519b622d26b2c7ff1c6629c26d0c3a51b42124c29b813d08a635944f5502d9cd601226d8c9a91b62207c5f6876f1af24052815cbe717c230342d78562a0532b4432a4eb5928a37a40f28dcd0b060be26d0cb4116a22d7c5c48b9115ea36546cc8da10c2a09bc63e8eb49b432e245c88da10589409e54387d11775409629f863d1199405e80b89ea9b73313c6d782df188236e46d58aed022a2004404898b15f6248431c80b501b21824520826303d940265c990089e8b25a42da8da3096a3d1444a5023918e2bb2810cc4f1b5e0b7c6208b93172e2f545eb8db91b562bb408a88011012262c57d89210c7202d406c860914821f6c0f6900904c60ef44338dfd1b01407e400898a9f232ec41264f03989e36bc16f8c41173e36ac7818361022a3e444048a3515f60d0c31c875301b2027c52085f103da163422486f90811355e6ab8320a03b1d641124dcb816a20046e5501b9a5e2d345a78b5d05be071c78087db0c1202d4490898b10022bb45578b9f06c1406673f8ccf19a20c3a7bcc5091bd21bd27ffce6f1ffd3b0e68a8ec29f5b010c37c858d0be2027c3a98343146a2fb47d685a9155e2bb4400898b124202d430482df19d633c47bc8db6a02f104455a4ee5997a22d477285009b63197427183b7019e09040c7830700561a0c4d488a9103e0b7c3b78db1202b13cc2d4866f0e2a10aa809c0f709b625c44e68b3f1a9d358e5f58be91f8b3a8c6d9cd871d4d3ec66278ced1b5e3ec416f83b7025e207c3b784f30cde10ac38a84ad0b520d846d98fc51a65357e6af8d62a0231824131500f8c72403657d8808a0172fe47378ddd15fa0564543897d0f2637346f789449e433c8433b500998962ad46238c411b3209bc568861512d216d425a815700d628345c581151b29401e3d58f69890a206448a8f689b2b0e9454b88290ef636526d3c59b1d3636346ca4ea9999639d44a14b8d98562e3475483209d5f33ac6718bef1d5d35766268c49188625a478085b5038e12d45a28b4d16a62d5c0ab8d4f139a14dc55a806b12e219dc439889508a627ac2088da3027935566148c210532355474e8d5c9e07187c781849c9b7333cc61889a519ee30b41908c2918422e7c6dc84851a4634a41b08819155e3a742d48ea31b6936a66458c89190e32041d28d651b5227ac1628d8f1052369c55a4d619a5e34a414c8d551d3a3582802c51b07ad400e5bb86cf1205400675d89529fff23ac6b94ffd897a38d45224ffb9cde23ac1998ff49fef39d47048ff69ff3024c68a8e651892310c1dd800b06760aec57c83d7028228fc56c8e631086282a7fbc9731bfe18d27face2512a63aec6cd4f159e2a11ca7f9cfe31d7a366a76cc3d11db2366a7acce8519a633347928af71eb2085a7f8ce6d08793b764368edc9fdf39945e2860b032135be5f48d6e9f0315147c04fed93c2219a7f5c2990dd93fa60d18913148d3f9e2718f9319ce086a7f2cccb0d4605444a14fe3999a333c11c4fe193a63e827efce5709ae34644ce4fdd86762cc467c4fdb9996118448281c49fb3064c53f4d7d86c23cec120818f060e00ac3418d7c9e6739d4665894307f216b2752c3c512a135f64548d7d1d4a0b7a6bec3611e7609040c7830700561a0c4d48d7d103e37047994d879a4634ac69684851b0e0c827a9cb4716823d4a7ebc42d1fab1fac1a54f139e2625427cfc2dd1f962b947ab89009f47289473a8ccb15be3e7c7d14fd3896a14f27e8cf1100153f3e27c8e9b0d4d3f266e18b289b3b2fac7564f7f9b3a3dfa7d0ce75199615ac26b8fa09f2f3e5c60c8ea29a6734cc4d28d310c3e3f2424e4f41896a3d041de4fb79ce23eda7e6c3e7016d3f266978fc89f97387c4e086e49f933c7c60c8c1b1f8f20641908e9d1eab0fec14c83169e3f3d5478f4f2993823ca27e2cbe91b0536de6db81fa9f8713f423c867d122a3582758ccf1134a33d467581fb0efe127430f8eb09f8326e445f8a709d633ac41908b1b04362a7c7dfc7ab04ed3ef6400810e9f7735e42d44fb992f616a27dacccb1f693ede47288ac9f6b39d430e89429f67333466787b09f2f358c24e84190c3e2a7c78689a51f2e0c827d8cced09c63e4c10d4faf9d0a2ce27d6c97b1b661fbc6738f789f572c6c0614fa98b46078a7d3cdb10b513e96337889304b53d3e7a789a49f472b7c51285749f4315d47cfcee30d453e7605984851aaa1bb27cdc7df1c7d3e666da85a89f2f2c6c6968f9589fa20646b8c91508f1358e2c08299062e1dfc1fd84fd064211e433e89151ac53dfe2718d6d0cba100c66f8ce11efd30567428c149e733ce400f4d599ab21a52756cead1ae13cee79d82be9adb35b436a4f939d5a159a6decead1b793e466728ced1d5d3d962c08f649eeb3dd44cb4eb197d63ac2752cead17d63a927c7ca9f16360c827bdcf7b15c93e3616f8f8b8c121f6a7c4cd1b1a3e0d7a7c3ce571a3239844ce8eef06363e161e286049f07146c0014f81980630245dd4f7f864226947bec3fb1e9d3dee2548eeb148d3cde2158f369ef31eac4d24d839d5a33946768d829eef24842444f7590323dce48a8810982b304c60a80049ee3032c7b7c15507993db67418c789ed70f143894f5598462fc46948d2f1a66121440c8f5513493da64088a9f132e24ca6afc58108f2))) (q (q (ReplayFast.packedGroup 6 0x1a3a74fcbb11c062bf2772ce57189e33c46248cd1199a346476a835318de135c1578ee50b8e2ecc35c85be9ec305a4501898a9fbf30cc6688ccd1daa3f7c7b084969aa7146c33c4da39cea019414a86349aa33a444474fe79c3e3f9a780cf011aa2368c6a9800103420f2a6d1c85900ae0f2a780cd531e02216457383ca9e03354400085890795365644a8d8f0c2a313c3538d95006a0c342498f009b5722546278c431b56368c1868f009e0b39c44564da799921c9c6378d9a9b4339c42864db9878a20826b0c98f17863fda6cec27d05fa3dfa779c54f13161ee44004eed8f322ccc1f3889f12b2180465e8c69176616fa5a4cc690b7d404e36682eb09b6404c5a48b411dd9404e77990129fb3213446884371fb13cee1208f3b019e0edc6ce83171ac2138c6dc865ca01f403c6d081ed1482036431c8afb101213e46d34da183da290406c863915f6202408a8da1038d32266448f051d3d35566448d55062e36746d8c3b7095932267578c89173e0d8279bcc891d5f1ba40c9843711a221341e184d30c9a3abc79b8db11af236f46188c211e3d35e65f78d789e6f16a438a8f369d5f36c45ad82df1b6236f46b083170dd2064c21b88d1109a0f0c269864d043e02d4490898b10022bb44638eaf14692d5e5ab8ce706ea2e5422e821a96af0dd45ab808f1f16178c5ca845d1add2d5e5ab874713492d5e5318b949b7b2e7c1b08db1173e1ba40c9843711a221341e184d30c9a36f45ab80a51afe2fbc5fa8d849b632d5c05286e9032610dc468884d0786134c3268fb1038d3d363a98ead813e36fe2f88f458b1a1be45a7cb4f0892403c7a24b57921a1f2439182cb166a0b8c0b68b571b7e3ab41db8f4d135136fe6df8db1185e26a440f876f09e619bc21587150b5230c46be4b579b7e36c46dccc2f06c136fe6d88c311a652e561f18f8b8d423e2c0a78753013e17c42c686f91e8a31045a7844903da290406c863915f6202408a8b949f17053c3a9809f0be2163437c8b4f089207b452080d90c722bec4048c8b06c2053c3a9809f0be2163437c80430fb63e2c6df8325034a081c5398531070d36fe5658dbe9e8b3d145a7844903da290406c863915f6202427c8da69e8b010c3ed8f451e0304f45a681c6969f010c3ed84091f152d565aa87db0c1231345a782de96ab2d5461f8f0096ab2d5462581c69f173e2c6bf8b4715ea3c027c5cd5d05bd357e3bf8d5f09f9369e5c98b8b1b4d2d7e5af8f8b1b712d7e6248b5f05bd36e66dc8c3d1e0136e66238db9038d2d365a689eb08222d5a5a6cb4d08a62d4c6dc85369b432d346dc8da09b272d5c5a68d9314b52d365a68b451a9d2d365a68b451dd9353e6c48d4e96af2d5c5aa8ab49b732d345a2806296ab2d345a28b5308612d665ac8b4f968e2d3c5aa843096bf2d1c5a780629d5b2fb47564f659eca364c5af8b411b013d965a890171569360657a8d98985733cc61889a49abb313c6ae4dc79b8e0c5c1fd8d7b17e20c8280bd017185603944ff83ca985730ac4ab891d01c930ae0008a170795405e80b8c2b00021a041e54c2b92ae0e64072501781ca062c1e54d75978239bc5d88a231bf218ea5accb5516b2405c6ba4d7f96aa2d646bf4d8b9d220ce445f888e9efb3a5c1674d8f9db609bc6268c490e822b444f58d8f15693abe6788c31134a33d45fa8eaf1efa0c826cbcc432026365c6278c49022a13e46d08d8a9df7383c17d857a9d3b3a445374eb19cea1a8a7bfcc4f1aba1f6c02186f90b1a17c404f875319022e7c1b08343146a3dfc6188eb109fa3a7433e8c2109093dfe61488189d8733446668ec29fcf3a146698ccd0296397c4704d9d89c635b46ce8fe71f2635bc7bf89a4991332245cb8efb156940067378e251cca40044a550099882311c6cc826f18962ad45688cab1e8a402428b83bd1ae62122617cc2f1856309c60f8fc49d3730c47328d31051e3a6c5fc85af1bba2d145ea8bd717b630846148bbb1ac61f4412c8a8708f614e43338103165637346f78de9128a04b44528d811eca36c40b682e3166a0b2c39187c9121a36e40e38f01014a27847848e9f041e0d8464386a69a6337745778a870fa22f545ed8bba9e1b39c44f34f659d36369c5a28c41038e13e44048afb0c72036452081ed168e310c16f8b43187e2ad42d78ddd17d62fe45ea8bd717b630846148bbb1ac61f4412c85451b622a1c23d8f6503da112420486f90b1a17c404f87531e1a34c46958d2519d22e7c1b08343146a308461490071b6d3d967b2816d0a72199c0818b2b064213f41718dcd16362cd46f78de9153e0b2c6d68723025a22943e4890d014a3bec1b08fad04c6360274dcddd168e2d145ea8bdb185a2eec221831911962fda6c0c8671b02157c6bbce990ff136366c682c49afb0d8479d8241031e0c1c01586831afa22a44d28cf105bd2fce734828a9d6b2fe46ee8deb1d6936a670481131786091a645c115074a124c09e8c8b1b52310457a8b45038e322c6448c87190213e45f98e9b1aed36a66d48d9e9df7321c5c98efb1b07083c3534db58846137a80acbc31c1224642118877048e3f567ea84589f63313c6d782df1f6204bc60f8c27103e40546da8d631b05405680a876ea01f31040f68a411b5603648078114a06f32ac65482051ca216ea63cce8312be31e27a6cf4d103d40d66378d151992) (ReplayFast.packedGroup 6 0x15da7aec1c71eba1a9a7e7cfcf038d3f667ec81c6a33b071c18683a4a337071c27c859aa333079c4b4894ca32f0b14424868d0a2d36461628849105236428cac2c50d1a04f27d5c3211f56229a5abc321114e2d5c1d487089eab3d54190501186420ea419a4d6d8806010443e89409b63100c1b08d6d1b613d1620180411ada1e3a78bcf1708053c7678e84029d5b0d842a78ead155e017a79cc36100823ce42564f5b86c2138c6d84f3d9e7a0d827a6cf4d06860d826dfcdbf051a05a279dc1691e763d6a7dec25b1f7a3d12807c2df10ce40448074f3585be3cd409751938d4e04543bd4eaf806a1a9a6c1ceaf1b053dce24280b310323dcc19a5191890a02cc33e889a9eeb3dd42424d71816620646b8889a9fd73fac059518f8f72153a7bbc0791eee2d3a7dfc9a51f7e086a6acc9a5114e356430f4f519ea226928c6c9a500a2023a8c5c9f504353e4e7c9821aa3130104271878ea30f01044bd8940a30b229c49980c297ef1fac5598bf697771fac3238bba9b9b1fac2728dcca3071fac46951818c7a1c6c5fb517f8c7a040c6e6517d8c7a0a7269ac15511be34d267cc1550b9233e27cdc1551f3532f60aa8501197945ee0aa8b3aa2f3055438c517782aa1a128bac51b03d233e28b9c51b024232f25aec51b14b22d7270ac51b107a38528b8c51b01f945be28d866ca2db146c396516b8a361f1a8b4c51b0921459e28d8496a2cb0f141ea8cf89c7f0f140408e3ea2c70f143658b5ca2c30f140648e14a2bf0f14144515d878a24e28adc3c510c145661e282a0a2af03540b28bbaa2ab035417c8dcca2a7035455b515181aa1c928a7c0d51165453653b80d317ed37c653b85d11be1452e53b89d91775452653b8272a28f29dc38f514594ee0d428a1c5c704ce38fa8a0c5c7113a32f2646c5c70b4e323289fc5c7037a385289ec5c7158544ee2e382a8a273171c50d513787ce191469a509787ce0dcc84b513587ce2114646513387ce21c45ae513187ce03a2897c3e70a6944b61f38542a2570f9c57c51298de6232c5fb51278de60e9a892c6f3088d448e379858ea2431bcc429511f8de6156288ec64906922fda88dc649002e37c25eec649138a2f7288cc64912fa373288bc64910b9445642482ab0659444e42484930a2d44464248a971b21404e55a871d082205da814cab50e3a40a4809510f913e275c69a510d913e003c67c510b913e294c71f5109913e180465e5107913e0af46465105913e1c4470a5103913e23a2880c89f09913bfe4718efea1ff1e8c77f50fd89622fda87dc3571be143e612c8bbaa1ef110c5dd50f58a8a2eea879c52917b943c631f8bdca1df21fc6e650ed8bca3732875c06f1b9943a60b18d34a1cf0d7469a50e58a9634d2871c96519f143862268e3ea1bf266c65e50dd95b6425a86dc1c11919436634f8c8ca1af28cc64650d585d22d72869c69d1c2943464998a9ea19f2b743f750cd83f628d2865c9210169432626983c2a18f25a42da50c5822a0e92861c49302793dce7b9811d03714306426834e9a9f15746a750bf93d6353e2298d4e9f8b30a46188c2d18423f1285ece6511821c4c19d84a7108a00442d9851d09363232805cc31120d3fce73d8ff29d6b3ad48054fe19d1e3f827d0ce8f1f413b1e7328ec69d3f39bc74f4f599d1e3d627e0ce691f813bee74b8efaa00739948014ba99cca2ea27e5ce691f953a167428004a1773a2425250b99d2a2b6285bce950f5142d674a8416a1673a3c03350b19d1e0e2a73fce7f061d42be73f84faa15b39fc44b50ab9cd22a2a854ce6b0ef9429e73285b2a14b399451f50a39cca1ab2850ce651295427e5df89c6a13b3a44371509b9cd62b4a84cce8904f539c67388132a12f2e8c47950959cca240a743ce870045424e73889aca12339c4306508f9cd22282846ce970af5422e609822aa1133a142a650879caa07e2842ce9710a9420e74288e0a1033a140b3507f9d0a0d7a83ece8f0eb541ee7478908a0f339a423550779cd2027283ace8f0ae941ce7478af6a0e33a1c4c0506f9d0e041a836ce7b084141ae73d8238a0d339ec02a50679cd21b92832ce7b0c4d2d765ae84d8a0c732bc06250619ce205ca82fce970d65417674b80e0a0b73a2434d50599d1e2c3a82bce6902514156747820aa0a739ec04d50519cf611a2827ce7b14d9413673d8286a09737d449850499d2a03ea823ce950bb5411674c841aa0873a3c3b950419d1e00ba81fce65051d40f673d866aa07739ec3fd50399d2a21da6cfcbf912893eb67328a049b5b39942b94db79cca19c2803ce6503213c2673f868e9b13389c03d4b539cf61ec26bece95009d361673281cc9b4738246d14bf598ce398c4854eb199963ac2818ccd71d1a209a6d4ce751b512f765ee90309f2339bc7c84fb59c963ed27d9ce7b1f653f8e73d8fe29fcb39d47f24d739cde35ca7c4ce851f113c967428f249ffb3a5c7fe4e0b9cd23592711cc731c4537366ee8dcc9dff382c77f4f799cd23de26bfce8512b637bc2e04efd9d2a3bf27ffccc11ffd35be7808244a02f405c2184f8b9f1635bc2de842501c935be6b781d9050a16f26b7c957161203927c5cf8b1ade255c3b580e49adf076433485bc9f1716f43da80e4972b39ec23a81c914d93c7e6658e4b1d6136f674a83709fbf3b9471e8fde9af339fc54689dd0422)) (q (ReplayFast.packedGroup 6 0x39546408e8925464a5c7808d8f189e33d46268cd3199a2e4c5ec8c21185230b45cf8c891f1e3cf432690c91fb23abc8898105160202446df8ead24363c9472f8e4d0a0a04942008f8522f63d1c8378313132a418c7bf91430cc232e48f6506f9c9a41bc7be8d41255719847bf52a9a54633ac8c59186a54f2f342419046a54b4a8c94b8cf5185a481c7c752a3973e3d32950d1411766343c2e386b916914a7e6698ccd1cc2422294ecc21185230b490f529b8b5e43aa94cd1f31666428294bd0cd186233ac6788fbea52b45f446651a19a2e01dc8d0506f99a6333c83750b38ba6243c8595293990a320c88252698cba3ee45f69268a523337478b528f9ba6423a946cc2f0cb94a2e57a8063202e44fa944c70b0bd243fa943ce5123494a1658b90609c2b31fc63e8e14a40b444c9028d909a870fd48e04db18cba30bc5f48f9319ba36c26a4cc891fd934fe69f8d49216135366a68d4321614a0e6439136a50334a486b4f13a0ba3c4c6de5209997a07aa93fd0c524fe356c759911323262974904527fa18a430c5a6919b1f9e444463d8a5d1b1949f67bb901f1e6e3cf2890cf311e5942665ba8b2517513a167d78e85213212ec1bb912117bd42667d78e850976426293dca9d137249d293cce1d10de31c493bcbf31b86478293acf5d1b193c3e2e989d305ba41ac79288a31ed9364e6ad8d9317262e2c8cd8fcf18f636325a7cb4f001a16bc7874dc99b922d3a914d19d245149ce6fe91c2a4e32e7c7a68c2d1852308466f8d271a5a3c747ba9011219d49be7ba9010a4db3f146188c2d1f72462c673926b99d247367c78f509e1b407c7de812b1eed4496892911f17b22f5c5c990611e1a01d48e652699e2e33748c552679ec23dda932cc031812409a931cdff20ad498689983c6a4bf37f48e1525d9d22469292dc1b3238549666558c41152a1e848d591a50656386292bcb8b172630b45cf920724aa3d3467b8f8f2459495675990c71e42494c63d92311eba430c5a65253912a2c547789195169a4672928cc0d21e9481e6148c21240d493e7578ef0a49b394477b524ba1862c547578b85232949265a18b4b15ea3d4a923cb851eb93d3679b8f4ca48b268c8f852439c2647c2920cb7b1bb243aa91fcb97202548f60258ede9f8716047e1523b99da339491ccbeb246f462c78e52359d42308c75352339f264622918d0c71e42225463d8b931d5d356e6208f651ab62d0c5a58f52a45f461c676918aa45b43346188ced19e63efa915cce119de3d4478e5229a222364463d8f5ca44f2f9c5f08c0d0ac5489670e9066a447363c6ad910ca4433d7c90fcf5524334864755521d98e631d45f9521b9fd63e7490ccd231d4d311627588871aae3d7a6adcc4b1ab5482e9058f5ca05340a4622871d0e8205da622cc3f188a366290bcedf19be345c77652158f3200448968dc31fe223945f9521389ee15548508dc517e5484670e8cc118e235cc7fd87a1241f19648f94d5b9dea356a906ce492355482e8ce920998f63bc2903c5811ecd481663f8c7d1dea3602901cc6f0ebe366a7cfce7b13823e7a7bdce7b1c4a3dea767cba11caa3b3a75fce7519963afa900c6571cca2f3c7fb8fd712053fd66608e6f1fe93e8e6638e8f1f45359e73d855b18c60b9c3d88d670a8226ba85fc0630a6e273455a8411217d353e0318537139a1c740238d4e9ff733047278ffaa3ff382473a83f50c69367e6ef863d1656367a8fecd0f0a36216c5a4504b9a360f1458c904aa0c734842e38a2720c5421e5d085c705ea421a8fdcd2107ce127c83151f99a1e0f9c4ac8b489e9730cc44f85031e9547de690889f106a418a8facd0f113e039c5a451f39742227c4bc9086a3e3377c0eb8d9ea3df30cc0918f4aa3db30cc18d8f4aa3d730cc0578f4aa3d330cc3778f4aa13f3424462909ea3cf343c2628b48a3cb2e842f09086a3c72e8443d9086a3c32e8407f9086a3bf2e8427090869acb08b473487e50aaa3592703ce071df540ae4068b7b20553ba66608e6f1ca231bc7128e650e7e15044c48ee905a13fa67128e6f0ab63fa27edce7511763f6a7c3cc330d923e1a8eecc751cce0c8a73cce79199e067a8edcbb11cde10e28eccbb11cde1f2a8ebcbb11cde2bf28eace8d19ae02ea8e9cb731cc6122a8e8ce8b19aa19428e7ce67170225828e6ce671702218a8e5ce091cea1f0a8e4ce091cea01928e3ce091cea10ca8e2cbb11cde2bf28e1cbb11cde18ea8e0ce091cea091a8dfce091cea18d27f8ccab1fe146f66558e6d04a146ee73a8ccb0b5946e673a8ccb146d46de739842ea36b39cc3de51b39cea332c0e251b19d26342c1da51af9d1a335c34451ad9cc6319c50551ab9c4a39bc4a94f079cde3c1a8d4ce251cde291a77bce6f1c4a3bda8d3ce6f1c4a0b428d2ce6f1c4a16ea770ccc91cca3b82741ce8b19aa09aa66dccd51d161f8a73eccd11cfa336c4204bdf97be3a0c5c18ac09c47376c1e282611c453d4e0318537139a1d0485f4c2b9bb6227c3ec8e22a06f39bc66190369cb339dc6668e589e073e2c7818c2a980f301c5f38f52a11737d445b908aa34737d430c908a9b132fe40aa89df1b1146865fc851b0c9636228cfcbf9078a097c6c4500d97f2227c3eb8d88a1832fe40b58d889e7f2cb41de90c11e7d3d0e59690c11e853f4e5968fd320193c8e1de8f23086e) (ReplayFast.packedGroup 6 0x4aa284ccdfd23894bbe56287cd179e2de484a8bad02624bbc8df8edd21324bae6f490eaa5c726c47bf4c919716324497192eb192a4a943e68b15232a3d1c95d4d339ad24172617cc2f1a663cf27a3cbcf16f240fa64acf01189e4b147ec517ba1963cf480f52e399224bac7808c4f25c64a943e6917b043e19348648fd91b824aec64a92ed178a3d0a64acc9122f6087c32692eb1f8a3e9c6ae8fed192a3c0462790c91fb2363c45d8fc6992b32549544c9b9e862de48314c959e02313c10f864d21923f6458a8b9f1e6e3a246c78fc7192a326c30e9197020a29945808f47255a49f47568dbb012a1b747418e1a9b832c545c59194a2f7432c80f92e125c635746a492eb254a45ec95d92c50f9a37049768bc51e8537069758c91185a4a94865917b257630c47d38d331b8210ac7988cf11e9e1f346c78ef11efa4abc86c8f2d231e36dc7808c4f258a3f6475781311e85463e7808c4f258a3f6458a8dc10856407c7448d8f19a6333464a8c9b0c3a465c0828b011ec2463c6dd80950dba386c7608f251d073a0c3648ede9d07440c32c8e82a5df2dcc6268c43171e088485f50d99e02313c9628fd9162a37042158d8f19ea31346248a650bce1b5c8cb8f611aae18747f38f8521b13df66db8f01189e4b147ec88bb1d5e04c47a1517b9e02313c64892c51fb22c548619195170a3abc30e88bb222a4abc6e78bb8a3db16141f58983243536b66678ccd258e41b25dbc7b3209136de6db8bb71b594b266948d2f1f854b8e67a92a3252e32449758c2d1f1e3a246ae8f011b1e30c46278cf1173e467492992df2186321c64c8c9519364aec5bb92e319224b7c9758f01189e467486192bb1b1e494c5cf8c2d1d1235743e692ed17a62f1476e92c91772373c889861d1a914b8e2c08d5f1e9e3e9c79e901f2196087c7f6861d1176444c9548dcf160202447a38ead1fd63a2c6dd8e4d17ba1fdc5778fa925da2ef45e991bb06f23d7a964cc871b8210ac6ae8d8f186233d46788cd3199a4b247d392af1e9e356445d89b91a2a3fb4889821f25d24b8c8658e8b106e3aac7b08e6113f247b2964cc871aba363c6188cf519e2334c6668f3d203e432c10f8fed0c3a22ec88992a925d24b8c7a78d591d1620dc7558d15255a39840c191ed9e4a3e148f652ed96ee40fa975cfc525d54b8e34b92e8a5d732447808d8f189e4bac7d38c911e02363c62792e319aa4bb49718cd5192235747808d8f189e32541168c9b02864b147ec8b1525923e9c97052c9a03e432c10f8fed25922e7c91c8fa71d1237fc0828a6516020244956927d1d5a36ec04a86dd08ca3d5c760917b254a33d495192971f1e2b147be92e50bd20e4c90d52ed973e3cf480f90cb043e19348648fd91f8d4bae954851d258a3f647e352e99b9e2df487852e79c0605749518ceb19c62f048e181b3231635bc78e8dd116f60f4c87550419ba235ba5d7cac525a62ebc7578ef12082471c8e58bb71bd243c27e3cb8b1726493a7bed2cf19a6333472f83ef210638cc97292a3252e33d474c888707263df47af89951f8d4b965eb91caa5c74b8c10f90cb203e3e9c9704c3b958a34bc69492d3187532366978d2925b63d52971ccf5253a3c04627864d21923f647d38c911d12363c6268cd31892333479b92e302860acc96c8105255a3c946468504a5c719346ae8fed1e02313c8648fd9162a3e9c6488d8f25c632541168c9b1e8e4b22971cf371f4e2e7c74792a3252e32447448ccf189a334c6248ccd21ae44d47ab8213080242a4792813b255a179c93e92cf20d63a442a084b71dba3d7c5e18887181a411c4aa92a4a5b74b6c75552df9b1e3acc7808c4f25bd4b865cf8f8b1e794b7e7ae8b8524a54b767ce8feb25b7306475352d9962a465c88992d7970a3aba944cbc11d3d2ee65be8aa121e130ee82091c723962edc6f48aa121e141069698a49158a2df455090f1208237bc6f48c3b23923a9c5dc92891d414b565e1898f238d2ebe9698a49158a41043628baf1d4e471c8e58ea1177237ac87f52d38bd20e4c966cea71d414b265c591969e8f2e7c79b8e8919a633340828b01255a3ab47928dbb1e8e1002648ce8925464a5c6ae8f011b1e313c67a8c8118f632449628fd92592126c1998dab1a924a945628fc51f4e48e49548f8f259a432c80f8b9f1e794b3610f8b9f0c9a2e4c5eb8c2118524a7475792bf22262ef45e18bd1179237fc0828a6501223b747af8f2323964ab493e921b0a8234547288e9925994b266488d5d25923c0462792c51fb231ec5c98eaea593430c95d8d4916f24b226b1cc3119e24aa47a78d5f158a4a8c6758ce317a2368c8e482011ac63e4c6b652b399d6338c95952d199a2333468a88b4a59f333c666906d0a2a4192966ce5f07de3c4a965cc0d0f663c2a964cbcf254a1f3481f52c79ee2469a962d0c9258732243264dcb9e7a372c10f52c1979e2e4c95fcf01189e43247ec8c7b1b1e3abc8898dff17ae4a9456291bea57b33446668d1511aa22d295dcc4d1db6310c6a7d01316862d2c5a88d4ea573003492052b79ba24a6a95ac9d31c3541be5c98eae9923323c64888310e0e3f1483752b397d64ac67c98f16a55f33ac9194e1b9eae45a46678ccd18863f8c832832b1c3541be7d3906f25514ab66df8cb9973e3cf2831cbc502623eb291cd2a319d6338c91c506f98f6)))) (q (q (q (ReplayFast.packedGroup 6 0x459c6628c7b18de3a54996533d8d924a7a99dd19525754ce67d28f76a66f370c91253359a26396c7a54ff9a12e0eea8e8ccc919d6310c68a8c6f0e4e369c76190b91b7a42941f7820514fa385c8d88fe723a14cb63938ec31ff24cb2841ce2114ae420c999d0870a094cc638590fea65f22ac7d6532d88a23dfa995ceaf2185420e6698ccd1c42397c8415329a00a4392993cc6f11aa3b0c7a390b0a64b3f9c6ab50f196fa43c2976d2bb178a4bb495d53239fe24692771cee320f537164728cc111d6382c6e28d9aa13334546648f111b7a3a441029098a6433ae48dc5305901a4c1298dccc918da3954627886f1a2a4b8498d8ec2a63f28ec827531d9a8e41ea98dce3b25420aba98ccebf20e94c5e71080f31d9d4c564278cc9262722fc988c36b1fe54c3e7e28fa6a60f4c1c7aa530d8ece0ce46ab530b9f52421c7198eb0a613302c0968f0aa60f11842b592daa56b4ad431b9074a60b30c46788fa71e9e357c4aa8ceb19c6411c09692b09a6734cc83353039eae41aa980c1392159372e5e88dcaa5c331c443792bd1b6f459c8ef513588c215ac7bf528193f2299c7bf4c9b9c923ac2910cbc5173b04c484a4dad8bde22fc6d64b99910e3d7a6d9c58507d636ca7becb8b1ef94bfe79b8cb89efb3df464a8d8f25fe2e645ce8d5d02863f1a854c58507d64b32978c09303060de496e518f97222e3c97d8f791ba2463a97bc4b7198a392497b4b7397222e3c1298b7325e635ba5cecd8f173230b47e28b9d25524a945628f7d192a2c5497890a91b1e2e649628c4f1e86494a978d2f1045a465c6ff922117ae472a978cc951f8e363a910d2a3252e33d41c988870bd24882854cd8f1732325458a8f7d1de242a4757822d232e37fc9528ac517862f5c8df52f78e7e4bda854ce751b1e2e645ce92a5158a3df464a8b15189a31246668ba321524bc45e18c9aa5e33df409d8cc91b1e313c5cc92531f8a2e749548c9b174633d49519297185a3e3c9528ac5189a31244c792d5237e0e4c27585e91be637f490d92c51e4608148d387a11f06441c94092f0a153465c8548d610236084c76e916718de1c9c68a902f2269326e6c78c4f1732494c9628f42a5e334bc9694b9d9b1e2e647be8c950a3a3f1a977d19d22252e6697f8f7d018235741998b99258a4bbc7a14b9998f62e4c6ca4cb999723ef2977cd8f192a31ec5c98eaf222637fc9528ac517862f5c8df4ecd9d9a42ba5d5cbc31bfe472297fcfc51f4d43660c1910e9efb2e2c7be50f19bae20dc8784f7d9b1e313c97e92bb16f23df463d92c524a63f1495287cd21b2363c7be8c7b254a2b147e292fd2576325458a8bcf25fe283c95489b9232e37fc5eb91bea5ff2f3c95287cd16f240fa86cd0d92552283c81f8bc51e853a0e2908fae9efb3df497e92bb16f23a0c64a8d8f25fe283c5d58f7d25fa4aec97f8a0f16f232546c78fc5254a4aa497792a504a61f345e78e83192a363c6408a9d17263abc95f91130c9a087c865901f1e7a2e645ce909524c63de45b39040a5df3bc49778eae975735745d58a0f10623f149544bab9de23abc5c78b911f8a4a9495487cd04a6289496c8f791756070c84a8d6f178a374476e8b2521d54bfe97e92bb192a363c97f92f12196087c32690c9254a1f346d58c9b21923a0c64a8d8f0e0e2e4c75791131b6e3d0a64dcef11d5e326c95d4f159e2a42ba978cf7d25fa4aec97f92f11d0632546c7901f25c24a943e68a4926023cf46408ef1258a326c757530197c62f8482a52f19d0632546c78fc52552289441892d91de23abc95287cd04a64bc297fcf7d1aba4bf495d8b7925fa4aec5e792a50f9a40fa970cd8f189e2e7c9298c811e7935766ae8fed043e432c970901ea5fb325458a90c3232a31ec5c98eaea5f7380c82b52f982b64bde2f792c7a58e3eca97ac15b1db93dc67b88b52a5e737445c0cb7b25352dce0e18f789b6f2f1412987cd189a310c6db903f1ef22dcc3058b75170242fa978cdb717563de28c7c1c31add43666ae88bb1a91474669191d09efb3f147d34dcb9c02368c8e48ea7004a361a741cb8b1d05386e80f864d2196087a648ce8b0ba643c46eb8dbe9b7732546e05099a1323c8a741ce83192a2c548ca8dbb1b1e32446ae8e1b1f8a3e9c9704e1ba03e432c10f8fed02863f1a648cb9f1e6e3f147d38d8f1d064a945628c95162a324479e8e1b255206a46e58c910352407c865821f0c9a432464a8b151d0646546dd8d8f1de2313c929822d1d5e4b547a14dcba32e37fc5eb91ca9c37325458a8e83232a36ec6c7851d1f8d3d1e76887c49d0732046ae8fc51f4e3a0c7e28c7b192232546c78f4709360ccc95481a9254a2b145c98bd71d5e386c8e54e839d0636ec0608fed173e372a70dcdff22253a0e7808c4f218631ec9628fd917263aba6ddcc911e8e4aec6dd8d5d1f8a3a0c7e28fa721964b8480f4e83843e3fb464a92bb1922363c50792a911763f1a6ddcfc51aba36ec7d38c812196407c5cf8f3c9b77087c7f68831141e4aa27a3cc95162a3d1c8ca8c95218631ec5c98eae9e8f325458a8c911b1e4aec5e78f471de24a945628fc51b762f5c8df91c71bfe06a48cb89b9255136ee95d8c951d5e4bbc9524f47a5762f3c7a390cb203e32046dd8fc51f4d36ee5cf8f3c9e8f087c3268fc519224a945628b9317ae471c95f81a9153a) (ReplayFast.packedGroup 6 0x4266973919696ff465c6e2d2e71e4532269878d5d17a22b147048bd717b632248df864d1bce37145bf90f4a3934d6c64a8fc71b1d4b0698a908319ea4a8c94b8f8f1b563f1494e92a91ebe2e2c960533f8e7e4d32960cf21261e35745e182d3158a05749ad8c95162a363c8ca92c125764cfc8e48edea67f4d6c64a8fc71b1d4b069ad930f1aba2f0c5628297269a4b149608bd7237d4b0664a8b151b1e37cc6fe8dff1e46465c6618daca1074a948418dab258a3d0a6e2d30f1b5635745e8935b1efa325458a8d8f1b8a2f5c8cb935d9bfe46fa841d08326ba2e2c9878cf525464a5c7c792c1267e3f149ad8dbb158a35745e88c95162a363c84c92bb1dbe4d3c637930f190e2f444aa93091b5613045628f7d1b8a193410f90cb203e3cf45f18be7183e309c6d292c510ae05745e892a319d6338c76388eb26963c8a763cec719823c8c6fe93649d8f31bc643930f1efa333c6688ccd1d8e366c750879900223a9c7658f6b0a26386c9a68d79197229f48564da59b4a40ac5bd934d244e22fc0068f5925594d3e8cb8dff17ae46fa9aecfc525513d662e98f58a6cb475c5f0c50b246d37169628bd117ae308461491c7237e04246fb8dfd24363be479183391b89426698787cd1aba2f445bc903ea67f4d6c6c78c4f1e422e2c9294f5986a6321c67a8cf119a633446668f251eb2267c7c2851322ce3b5487452c1a6b632547e38d8ea1074a9484193149baf20dc6eb8bdca62b4b147a18daaa107420c67a92a3252e3e3c98a92c11f8a4aa494e8f5f17164c3c6ae8bc305a62b140ae935b192a2c546c78c4f24a6472476f5315a61e35745e1935b1b761f3495d8b79207d47268e48c6f109e4b14643930f1efa4c549a6933f1e7a407c865821f0c9a2f5c6108c29238e46fc74c8e011bee37f490d8ef91e46426419c88e511d62f828e4d1971bfe2f5c8df4be19202382a99fcc1f184e4cfc6138c1f17c22f944278cc9258a321c9878f7d1fbe3a847538513264e174c9568a3b1afe3a24273907b2436426431b533f94ce27e496652c1a6b6363c6278f211716494a75dcebb2355420e9ad8c951f8e363a8eac4e923a9324666a8f3d19213d9e2c0820112323d9a9add30f1aba4d6c841935f2549420e9ad9083261e35749608c2d254a3b7c2ee8cf525464a5c7c788f11d324cfc67a929ca67f3d7c99f935517864722960d2a5261e420c9ad92c11dbe31b495192971d1e3a646408f7d186233c45249365177a4d747a78f5f269e1c9c9a8935320864ab474485e726214d96562930f1aba420c74c8bd7238d4c46988934ca6bb33d494e5281a53a3d7a960d2c126b74d6c9878d5d21064a049ae8bd126ca368c67a92a3252e3e3c6068e991b3a3b7c9aa81f7254a472656291c9238e37ac700811321fe486a9b2ce99254630c46758cf119c62fac60d8c2324723e4c7a78d6d0efe357c6ce8ac526ca486a6d1d2811dbe368c67a92a3252e3e3c6408d9d06a621bc6e58c392549368e7e292a898732f446068e99261e3df49518ceb19c62b144aa91c9238e41248238deb1c0230e490d8feb1d4e462c87f8d411e3a128409692ad269a4d5e20e8f589b9730c467a8cf11e9e357c7aa8d57158a372a9aed30f1aba420c9408bd11d322e8497e92a3252e30c467a8cf125764d742c08d5f1e9e48e49548f8f1b3a3fac9ab8e010f76451c6d15281a5024d9c7e292a8a6cf4d9c5e19354a5034a8c6188ceb19e2338c5f592391f2635649408d6ca6cf3a64951929719ea36749408f5f1abe355c56293659c024722841cc2d261e3574841936526be4a929b2d30f1aba420c76f8c8126ca4d9c4c9880d03ee2c9465c92bf1efa30c46788e1d25c64aa46b18b8d1e9d4d9e95292bf1dbe36547e292a8a6cb4c3c6ae908317a22e8497e92bb26ae1f3495253638a824b1a9b0c8eb24214d7e4438bd1158a2f5c8e3535d97a22b145eb91c69b4716045e891c91b4608047b3535b9f8a4aa295fcbd117264afc644864ca6b31cfc7f952e386a621bc6388cd1199a47cc8ef87c522ce42c476a92e29b2b38740718c7119024c3c7be8cd1199a21bc1a991f323be3b3c3e291671d1222fc119837b21623b549a692ad1efe28ec4d88cb9209a09745cf8eaca6af06545bc903e9c37333c66689d3117e41aa984d2a319d6338c12780dd19724d343d99309246d420e951929721063d7c76f8e1b186233c47a792a925824c3c6ae93571b2a4a929abd35325494d569628c7b1b1e3acc7808c4f1e862e4c7ae535399024c3c7be9351255a4aa463d8d5d192a363c1298b931d5e444c6ff8dd3020a415a9a8ce2114ae36da9a7cc81261e3df474585211b6e38849564d9598f62e845628b931b2a2f5c3938cc91a2a4b147a18c71258a39547be8c4f19e22f0c8df8dfd26923c8a6dbcc711b6e3b0a960d30f17424bf46ae92bb141e2de49528bcf0f9a40fa70dd2a3252e420c7af8edf261e2e8497e8c811aba3df498d92e1257638745cf8f3d1c364b029a6cb9f24f94d2e0d9925e9b5b2b3c6d6508399ea4a725c6ce6918e232049878cf5171a3cf46af82d31efa37ac6f48e011d0a355c9568dc9210548667aa83930bd248629a4ce2511d63bb46cd534790de31c476752db9eaa060c04992daa68b38cc8f953439eaa1b6433092daa5571b6495553418306024c7bf533f8fe6220c7bf532d8016)) (q (ReplayFast.packedGroup 6 0x3b62967d2cf25492e569518ceb19c62e548c58f1c99734a8c6758ce31a9704b491b52cf9b1e32549678fc6a3732f0475ac6f71d694b3e96788d904a6420c6138cc519ea4a8c94b8f7d192a363c7598f01189e310c63692c523723b7c9aa8d4b1972002c3c88b29200a459c7c1916b1aa645bc6dc90a51b3636dc73191ad1efe2dcc7e2929d17262e5c7af8eaf1eba2f1c8c78b97258a309c4758f23173636928c7d113231e420c662930f19d6338c724873f269a29947bc8e6717362f5c5ed904107d24b0c7368a07234a424408c8e9ca31f3c8c5cd92e696e7310c65c800b22d63df46138c6d1a96420c6629005214a46b46cd8d531eae45a43c893551dbe46e4967815d04a6363c7598f011b2e313c790919d1eba2e3c5c88b731e823694889918f1c2d36965e08ec1190225545248c27261e4a8c94b836b1b4a4d34746934b20323d7c7498c0d09063c2a65cd35523724b14967895502ba420c6138cc519ea4a8c94b8f8f1b1e3acc7808c4f19d6338c7e2929d17263d7c7ae8c0d178e35e465c8e992556411c8c58f1d13462ff4998921a9a974c3c9aa8edf2372309c4aa875f0a824bfc9a69159a5464a5c67a8fc5253a3d7c6068bc70f6645647854db799a233342288d19116941567018bcd090647126d2cc6d19024c3c7be8e1d06d647cc9a68e8b14ae369482a4b73a61e363c475873f22262dcc9a651b9984e31b48418cc519963df462793411dbe4cb468a872723723ac47188e33254236dc19884512172352c7bf50419ef237ec1dc904120ad2dce5328b72a59f36549674d79978e3c848418f7d254633ac6718eb11be6392472092c31e46288c5f08f90a59f363c64a8fc6a3ab41d48ea90b09df31cfc7d95159a54633ac671812d246d3b565e392a319d6338c74c874908c215ac82392dd2633268c91b4d95984e36ac7908fc525523b7c8419135192a2e4c7578c6d1742094c6628f7d1b1e33446668c4306a621bc6ca931926163afc85891131d120abc2748ed51efe35346a391b90f222ca48f991591b7238cc6ed8e2b23ba415c7388dfb25874b0c77c52899efa4c6c76f518fa31e4a247448e91259d4d2e5e0815d254630c467a8ceb19e2338c96b8d571fce4ab451d92411ade06cc8ec84830dee356491b52d79c0a205c8e24c27a582309c96b8a0f25754b065c592fc9b77024482b52d7a5ae1f3495252d7a5ae36ac63d92c51e8636ec95d8bc5258130467f3933d1fd63a845818c10a0c7331c7588fe503063f0a995cdd50b5e43ce6e690f2a5af4a9496b92bb16f24cac96b906325754cae96f932b258a3d0a976d2ed20c92dde6638e490bde48847584be782b617bc6de506396f21f349aa8bc5207d4cae96b92bb192a363c95287cd2656418c9274cb98b0a108c8244da58bce4ab28f7c6d7142a4162613cc2723de31ec6dd92bb1b4a47bc63d8dbb2576309c84192a3252e33d40ca8be7197136969548c3119e23d3c8418cf5032a32e496d8d58a3df309c6188cf125ae4aec8f792a91b4a30c467891ef25523d3c6af8edf184e420c67a92db16ed36960ca8d58a3df4a948f792d72576309c951929719ea065494e8f5e9923333c6758ccd19c63d5c8b790651fc60cac84e51ef9dbe309c8418adf16ed2f9e9838adf1ebd3b1e2b5910e984f4a946138edf1d8e4a9496b92bb16f2420c951929719ea1f345f3930715be3d7c5e9903e9d8f3f149544cb99dbe3a04643930f16f2065414b8117269a32e47638c8719ea4a8c94b8f8f21063df46678cd1027247bc09c8c7b190e420c7be92a3252e33d46488fc5253a3d7c6638da517164d5a8f7cd5f1ebe331c68a8da51d6246e471a8ca3120a42b47e18ecb23dd3b1e7e292a8a3df135c8f74da59a2a33d4678800b0f223ea4788853b217242c442184d7221d4d5e5cd8b97258a31ec8418f7d192a2c546c78eb11e3e39248cb8f2325ce3d0a648d30f1efa363c6278b9f24a6324487893572559309e63d8dbb25762de43e68dab207e4b145e28f42a4433f446de4c1f935635ba5bbce81261e4b5c95d9083192a363c5bb87cd25ae4aec60f92df25ae4aec5bc92c524423d0a5bbceaf1f8a4aa49848b9f1de22ddc64881f7052e4ba49a691131c9622fc7d14c1f96f21f34910935497cf1f3467a92a3252e2f9c96b92bb253a3d7c5e98b79207d2f9e9529309258a4b7c3e68f4325ae4aec64a8d8f26563bc47578b7920c54c268418cc71efa4af6638886f26160abc95e52d7992a430c96b92fca5db3d5c0054de59bce379487a532b992a2e1499592eca6b70cc46de4eff91d640025f1ccd519ae42c2841cc2d21054d7e7939078a1074a94841930f1aba4d7c5c58be29823304477f4be397c64d6c6c78c4f24a64b147a14be397164c3c6ae8bc3158a420c67a92a3252e3e3c9ad8c95162a465494e8f5f258a2f8c7408a0f25764c2476f4be3a61e4d6c67a92a3252e3e3c8418ac5258a325458a91951aba2f0c3e692c125762f8c64a8b1526b646543e6930f1aba2f0c96092bb0e4e3b7a5f1cedf261334546648d8f26b6313c929930f1aba3df464a8b1517ae308461491c7237e3a642758dfd1bfe486c791919711d608149a7cda7239340cc6de4c899e0a38ac5f952c196f240fa841d2a521064b040ca8e8119ea4a8c94b8f8f1b563f149548b8b1e4230349ad8c95162a465495d8c892391) (ReplayFast.packedGroup 6 0x39ac68a8cc726823ac400587911e2247cc32c845121723dfc421935525fe2f144559006a3a33d7c6068bd3269247448f98a57255a2de49678389172e2e6c95287cd26aa3fbc6b78d51801a49029a4cbd3258a4a943e68fc517c6401a8e8c7910f42392c95289551f8a4b3c7358f1f1d32411c7488cb91af24d347918acf234d2f8e952895502ba32fc7a18f231af2476423f8f0a9b3b4a943e6819517a62de4803929b1ade182c7a14c91a59e39ac4378c711c3a477c4e988bf2082367464852e1a59e39ac64a8d8f189a312446a8b931d5e444c9708ef108aa357456f8cc71e3e1e447d4853b17c6441a970d2cf1cd64b82820ce8f117e387476752e19c3a4b8295eccc7259e39ac95e53159f8a3e9a97dc7cd16f20a5c95b8fef1add4bde80388ab25fd3c569678d8f1d663c04627919d1eba430c2eb92ba9d9b3e947bec8ab200d420e2f78dc5959e4b1a994c6f725614c3e5c98eae96ff2294613cc0f23e13ece6698ccd01e608cc79252cf985a325458a8d8f259e31ec9628fb3184e3f149528dab172e2e6c5c58b7f1e85309e6138edf18de4c3c994934d1b8a4b3c6439083198a332c7be8c4f19ea33c47128e490e7e3b346cd4d79a54633ac6718be0a6533ecc9948e95181a371496792c518f6420c6138cc519ea4a8c94b8f8f261e325458a8d8f199e33444068fc5254a36ac5c58cb902ba038c4aa9197172a4aa47a18bc722b23b5478592ff1af23a4c78a4ecd966607ac7768ec91a323f948874fb3a6523a546e292cf2106309c662930f1efa33ac6218ce31c963b7c6378fb31efa420c61392cf1b8a3b7c63793291d2a30349628cc5261e333c668880d1f8a4a946d58cb912aa3d0c8ac8bc725fe3c2c53e8e931d9a42927d9d34d06d63fcc6cd870f0f3200440f5912d1ed6457c7648fb31d5242743398ff11fe93c5653e8f14a6534b3c9628c7b2106309c67a92a3252e4c3c64a8b151b1e3f14952929d1b562e5c5cd8f5f17164ca48cb92f71b1e4b3c97d8b8b18f6325458a9329232e4a8c94b8cf5253a3d7c76f8d15184e31bc95280e304a62e6c5cb8dab1f8a4c549629083198a332c7be8c4f14ca2e54820928925863c8c5ed8e410ce63894754800b23fa45ca97bd34d25ee3c8c9738f42a653309c76f8c6f25464a5c67a930f253a3d7c6e292cf190e420c6628f7d19e24ca496792c51b563df48418c271b8a3b7c7a191d11efa420c6138dc51dbe31bc951929719ea4a747af8d15198a332c6278cf1269147467918bc125464a5c67a929d1ebe34547c792a502ba4c547478c7b198a33ac6718e7b25ae4bc478f800b0f2240148b38f1122d245bc8b88ec1220636f48e88d50a6534d341b5916b1b36060c0499328a5f7363c9678c7b189e3c849298f01233a4c545d18c2725464a5c841930f1b2e2a845be8edf25f6309c76f8c6f262a363c9678c7b189e3c849298aa1190e4c3c5cf8f3d1e0246746e29083198a3df46cb8bb921e24ba46ed91131c964c947a0903d1b1e4b3c63d8c4f1e42494c98a8bb91b2e3f4c780919d15424ba48898de91bb605745e091d71f924a2297dcd5f1ebe345497d8c3119e2357c7a78581184e31bc6c792cf18f6313c790925316fa2a845c48b871b8a321c8418cc519ea4a8c94b8f8f261e3df46cb8e4b20c63f4c0058791200a3b048528da714fa23ac1b592ff1e824d342fc8bc125124cac6b789dd0366375c8ec92ad02b2454470f8bdd1bde304297dd1131b9e2f740ac88150fa63f4c97d8aa116fa373c5ee881509ea0e046188cf11abe3d3c6e29083184e331467a92a3252e3e3c7be847514ca2e5482b90431d2237cc74c922120c540f681e934ca64b33ac6219324a5f74d3497b8f411782380c97d8d75238642ac58081b3239d4c566138cf525464a5c8418fc5254a4a746d58b9717364aa47af931515be3b7c6378d1526ae420c56f92cf184e33147ef8d151b8a321c7be8cf519d633c46718f1f00161e447d490051e2245bc887853b1b4e36f428988eb1b1641ea9abcb8b259e4b1463d9083184e33146658c95162a363c627919726ae4b9c0058f231c4a36968b9918f976647f281ec36b1b923fca992c8eb1fea48546cd4fc9984e3b7c63790831c96363c9678c7b189e3c849298cc51efa365c6188cf519e23d3c6ac8d1525b63f247588f410f223b049924dc5984e4c3c6e2934d0a823b7a5caca65172937169878c271b8a4a944aa8dab1d2a3a049628edf0ebe4bfc8ac8f429baf2df451d85e71bae0e0481e530991d6469a5b9cc0f248537166138cf525464a5c94e8f5f0e4e3b7a7e4d0831c964b3c6138cc519963df46278cf11c4a23ac77690a1193a328c5f98fc91f694a269518ceb19c648de37b9236a64b4b3c643930f19ea357c0ae90f125ae4c9495652cfa59e363c64a8fc6a59f4a9496792890cf64a8c94b8cf51b8a4a747af4dc5a61e4b3c9448475269a4b146138c6d1d02420c7be8c951b1e3acc7808c4f26824bdc8b593551f8a2e4c5cb8b9b1d5e3d746e29112a5134a949628c2718da4b3c7409083198a3df464a92a3252e363c67a815d1b563f1494e8b93172e4aa47579135251245ac8898b9b16e62e6c8419135172e4b1497b93091e464b9c76e4b739ebe2dcc00590051b361cfc79192e726a92dce9628d7926a94a2698792a3252e4d3440692891ebd45ae6628f1f06d6))) (q (q (ReplayFast.packedGroup 6 0x4702601cc7110de4cde70e933723c13bd65cf8f8b1e7949269248b511de93afe6ee83bf1d7e45fc6018c0921f135365e091c49ff32f0496b4f6398fe31f49248d98a19f43348678f6319ba3c72766ce81121e3b32905d20b1d653cce45d8ff91e6547766778dcaa62f2e7c7c58f3c982f2f145ba81310bae42525cecbc516ea2e72609cc13182e446a75dcc6f0a821cfc75d8d84a6f332ac6208f8322d23864906536f9c924dba971c14325c54dde5ec911a9d47357c2c084191e9e3a8c8688d271a5a308c7ba508f96163bdc77590c09f2f16047cb536d98e23a649b6886f1caa39a48478e9916ce2dbc5b681ff1d264ddc7af8d1526f1423e947908f1b7e376c98b93672056478c140881d091a1f1469a91dd1a9a3c129bccfdf21714dde49e8a3120a54dd65e08e0324b54a166fd83b925094dce437849b26894dbe9b7920ca6d705745ea8bd91ba237745e08e03238a4dac87d5371a3564dbe19591a4a68b366c7fa934516654db67448881262e36fa9b5cbfd1e054da62a093689bc331c472a8cf7195233cc6568e2114ae3784843902b1fca439a9b4ce490e7e3fd25c6cdbf1e1f10747874c01a38a2ff488e4df19c0637446ee915521de452c6f88c0121f9358e0d185ef005233e46928d2b1b963a9c8688ea123223dd43bf8ac51ebe04248e052e39c924002930d27d1e1a156c930920ca57f37ec2d590aaa40304c44c79200a6cf31c47108a5723e54a566ff9294987305748e24dcb9af633a47df90cca52b05e408291bf252a498a6f1c2b31bc6428287fcdfd178235d481291fe9b4731bc1a986931b354c4663782b3223e378e8028e4b20c3002c75452b99bfa2f0c6ad925702ba4ae48e251179d66431c7a091939726464a88fc5411b35362668b86bf1b11399e6ec8b3f20320efc7338e4526764caa733cdfd1c3a48945f98e891cce1cec99583f5144635d44e88159223e445c8308de31f5d2e1688a911116b22d347c690c71e4222549a98b8517423d7496c8d5aa6a744545a68f591ab6444c91891969eb3431c7908b932451489e6299078a283356c67b8ca919e632b47258ccb1c2e387463887071bc23f9481590e7210e48f48a0502b98e2114468c8d95997a478a6f0cc71195232b4665800b0f2245cc91e91f2a61f087c32690c9218646549188f8d1b5e2d6c7ec930e973348b467b8fc5253a2e6491751f79bc247da998cd1b1a4243825f3cd1517cd4aae9038d5f219a30c48c68c2d1ebe3eac6748fbea08331c454e886f13a6410280cd0c71e4236345c98f5ca6973c648c94e17a18e3c8444a8fc69fbf442430d5357972649528e7c9e91ae5304679b8b5516be1e847c19107153a3874638886f23bd3f268638f411f9145461df90ea9baf343c68491089cf32a2473c532ba3323c647e4cb931f9d40f657a90bea0cf387c1199066a64b34541c68dbca5d32fa46ce531591564c525dccdf723fd4d568cc933b9bf24cea7dbccaf19563eda99dcd7517c627426a3cf05212238b46a3910f23d63a2c364933aa63340447b14fe3a19a43a46748fbe9fc33f145eb925524ae48bc562855f237d49065ea8bd91bba376487d4c919bb6387c87583bf1b7d3ece64a8c1f02ba481a99dcdbf1d7f376475f4be39446449283ed07b065e41f260fcdfd186230b46148c2125ae471424186f71aee46044fe52b98dee3c0a6ced1870cba462c66e8d6ca2672f0492f8e6d23160c748994b6b983a309493281590cce4b5c8e292b5890635da75fcb4d16b20efc6e690ed0d7630547d78e1322514d266c690c523363bc46ad4eff9c9e3bfa95ed1bf226b1e948e052fd8696460c0a98c31185a2d345ac91c50dee44a264ad1871f8a49ae9358ce7231549ae7e28c31185a49ac8c5522ba40e357c6188c2d219a3d7c91592711f564632924d2491de93c5663d8b8b232948fe5c58b591f1a2e6c8148ba316aa2d7c92a8c41247e3662814d24920514c561889006a5474b3c73592a3252e33d476f93151cd23c5495287cd192a32045d08c7125fa3f147d352fda58a4bf47e2929d17362e5c95d89ed0cae2de49548d5d10de44d495e8f5f181a2f4c0ca900726923afc98582af256a4b3c5bc92a50f9a2f4c0ca90071f8a038c65c92b71ade2dac6ce803f20a54ad69a689d3256a42c46db841d1efe4ab44d892b9183e4bfa64ad2cf192a363c5f192cf192a2c545c285d726752f8e75790c31de24b8636792baa3a3220498f53159dbe4b3c7358c9525464a5c6c78eb31e02313c67a931525824aec5bc91d1262a4b0495d8b791dbe4b3c64a92a3252e363c7598f01189e33d49708be31dbe4c5496092bb25c22de4951929719ea4a747af92a517a606543e68ba897c73abc7ae9113253a3f147af8c0d032a2f8c67a92a3252e4a9407187cd253a3d7c0ca8bd31f8a2de49678e6b19022e6c5cb8c7110de38748f08f851f664ab4648934d147632e4803924120762dac6b74be39de24b145c38b89174a11546ae8d9d269a22fc4e98e4b19ea4a8c94b8c2d1f1e4a944aa87cd17a64b3c7358ceb19c6401c5f18fe11fc63a642308749208e4c6496e4fe3917e392c952895502ba4b3c7358ccf199a3ac40058f571fc641945678e911e463c2c8ec847f1e8547465c98eaf1eba444c7e2929d25520e242af87e91aba3bc47258c8118e2387496291d118e24a943e68b79259e) (ReplayFast.packedGroup 6 0x406479b8b9f1e7a087c32690c91fb22c549878d99279e31c470e8e551e9a433479b8f3d16be2d549248d81168a36647258707184230a46168c31277630c46168bd517b6305c3838e4b18e22f1470e8f4d1cd22dec5a28b3f1ae24cec995873b1ee637646df8a5726ce47948f0818d1016165c89891f91f0a2fcc83c8c5718a237241198187262a3db48188fbd23722efc6068c0f24560e3485685d9198e422471e8d94a7773f2471289e9197e4e4c9dd8f75239e434462f91dd17e640440c68dd723194f3e80791351f92420460853cd9f9e2d7c5aa92491b022d1c7c691faa79700a487153c99f063fa477b802922e94f1e5a38b451d6a44a295fd27902b235d267dcea91a37002c5948f831fd23bdc01491649d6b16bc5bd8c0f1d693afe5bd8dd90bce148475f4f9b96be2d547e792491b022d1c7c691faa66731c470e8a5726663bba8d4c34b17b62eea8fdd0c71fa6364a9cbcc71272d300e73d8b450f762bbc8a392791b7e37247e590771cd61cec5dc932aa4f32dec0068dd922313df65e281171ef92d5e6168c2918424aac6938cef1eea2d5a93dca9d24f54ebe71293af236b3fa47974c1193d2393c7128b45203231c45e28e1d1caa3cdc5cf8f3d1e9a431c7908b7b16aa30447128c71178a39547a68b7b0f762bbc8a391191bd237646df8a571a622efc6068c0f17ae48ac8df8cc31cd646d2608cb9d17b2481c9da8c111e9a283c14b8c9524f649f2608d03f0abe32544378c1124f2300c8f291e318be1cec45f823323f6473c8d4927d1b7e3e6c6618dd91a3633ec2d78b79173e3d346188b9317160a5c74d90eb181a303c6af8f5f1e3a49c47a8527b917e300a5cec4dd173946d66d291dea10327a47278c71178a38745bd8b451cee2c942d7800d1b9236fc52b93371cd640fc3dd914717724cac39d819720ee06341c28ec122ee45e484091b51c5a3c1289ace09178a2d1480c8e1d173e3d348638f211cd22dec59f8dfd27523f5c6188bd717b630b4903933b1ee64cac6ec8e450e7636fc90093b526ce063483c8dc904660a5c97e8c95226a40fa9dace6b24f64ed2900cb7b168e2d143aa8d31181e44a27ebcdfd178a263c26e91bf1fae2e729d4ce09178a2dec6ee8b47168a0bcc1e98bdb185a30c49d451b99bba2d1c5a291b927513dce5bd8ddd168e2d1487790ed2296303c89453979b7e37249cb514582ea31c470e8b7b168a43bc6e691450d7635d4995873b17e624040c68f5726ce47cc6df836f20d62d4c7448e911f5e37ac8e24d718e0e392c6388bc51c3a3d346ee8b47168a1d543dd8aef228a44646f68de91bb24e8493291c51b7e05d46298a5726ce49f4843818d25ae120c37b90792252433c0a58c1b184635c47b991851a3239840c191ea982f1c1c7258c710b5e003493e8dbf1b9205d49cb4fcf9eb22d6c7c692569eb3087c32690c91fb24d5c58a8f8d261e2d629e0cb471f1a431c9e093b7173e3b7c5a28b471f1a3d645a0902916be2d549248d99218e3f3c5e293aa9f9f3f3c7a093bf20313f3e79b8f3d1ba22d1c7c68b7b168a3f3c9a48fc9182e175c9008e5518e238945778061201e44648be8cbf1c9216bc00692bf24fa36fc995855b1c42065c9d7920ca7833f4c9e053c58b5e37329e1ce911ded4f069db8d92a7771e847698f831bae4cc487453bda10242243328f6ca76f2d1c7c69356a77f3cdc79e8f4d178a37445a38b7b240e4ecc9dc903f200e27b44558c951f7a4efc9038bd517b631c472a8e251e9a2dec6ee8cbf1c924edc9de890f17aa2f6c5bd8ddd0ab604ac9dd8e77001a36fc9b3841d067a41aa9ddd0ef22962efc6068c0f277648aa9ded27d0b5e43bc8a58bbf181a303c6d2922b00164ef29dfc657201d4ef656f8eb0a7772b7c5bb53b997aa2f6c5bd8ddd164a17748bf90f8a76f39ac41893b5a07e283c64a53b396f62bbc69893b185e644629d7c7a11da63e0c6eb9331221e346488493ad9766479a9d5cb7b1bba2d1c5a28bd917b62f546168c311be20bcc1e993a9a25243da8e4d1c921454e9e5bc829717514e963cc92171fb94e8e1998e1d198a4e749cf53a19c3a37646df8d7526ce4cac0c68f979c8a3e5a9cfce4b1fc94e76638800b0f2240148f9939b8cb2366a9c6cd2d271a348c2c08ea3183a3a82981c9010af24c0a91acc1b24694e6619987e51c3a477c8f99005031a429c62c8bf2a72f295c99b4fdf9a2a3f7c5f3539598e2387432c89ef23be463c6ca539398e23954228902b231e477a9c8ce4b0fca4c4488f8799002244bc6e191b71f2f1cec5f94d7b883235ec751cea318363e5a6bdcc251f2a35ea63ccb331d821e64898908918f242029c7ccc1028639247f2538d88321dfc6bd8f4ea153392477b4d7b97e235ec7c74efd96663bb471d91f2a047407c811922d19ee30c4617923b1f1e3f0c4aa83531dfa42a49174fd19fa242e29c3cdf9270d4e2e68a92f12212186c6de5389836648dc8ec4d959caa38746388d94a68f38749a34fd19fa246ea9c3ca231f214e1668290929dfb1c542158e810ebe15047d2927d0f66120c77e5315978a4c529c1c0f90112493a9c0ceaf14ba3bc29bfcca9195a395c68c9108a51f2204947537d9d623f94763537999563e0c9b79378a6f7380c8e2918b17fe3c725f5cbeb1b3947fe1fa913523fd302687f87a5204b2f041fa8d75204a)) (q (ReplayFast.packedGroup 6 0x37ea5dcce4f02ea39ec5e28b7b168a2ee4997932b1e1a1cec7cb819712023e0c5ae8fe91cc63eb26fdd29d21ea30347af4fad9f5a283c7974d71852e40fa9ddcac521d62f5c8cfcde9237d4cbe5e28117265d3fae6fe8bd7237d359e5e28b452032387472a8b9f1e9a2dec6ee815d1c961c1c76f8c1718e2359c3838e4b1cf605d46a893969acf49f46a890eb1b7e37b452b91df17b630a487a8ea7177e303c6b39367031a38746388a5723c237a45e28b45238a4e847fc8e9118a641e40a58feb24d63c746b58077233d359e7e48e25197e36929e6d01f21962e2c5a38f8d276e47ec80f90cb16be2d545c593b7249236645a28b471f1a2e7c7e792f324fa2d047e293cd2052194c80c8c6d1caa3d345bd8ddd158a19748f28d6717162d145a38f8d173e3f3c979927d16be2d549db92491b3240649dd8d711f91359e8078e091bfe2f0c600817917ae2f6c6108c2921ea303c6b38bc31bf5359e7e48e251ace35b46609217223e3b7a8f2cb4517162d1c7c690191cd60304600900ea79b407c8658b8b276e2d1c7c691fb1ba22dec8758ddd178a2f6c5ea90f505e63b7a7e7cfcf17164f327e7cef5203e432c5c58b5f16aa3f3c8ead2491b014b966fe92e4981333146658c089d7f3ae475453cd973e4f34865901f1f163cf2953cc0d101a4a9a9c9cedf1c4a33049c94c099dbe31bc6045123a24635d2604cf891826316c8504efd98da395477e90549fab35a48f550258b5e37445bd8bc1278e43b295fd2491b31478e6c293cb80223b147698f0703464f2a9e2cdd116f64f12609ce49199638943cc8011242e3b4c7ee891323554f365a393cd1f9e3e348fd4f699a4a3da46e551cda5d2461c9e791cca79b4f345af8b551f9e49246cc8c130fca3cdc5a28b471f1a2e7c79e8f4d0e2a10ac7988f350c9a43247ec8b15261e3f1480c8c6d0666478c6098b45168e3e3480c93cd16be2d547e792491b323cdc5cf8f3d1f8a461495f8fc8a3c749f47768bbd198233146648edf1f92403c6fe8e0923c640946fe8e1d066631b43f283530ebe19647de91f3031a3e5c9958c091fa94096853830b1f7a40944378a571b7e3afc7ea50259bfa38741998c6d273247cc72285970f8a4cac8128c091d3247547ea5299968e2d1494c520fa19a3ad478e8cdd1f7d4a66606867b208e142c8944fd5a0ae3f52776cb45168e3e3480c833318da1f9479b8b9f1e7a46448078eed1c3a0ccc63687e525320ccc9078edf1c624e5294cd2990cb23b7a776d0551dbe399e5a290191c3a2ccc8f98e8b0022370c72a8e6914ae012c6df8e671f92389477651919c3a0ccc3f28e4b2322392c70e833318da1f9490792990cb23b7a8c8d0550f3200440f5912f1b863b247cb91b71d51483e70e833318da1f9462c8bf31dbe483c0c65185866631b472a87e51c4a33047278edf272a4e6488f804b27233bb459952bf866631b43f28f4d168e3e3479b8b45257e38741998c6d198a4e4476f52bfa01e478c76f8541214e31747e18e351c8a4ccc99592bf1b7d3f0e2a08bc11cf60ccc63687e527324e5c745800d1bb245127eacd5f230e2fac97493cf1ea23e3c7af8f95181a3d9c4c987b31b523f5482451e39bfa38745a28799166600448f98dc31f2e4cac6ba8c0902b249e46df80f3010a415c9e7913699f7392467d4eed9bae3bb2867c67b208d479e3d08ed323ce44229e7cce91e5d415e6738f2ea77731b406093ba98272d1438a842b1e622d1c79a864d21923f6458a8b85182639ac6e88f8d173e3d345af8b551f9e49246cc8b7b1bba4f3480c9057168a40646368e551cd633146b88fc904da39249e78f88a0af403c7048dff178605e45eb8bdb184230a46168c31240e32546fd8fc91ace49f42d7917f21de43e4607914ca0ab366c6378ede9acf09b46608e2518da395406e8d9b166600440f58dd71da63dac6b18ef71e0e38cc62d8d6725320dbc76f4d639312358a6fdd3ab1dbd4f3e0cb8c5b279e42826b8cbc11ae1304e6e88f37168a2d1c7c68b9f1e7a3d345af8b551f9e49246cc8b7b279a3f1480c8e5518da304c93e85af223214e440a8c01201e33140608dfb1ba22dec2d79119102a05645a285811782380c75a8ff91aea415482b932b219e3a2453288811c82478c6ce4dfb9f9209b476f8f89032e316c99590a11bf62ccc82b9367110236fa7c4cedf1c923894662920d1fea3b4c4f793ad21bd478e6df80f31c4247848f18f851d923e24758856b15be1d247e18fab230a306c8c84c13968a2d1c7c690191ba22dec6ee8c1318da2d1406093bb23ca3f22609d00f1c1237fc5e18c0102a60d2c29c8dcd182649941e9912898032f0c6ff8bd7237d4dde6e88ddd168e2d141a585392306304c9328c0126ed47965e08d71a7563b7a9ddccc50ca6392476f9369223e065c9e7c79903d644bc76491b71d514f365c593cc97bb05d445f8e0aa1e737545be90f3207e2bbc88c887917b9448e88c8158a1e737545be81f7164a43ca9e6d3cd21963bd480f4d839726360a8e9cedd16f62cfc84a903f022e2c948e9912321d94f0665f8e491a4e15ac9e4800b1d613fde4e988bf144a41ca8d4c8bf20e53ca68658f611e623ca47964bad9dba175c7048bcf175242542ee8bad23523fda9e6d3cd16be2d547e792491b024f045a090291dbe2d7c5aa8fcf249236045a28b471f1a) (ReplayFast.packedGroup 6 0x2d1463d93491e3230c46168bd517b615545e29317173e2dec6ee8b47181a34c487c8f7d200e398c5dc9261233239b48ab83d323012f767bb85af17ba16bc7258b4518f64d2478c8c31185a2f545ed85551cd22f145cf8f4d16f62cfc643933b1d6a3dcc7ca91991bb6401c33991b91cc62efc6068b57198e3aa43c88b2907763ea46e18db9212e2fcc83c8d1d18aa3a2493890d91a8d2f767a08e2513d232fc5ee89e9141e2f145bd8ddd181a34c48a590271efa0cfc20a90ef14be301c6ed856317e6287448093c3208d2f765ab8d151eea3df48038fbd1cc60e345ee8c0f22aa24041c28f831aa636947648ef71ae60bbc758808b18c642ba8aac5af16f62d1c5a28bf31bb6455487e4bdd93d216bc5bd8ddd2296016419f841521de301c6ed856317e6208c48093c3209d34de7258fcf168a31ec9a48f190aaa39a45e29317203e2e7c8638b3f1f8a34dc5a28c7b26923c646188c2d1cd22f145cf8f4d262e2dec59f8e6f267646647ca903f1ae2283c93e8673240e155464a8bdd120206341c28f5722de45dc7648fb5198e3b1a69bcf4113d232fc69b8ebf141e27a47258bc5173e4c5c7348f4d16f640fc5778d3124f230346df8b5702b617bc7cf4ebf9eee3afc6b84d379c96481c80f8f4d16f6325469b9207192a32fc7128e4b199615548da8bdd24de3ed40c68f271bae329c29d84131fed34de7bb8d7115de34c493c8c0d1b7e34dc5ab506ba01e481c5eb8bc5173e3d345bd906b168a31ec9a48f19186230b42aa8bc5262e407c5cf8f4d218e2dec5d192fd1e8227a472791011eee0a5c2d78e9b181a303c5ab8cc31eea3df48038fbd1cc604e47878901070a28047c19179212e35cc0cb8e730c5d41ae64a8a0f0abe348481f4f0f968e2d145f98ddb22aa43f2880c555178a2dec5ee8901031a3d5c8808ec11e1e36fc6ec93b31efa3ef409c906aa5fb2d1463d93491e3230c46168bd517b62f5c2aa8e69178a407c5bd8b3f267637f47ca91991efa39147de813920d63ddc2d792fd1ee647046ed8dd91d3236fc11990791e3642ca835c90f02ea22fc5ee812b12023c9c7ab853b20d60dbc8394f7593d239a459f8ebea7873e0c9e14b77997e34540ad85ef16ee3bdc0c18eeb1da63dd419890d11afa342c7f14bf79f962fcc6df8ddb001a3dca84dce75186230b45ea8bdb1cd22f145bd8ddd168e2d1484d8519027e452c6078bf69d7f1d549d98ddb1bd22fcc4808f831ae639b40cb91252331455e7de8579186230b45ea8bdb1cd22dec6ee8b47168a2cfc606914b21f2455c87b833f082a44946038deb0ac6148487e8dbf1d7e367a69bc2330ba623547d14f9596f62d1c5a280611a62303c8c052e9968e3e349038b9f218e3c845d192e89a431eec9d99147233d4ba66188c2d178a3d345bd8b4524024ed29e0cccb1e3e002c7d493c11b4946d60ba855500162ca47c18dc31f8246d2763cec1220205d473d8e4b0aaa2dec6438673236634747638cdf19ce415c4e988bf1e1e1d246df909d24f241a45778f7d1e193b1e76392e89a3b34746908e70a5d33a647608d5f178a2fac8c393cf25d247347a8910f1f2a3d7c69b8d39181a06542118eef209236fc93c8a5ea3fb2f147e78b471f1a4c5c80f8b9f1e9a431c9628b451fb22c545bd8ddd18f63bb47358d9d17162f6c5ea920726a637449d589ed0cae4ecc9dc8f41192a403c7be90071c4a332c65f8e491f7a398c09c91fd1f9e4c5c7de8139197e30b46148c21173e3d348668e7b0ab63ccc64f9261122649bc6938cef1eea4c628fec90f1eee16bc877914b177e30345ab8adf1d62002c7d491fd22e64f0629d8413216149be6188c2d18523084866918d1ed24f049374f69985230847b44f339c9232fc7548f330016317c7c1920c977332fc98b8b9f080e065c9304d9da3364d2436791109ddb2d1c7c68b7b21e64d4c6e893b3277240fa7e7cfcf1eb3360c77a901f21962d7c5aa8b8b261e36045a68f59249135c65bd8d70a323303c87a4d6793de05ec8844ebf9d223e7a67dccbf19f539066628e411d7e366a999d367031a05d49998e351f953f3e7e78d66a3c715048f14fcf973e3e2c79e53ad961628648864c139c4a3b7c2a08c6f0ca6332c6628c131b0a317462d920d078e3bac76984a9275a437c68b87431fba4f360d18b52976f30345e38bb6a19310ec856507f9cbe41fa6b3d01f21962e2c5a38f8d276e47ec6b3901f21962d1438a842b1e622d1c79a864d21923f6458a93cd170a2d7c5aa8b8b276e49246cc8f8d20322e7c7e78fc52322403c7768b4517ae3b7c5e18b9f20320ccc3f28f4d16f62b140ae8dfd27424a6c93e91bf23823a643d290411b393bb67e48cc1230a3bb493e4d9d96f643ac1e98d9ca32333148c84d67a03e432c5c58b471f1a4edc8fd901f21962e2c9db8b4120522d145a38f8d20321c542158f311e6a19348648fd9162a4f345c28b9f1e9a2d7c5aa92491b322dec7e78ac502ba1f347e28bc51ace403c5dc8b7b1cd62d145628bc51fd63f2476f908127752ee65dc927d052e4e9c6a8929b207e3a6c5eb8dbf1bd2157c60791c1183e3f244f48e4f1dbe31c452b9337046636725dccddd16f62f147048f811c3a395479b8b45158a1f340ba8edf18e22ee45bd8b4502ba4e849d490ea97733f24727927b1772157c9d79057279e461c6618f5117b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dec6c1930f226a3e5480793b5182e392c9cb8dd91ee54ba67e48e4f1a36403c6088d21001a4e5a68dce4f1a5634b43838cbf1a364e7a77ad01f21962d7c5aa8f59276e49246cc8b4517162d1c7c69019173e431c77a8fd3178a4efe9df93ab1f913bd67ac901f21964edc6c94fcf9f9e432c77a901e9f9f3f3c6418c8525d236049248ba322522d6c7c68b8b24a944a67e78c83190a4ba46c09249258a3f6458a8f1516b23e346e5cb8b26ad4ba697490cb262e407a939cbc524e63fe49e386f1050635dc8e050579ad22fca998d0eb05e643d29d8cedd16f637749d851d39c123b745bd8ddd1ba2474c9d8c7bb15de2f6c9d8914a9a3f283c2af903ea3a7374432b91d2a24f23546de4f09822e22ac7be8f09224e1d52974cb8b25d14b8e1368cc11c4a3b7c63784f718f6332c0a18e4925c643f485089131a1248f468b87431a2a2ccc00881eb200a45947608dc31da6457c7648d1f26623bdc7588e9d0e5635947928c2a97d7415c5f54b579dbe395c68c93909c7708b47188e3b242539060a186731c812cfe82b8f51230d4ba69db8b471f1a47ec7e78b471f1a2d1463d934918523a9c6108c8519064edc9248d9925d213dc5cf8f4d218e321c76f8c6f167e2d5c5de8bc3178e2f048078f410286389413690a121fa07ac6848d191a2a372c69a4b57958a3b7c6378b471f1a2d1463d934917aa2f6c6428c83276e49246cc84f7218e4b147ec8b1516f6377487a8bbf181e2d5c76f8b471f1a30c46168bd71cca321464193b7249236645d193ab17c644a48074b579e823894660826d16ae3b7c5ea8bdb16f6377487a82f31ba243aa5abd353045a393c90990a11c6e4e4259fd2e91dbe31bc7e78b471f1a2d1463d9349190a320c9db92491b3213dc5cf8f4d218e2cfc5de8bc3178e2f048078b571e82332c0a18d151c4a09b49354b3f9f9e2d1c7c68b4518f64d2478c920725d23b7c6378bd7190a320c9db92491b3213dc7328b9f1e9a431c9628fd9162a2cfc5d18c871f8a43dc76f8c6f168a31ec9a484f7173e3d348638ccb198a050c5f18f411c4a09b47c490a112262ccc00892171bae48fa87bd00f21ee3d04660915304da330471292071dbe31bc5ea8bdb17ae2e7c7a6931716f637746ff91251cd605e48508c950f322ccc0f58353217a44c48fc8ec11e562e347b48dd122fd3da646690f923822efc6068e99197a2d5c72b90b91a163da469a5125a40e446c7a65153a6a608b477f8e6d032e46646fb9153224a47fc8df82292059372e7508dcb0efe3d7a87ecedf18de332c0a1926ba72242825c6c5af001a2e3493e4bbb9c5e3bda87bcedf186230b45ea8bdb17ae2dec6ee8dfd275643dc5ea8bdb16f637741a58bbb181e49aa87bd1bf23821e9481685192296303c8944be3828633146658edf18de2d1463d93491e322f545ed84f7258a3f6458a8b7b1bba2cfc9d593530fca392c6f190a1242619cc3cc81eb1c7646648fc8df917c632f45df90f6a2532d1c5a28dfd237e47043d2902d225208a28d1cbd517b62dec6ee90f5181e37445ec90fb02ba30c46168c21168e2d146a891c52252029c8d15153986230b45ea8bdb16f637745a38b450696454c87e8bbaa2fb2f0c6188c2d17aa2f6c5bd8ddd168e2d141a59153177643f660790fca2372f0c5ea8bdb17ae2dec6ee935d06962eec607926aa52b37fc6e88c2117aa2f6c5ec8bd716f63774735851d26ba32541a58539119a454c94a8bbb223645f46078dbb211537c65e18c31185a2f545ed8bd91e9a2dec5a38b451be20f4c93552e99f9e321464193b7249236645a38f8d25d247ea5f5cbeb239934865eb8f4d16f62d147358d21276948fe7b49164a76f2e2c9db52e997164ba47e792c5168a3f6458a8f15247e3b7c7e78c291d4e4b145a28fd9162a2d1c7c68b7b18f64d245ea8bc51bba2f6c87a82f323fa4d4c2aa85dd181e30346188bd7158a05743e69317203e2e7c7a690c71f8a19746a88f7d21d640fc8038dbf1f7a376c6f48e6b1cc6307c5ea8b7b1bba2f6c87a82f321d6376c98b8fbd1aa236fc2aa8c0f177e2e7c7a690c71996392c6e4935f1aa5307e807855f23823a6460f8c211e9a05d48808f871d42325260fcf77183e3d044f48e4f17e62404793853b2166461c9e790571ada3d4494e91a0a5d72b143e68b7b168e39ac30e903f201e0ecc97591bea34335ac8d0839b1ebd42ce09c82332165354e7a08e2513d232fc5f98901070a3e0c6a98da51d9248340bd82ef1d52318c65390aca6bf392c5df8c291842057496b926b1d42486c3648e610cc2052c9af91eaa4d730c461690cd24d63c7466e8cdf19c23e3c7df4dc99f7a36fc93e8dc91e1a05d47e582dd260547f66e890eaa5d32d1c7c68fcf190632149748fcf258a2d147ec8b151e2a48fc8fe8edea5d3366492b9248a3fb3f3c5a38f8d258a2d147ec8b151e2a47f45c592e920d63f3c5a38f8d262e47f45c592e9168a31ec9a48f19186230b45ea8bdb0aaa2f1480f8b9f1e9a431c9628fd9162a3c545bd8ba31996392c69b909b141e2f745d18b9f1e9a4c5c2aa8b4518f64d2478c909b1c9630c46148c21218e321c0ba8b771c9630c46168bd517b639a45e28b9f1e9a2dec6ee8b3f267646643398bf7070a3b247da91b3198e3a645ab8c0d204e43dc52f929896ef3d045bb8b57197e05d473d8a0f1c96) (ReplayFast.packedGroup 6 0x34b490392ab17d6299c661838d10863c3c85c8f2b070934865ed8bd721e638245a38f8d218e3c845bd8ddd1746348490392eb21e9406e7d98fcf168a407c8658b471f1a3f147ac8d9d26a62f145cf8f4d258a3f6458a8f1516be2d549db92491b32406c8a38fb31eb2407c8658b5f16aa3f3c9db92491b322d145a38f8d1f8a36749a98b9f2036241430e93551c9618744828555178a2dec5ed8bd5185a30c47ca8bf71efa28047de88071526425a9aacf77052e16bc7468b8b0aaa2f145a38f8d16f62d149aa8c3117b62f546168f951ee6401c6ed8e6318a63e5a8a3d00f21e6451c93e8dfd1c1215545e2901f21962d1c7c68b7b168a4d545788e4517ae2f6c6168c3122fa48048df8f7d1cd63ef45fb88071526314e6e190dc9f673f3c5a2901f21962d1c7c68fc51eb236749a98bc5173e3d349628fd9162a3c545af8b55276e49246cc817513d23ddc7848fb31eb23f3c5a2901f21962d1c7c68fc51b3a4d4c30e8b5f16aa4edc9248d9918a2314c4828b9f02ea3ddc74690dd1b7231547259097077646cc69e909120362e2c9aa4fb3a01e451c879c45521e5451e6fe8bc5203e432c5a38f8d168a2f5c8be9147238239ac2af92fd1f653c268638f411b254d5663d934926aa3c62746cbc516f634bc74686ff15263ab47de825d1efa3c240df8d30a6a74b147ec8b1517164d4a6cecbc5203e432c5a38f8d173e3d345af8b55276e49246cc90c7258a2d147ec8b1516f631ec6958d2d1cd237447768e6b1b3a27b432b900f276624147be93ab1f7a3d044038a93197e33ec7248f771fca4a6c1dd9207212e2fac6298f329eb33d6476f4df19be2468c90351e38a82330471291e31b0a244c9d24f599eb2407c8658b471f1a4edc8fd8f591cce35446df815d203e432c9db8b411dea40a45af8b55249236645a28b8b168e3e3480c8b7b1b0646147bb929b256e2e143f2833327424d9c7e48b331c4a33049ca90549ccf3d6480f90cb168e3e349db91fb1eb22d147e7901f21962e2c5a38f8d20324edc5a08ef5205231b45af8b55249236646c18c351f8a46147bb8e670b5e407c8658b471f1a2e7c7a68b5f16aa4edc9248d99168a2e2c80c8b7b1bba34ac6968dd1278a43bc1a591e518122f049d54c099f9233041368c09201e38245e18c0102f22f6c903914b17d62efc43783531df9399e5c287e506664e8c8078e6717ae2f0c70483330fca16bc5cf8f4d16f637746fe8b6b168a460c9d08dcc96d70d2c0c491c1237e3a643d28b6b223237646df93671666369c8cf835304664d1a733cfc91c4a33049ca8e6720a944662d78b7b223243b40ac93c725ae471460d92b4a30b3f3c80f90cb1eb24edc5a08ef520522d1c7c68b9f1e9a2d7c5aa92491b322d145c5901916f6360c7e28e7b0ca646142a08b5f16aa3f3c7ac93b7249236643298b4517162d1c7c6901918da39546958d2d18263d645e093aa98273f247128cc11826403c8138e6b223e00449c89217247a45944899344a04f3d645e18e091ba22dec6ee8c01069614e46e682f317b6409a8c2cb851c3a461419993a31f924ccc8078bc11b7e2f5c6fe800d1bb249e487f912302b214e499591c11c8a1cec7cb87a51f8649ec5008c5d2266461a87fcdfd17822d1487f91bf265614e47229279272d3bd677a8edea33f357c59f8beb1ece3d7a8a3c5af16f635c43dd8aef228e467c88c4ef59eb2407c77a8f7721963f3c9db8b471f1a360c7e293bf170a30446a88dbf23f62d145c58b471f1a406452b8b7b253637a46f68ac502ba1f3470e8c71052e2e7c7a690cd1caa2d7c5aa93b7249236646ee8c351a5634b45e2903f200e3e04735918d26ce477c0c687910b722f6c6108c2d253a43d45df8c0d24e62f145a28d2b1a46392c9cf8cbf198e3f247d592d7238a35d47ce8e912656046472f814b210949ce8078d1f24e63f2471289e91c9e36948338cc31f3530467ac901f21962d1c7c693b723f6407c8658fcf1b064efc5c28f591dea3ddc2d78b5f16aa4edc9248d99168e3e345a28b8b261e30445a290191c3a31c472a870727762f145cf8f4d1a5634b46188c2d240e3e3c7a8920ea7774eec7e44c11a01e304489a8fc89f373d7c59f53bb9c4a32fc9cf800b0f22369491e91f2a77f3d6480f8ef51eee432c9db8b471f1a2dec95b91fb16be2d547ac93b7249236645a28b8b168e3e3480c8b9f178a4efa77acedf1eb23bd46a88dbf0f9a407c8658b5f16aa4edc9248d99168a2e2c5a38f8d20322dec6c193bb1dea407c8658f59276e2d1c7c68b7b1bba47f41798bdb17aa43d45e291faa7772e149998e6b0e0e403c5e793bb164a40fa77acedf1cf6407c8658f59168e3e348638f2116be2d547e793b7249236645a28b8b20322e7c6c18ef5170a05d47cd8bc525d23f3c80f90cb1716360c77a8b851f362f147ac8b45168e3e3480c8e1d16be2d549db92491b3205d46958d2d1a36407c8658b8b1b063bd45c28f9b178a2d7c5aa8f59276e49246cc81751cf62d145a38f8d20322e7c5bd930f226a403c3838c171c964e5c6ec927915de3df45d48f0d1d0207dc8a24d1b9f92393c68d900f18222e740068c031b7e24040c68a0114ae3e0c7608fe91dde35ac7ee52e9a40e4ba480f90cb1eb22d1c7c68b45240e30c46168bd517b62f145cf8f4d218e3c845af8b55276e49246cc8b8b2032)) (q (ReplayFast.packedGroup 6 0x3d347f7829724fa2f5c5ed8fc5245e32dc76f4fd79ab6464c7595231a4b22b147e78c47188236646258f591e42225458a8ba119023cf480f90cb261e353c6d78b852462403c6ff8bcf0cae2f5c8df4e61979e2b143e68b79207e46fc2ee8de49adb2f3c6fe925a996f2b142ee90411bca3a648e052599f9e320479e901f219636bc7c692571ab53d667e78daf218e3e34865901f1f163cf2964cfcf1e9a48b46ad8c311b5e33dc751923b1f1e4b2479e901f21963e3470b5231a3a63f3c7a68d5b1d6636bc6408ba11e7a407c8658f8d17362e5c91887c1240a464c5bc8d5b1eb21f340ae8fef26ea283c88b8cbf26f23924005925926fa32da7acd2571ab5450e49791c2a6fb320467b8cf310624df28e9d1d321964c5c80f51d39f9e36bc7c691d322863f3c6ad8f591b5e3e348e98c7b1bf6311c6208d991896431c7908895162a3c546a78edf178a3cdc7e78daf1f1a2dec6ee8d5b1ada3cf47a68e61245935b68078e0917b6495c87a8c0f1e05450e63d90c716c22e2c7e993489cc3392c5e28b7b1bba356c67b8bdb17aa30846148c2d24ae4a7487a8f8f0f9a35445df8c0d1efa36fc7af8fbd1c3e331c1c68e611d423a9c482884301263f42730cccb195e32a473081830d92450a6fdd0c71e42225458a8b8b232d474e7e78daf1f1a431c7908895162a3d646238c411b32312c8e98dfb1f9e36bc7c690c71e42225458a8b851ada3b7a6fdcfcf1b5e3e346ad8eb32327431c8c95143a28647aa6b6cbc51e6e3cf47e78daf1f1a2dec6ee8f4d245a356c67b8ca9195a33945c58e171ada356c5e28b7b1bba3d349168cf72282331c5ed8bd51bf6495a6b6d00f1c1235b46ad8e17178a3d347378dfd1fae4ae48be8fe124fa408474c90409adb445c5ed8fc524ae4a7487a865d0f9a35445df8c0d181e347c6df8f5f1ada295c6618a9d1b293d667ac8ede996f3f149174f599eb2432c80f8f8b1e793d667e78daf16c23e347ac8cb718f64ec48638fd2a7632e2c9a44cb79f9e36bc7c690c71e42225458a8c471882366462591d31eb23f3c6d78cb72762403c7e78daf1f1a3cdc7348d5b1c2e31c4776911717964eaa7accfcf1b5e3e348638f21112a2c546e88b7b1bba311c6208d991ab6312c7ac8f151a9e2f145ed8bd52662495a7accfcf1b5e3e348638f21112a2c546238c411b32312c8e98fcf1b5e3d645e28fcf1b5e3e3479b8cb71cd2356c70b8c711dda4eac88b4f59a01e195c7ac4eed99ee33cc7248cbf24b24dfc9bc90e500163f9265bccb71dda432c80f8f8b1e793bb67358e691dda3f3c6d78f8d1cd6431c7908895162a37445bd8c47188236646258b8b261e353c5e293b3277132de65b90cb203e3e2c79e4cb79f9e36bc5b08f8d218e32dc63d9000996f3f3c6d78f8d218e356c8c98eb2a0033f4c5d64dc1a18e2d847a08bad97164d228e9cd4f17164c3a9d8ce091ba22dec6ee8bcf27622eb48e951939fa6464a7accbc31cd23bb47e78daf1f1a431c7908895162a37445bd8c47188236646258b8b261e3d645e18dd127653d669dc8d4e9ddb3f3c6d78f8d218e3c8444a8b15188e31046cc8c4b1e2a353c5e28eeca7734ee481f4fcf9f9e34bc7ac8b9f1e792d6e6378541214d2d065998da6a04b29949314f59a58a407c8658b5f16aa3d6463d8ba3204a407c86593b7168e3e345a091faa04b360492490251f1a2d6c5ac8fd91b8140965c59254a4273b7c68a8cc91dbe31bc1168e3b272238bc71b92129b3b3b9c6be4b41a03e432c5af8b551f9e4edc9248d991eb22d046ce9029168e3e345a190251cd2400480f90cb16be2d549db92491b321f9427b8cc5120a378c65d8cb721f9400680790011e122e2c8a55025a03e432c5a38f8d168a4d4c80f90cb168e40948078dff178638246e88b5f16aa3f3c9db92491b323d645a08d9d205213dc7c68b9f1e9a2dec6ee8c351a5634b47e28bd717b630b461891e317ae37fc5e18e0916f64ddc6f891c0a3c73c2466091e317ae39ac94a935d158a481a8f1d1e304da3ddc2d792b7278a45fc903834b21f23e3c88d91c1177e30346078f5102f23a649558f1d167e213c1cd91c8a2972e8c6188c2d17b62f5c5e18e0916f637745a38b451bfa45f48e091bf0f4a40b428c86172296303c88e50018fca08b427b8d2b1a5a38946608e4f1dbe31bc80090a12426244c5998e37242e488a8f1cc2117ae37fc76f865319822f0c63785411b0a478c00881eb1c5e3b4c6b18ef6a04b3f3c80f90cb276e2d046ce90291eb22e2c8658b5f16aa4edc9248d99168e3e346168c31204a34ac0a189051a5a33ec7848bc117c540967bb902525c63c226cecedf1eb2407c8658b5f16aa3f3c9db92491b322d145a38f8d1f8a36749a98555178a2e7c7a690cd16f62e8c63d8d2b1a5a19747d9901b1e12393c8798fcf203e432c9db8b471f1a406c7848fb31eb22d7c5aa92491b322d147e28d9d26a615545cf8d2b1a5a241430e8cbf19f64e7c7bb800b07763a347c1909718b635ca879d00f21e64d2478c8bd718624a748c68d211d3630b47278b7b0f9a3dd46989207198630347d54e9b9efa347c7de8e9b1cf644045e28f4d16f63df468f8dc917d635449034e9b9eee0a5c2d78e9b177e30346078f0f158a354494d8c911b7e37a45f991c112023c9c74c853b21662cfc8d08d6c9e1f30c46168e4f1e9a) (ReplayFast.packedGroup 6 0x32a472b8d1922e631ec5b0904509ae47a474c8bab2001411691d8d23245a33dc917904508ea299462290431d1647a2931cf7924c60ee46e791991fad4db66608c6f26fe1ff43e287a1166632a46568e571a32437c8b98c7b172e356c6fd8b9b19da32ac67291a51d223f145c2825301c64bcc3e0936d1a32395c6578ca91cb643846ed8e230d9247a413e922f02f240929b6ce9d22f648bc0bc938ea2f71c9c637851d09ae27e48528ca521614e3e23a8a651ef22dbc8294b85a4ae356a63ccc6f24fa2e5c5cd8c871e7a33047a68cf7195233b46798cab195a339466581431c9231e407192f30f823f145c28efb271e002c7d490051f0645bc8b9853b234a27bc68a804b1d223a7485286d914fa32948588fbd245e08444ee8a6520a52e16724937f170a1e440c18eb09df7050c6658c6f190e443c9418b330f223b5c75489ef1946429263cd2571ab52e167248ced195633949bf87a10f221ff48d28eb10cc23a7261acea3190e3cf48e98f4d1dbe311c39f8fcf18f636bc80f90cb1f1a356c6fd8c87198248b467b8ca919e632ac6568c6f26d2403c6ff8c97166600449bf910f1da630d49b88f071c5e38cc71a8e511d2217bc8848b850e86012c1e48c791b7e3084616929d1f1e3d7c90d81091df52e1692b8d5a992f1504637911f192e36129b4cc6f02864da2751cf591e42225458a8fcf1ab63a8c96c8b85190245ea9c0c97327013a8e7e78ea31ab63d6479088951f8d3a8e7518c4723a63f3c7a68d5b1d6636bc6408f3d203e432c7c6936d1ab63acc6408f3d18da0b4c0718cc11e9a32ac0608e49189649f47e2928f1c9203046408cc1195637ac6f48edf1bc236fc4408a3b1f5e14840fb922f209e4df492e528fa3262e5c5cd92f30f82030464088d904a62f5c5ec8bdb17aa3b7c6f08dbf1ba64a3c5b68b6707d22ed487d8e131e054db68078fc526da37fc6368e55158a33046548cab195a1cfc9b9873f1ab63acc5cb8b9b18da2b143978cc119562f0c5eb8bd926ba39ac0bc922f01ba4d147fa80f31c8636fc9a58d51250a1f029b9cedd0a824dcc917817917ae472c74c8fdf17314db693e91931ab63acc5cb8b9b25e61f046ff80e3158a1cbc46c8253198248b467b8caf195233cc6558cad18822f0c5eb8bd917b64a749ae91c1250a39ac0bc934b245e390c76f8c8106a64db2751cfcf1e9a48b46188cf71d4648ec9038f8ea6e731b4660937298974da476f51d3a3a63f3c6258c7b1b5e321c79e901f21963e346e08d5b1bf62d845cb8b9b1eb23d347e2900102ba33b46728bc126ea4dec3e051d39f9e312c6d78c871e7a407c8658f8d24ae356a88bcf591f9e356c6d78f41222e322c8bd8f8ca6d748dc8e24e179b5e3e3470b4c4b9eb23c8444a8fcf1e9a356c6188c4b2196407c6178f3d1902322c96492d91e824dac7e94c4b9eb23c8444a8b151f9e356c7598daf1f1a2e1488b8c4b23254e2e6658cf7245a48ec7c78ca919da32b467291c523163a445f08f1d1ebe0c7c9c5536b82ba33b46728bc126ea49649bdcb7b1ba24dec8754c4b972e2e6c625815d26ea4dac3e04c4ba4ae356a9a5d19917264d2a9bec7a11da62ca49be4c1595aa4422742cc151d09311e5cf8fcf188e31046cc8daf16c2312c8e98f591e42225458a930f190e31ec79e901f21963e3478a8b9b1a9e2e5c3e08e61246239848e98fcf261e2e6c5b08c7b172e1f046238c411b32312c7ac8f21112a2c5478a8d4f1abe4c3c7e78c871e7a407c8658daf1f1a356c3e692569abf357c5e28fd317164d226afcfcf18f63d645b090011f9e321c79e901f21962de47a68f7d1fde3ef47408a0f052e065493e8d5f11b23ed45c5860b16c231ec6d78f8d26923c648cc8bd717b62c5c1f44d5f9c9618749168c3119ee357c7518f5f247648bc7c78adf027222fc7719062a463403c9188bcf1cd231ec5cb8b79190e3cf47a6922d1ab633dc655860b196e347c7be8fef212a3ef47408297032a39ac93e8fc524ae4a74917815d1ebe04e445f8d6d1b82393c5678cc30bde3dec80487a11dd63e0c881853b120241cc83d8fcb1a720dbc66d523197163f4c9a44cb79ab61f3492b4fb59c9618749168c3119ee33cc3398fb71f9a0eec7da91b3198e3d7c6ac923b260e48ba8a1cdf9228539868e98fcf1b5e4c3c6438f3d203e432c7c68b9b18f62e5c3e08c47188236646258f591e42225458a8f151a9e2de46ad8dfb1cc23f3c9878f59196e3f3c7a691d3261e321c79e8daf203e432c7c68c47188236646258f591e42225458a8f151a9e48c46ad8c7b1bf62e6c5b08b970f822de49168cf7178a182c7f79003212a06549a48e6b1e322f5c5ec9257253a05743978f5f26ea4a146638dc123324de4724867320c132de5c58c7b16c23f4c9a44e61a01e2f3c32b8e611ab61f3492b4e61a12a182c76e8bd717b6398492b4fd79e324d22918cd5b0f9a495a70bce171ab54c3e7e78f591e4222549878fc71ab549666ad92591d5e3bc45c38b890f8149665c78b910f814c3e7ac8f21112a2c548e98fcf188e31046cc8daf189632045d08f3d203e432c7c6930f17362e5c6a787c124b248c47eb8d5b1d66464c3e68b791e9a48b47f78a0f052e065493e8cb7190230c46798d59198e450476f4cb7a47648bc76f8c8119ee45048208cc7260e3d7a7ebd00f1fae2de43e68bcf1a3e))) (q (q (ReplayFast.packedGroup 6 0x41be9628fd920dd49566ad8b8b17263f1492a92691e6a3fb2836d06d13b641a26bdd38d1af5481e8c48fcf0cba3e4c5f4850b19ce3562936d20724d93f3e7a2918919ba3e4a6adcb9f1dbe356c4aa815d1f9e36bc7d88c871e7a407c8658f8d186a311c1168c7b1eb232a46558cad18de3704637822d18f63d349168ca9195632b46658cc51c964c4493e8e171c9633146378b6118f608b467b8ca919e632b477d8cf726fe1e4478f8e9903064a9c9404efb9df64e7c4828b291b723edc8008d75233137068078dc102ba3d3491b8c9706d608b49168cf7195232b49048fc526ca2f246fe815d19da33945f091c4a6cb4a747af4c97992e33247e29364992f0dac1168c7b190e2d8467b8cf3192e1e647628fcd226e14ec8008b6118f63c648cc8bc91bfa2b147e283f523fe47049178e99117e2eb291bd27d1f8a48da5becb7d1baa4a6a9b2cbc91bfa05749168cf719da339494e93651ebd2eb6289907c9e3339145788fb6a333466478c8baca62333146378c8719ee33cc1b59311192e2414599937f221d356e7e78daf1f62321c79e901f21963e3492b8d5a9b8337046608e4f1ffe23ac77f8ff50f423e0c64e89ef2212240498bce3717e5385e70b8dc0a413346472b8c6f199248246d34fb19dbe3f3c7d893171d463fb46d78f8d2196407c79e8c81259229240ae8cf71e9a48b46188c2f24763e3c6978d2919b2335461a8f591e4222546238d5b19561c54215936b188e31bc7e78fb1262e3a8c7f68daf1f1a432c80f8f3d19024b245628cf71e9a48b46188c2f24763e3c6458d2f1a52336466a8c351eb23c8444a8d5b19561c542158e7b06d6150488b854106d639ec6378ac519ee48b491d8f8f191a34bc6948cd919aa3204790889519da339462592e5245e335c31b87c5200a459c760911f1b4e3ca465a8f5f205e30345f08e772486462c78e5117a22e393c7ff8ff50f4239ac3498ec1245e3ca496990f11de23abc96a8fd2a6d749f49b5911719823ffc47587a11da63b040088da3245e11d4969924f18762ebc77885210e163abc7b08ea11c3e3a9c362905923de3a2483f92dca6d733b46728dfd17924daa972cd5b25a6493c9724cd799ae33548d44c4b99ee48b491d8f8f1cd61a4c97292d3245d3a8e76f8c351c96311c66282b319963f3c6d793171f1a432c80f8f3d19024b247ac8ca9195632b46378ea3188e31bc6628c350566332c7e78daf262e3e34865901f1e7a3204964895519ee3d346188c2f2476323466b8cd5245a32a46768cab195a33941b58c4b0a82447c88b916b16663b1474c91090a762efc68a8ff71ebe48bc5e68be1219d3a8e751927d203e3cf46458f21112a3f4c80f8f3d190231bc6628cf71e9a30c4617923b191a4e2c67b901f1e7a3d346188c2f247632346978d29245a1c9c8118f5ea7172f040ae8ced19ca4e2c9c48de917024962751d1171c2f3ffc4758ff50f4227bc884524f85da09c4927523799da33946fe8bc9246e471298bcfcf262e407c8658e171dbe3a8c93e8fcf1ab63acc61a8c47262e407c8658f371e9a36bc6559141201e4d8488b8caf1c8a4d2c7fd815d1aea464a7fdd2571ab532be5e48dfd066631b470e8e551e6e30c467b8caf195233b46798cad19ca3fec0ae91c51d22120c37b8f1d231635646648d150e4e40ac6ca910921be3b5c89b8a570c3638fc6de888320953fee92b8d5aa6c30ccc9b04ea3986a311c1998c6d1c3a39547e78ca9195632b4672836b1d4633047ff8ffb2422427a751cedf222e3a8c5628c47186a0dac1998e1d262e407c8658f371e9a3f3c6ad8eb31b5e32a46569141201e37f45e48dfb1992464c810927b2082391474c8d43269540865e48b992041427e3d08ed3096e47cc8848d3b213d37ee6368e55223e2ccc8f9804b2211450666291409d473f3c92b8d5aa6d34da476f4c359dbe30d493e8fcf16c23a8c63d8daf190e3cf480f90cb1f1a2e5c6ad8dfb17362e8c62391d31eb23d349168cf718f2403c9b68c451c8639447e2923b1f1e495c39792f30f82498c93f8f1923322f5c5ec92852001498e129926308be30847ce4c45a6da3a8c6438f3d203e432c7e78daf188e474c7c68d5b18f637ec61a8c79201e49f45b08b97173633047ac8f4d245a33dc6768cab19ca3f1491d8f8f188a2364071895525e61f045c28e6b02f248bc1a98bd717b63084614929d1d423a9c289903706a631ec6068bd1101a352c78590471d324c7c31b9005208a29f480087b31f794c7e858907b0ba63a2498f8dbea06f3d7c68a8a67206e299c68a835318f63bac7698331002242e482290011d26398c5e18764a06f469481b8e911f3a117c8bd8fbd14fa210c8199044970b2b146438f3d203e432c7e78daf188e3e3463c900f1eb22d845c24c45a4ae356a819d033217145ee10889dd20a52e1663d900117862e12822cc6f0a3a0d4c8524b8597ae4d729b6cea3190e3cf480f90cb1f9e36bc62391d31f1a356c63d8dfb186a31e48078c6f24fa2d845cb8b9b19823d647a6937f16661f149b68e351c8639447e28b8504a62b1452492f30f8241147e78b611d4631ec6d78c871e7a407c8658f8d172e2e6c61a927d1ab637ec6238f4d23a631e4807936d1746390c5c292f30f821cbc7ac927f1e3246645eb8bd9250a4002822d04522f648bc5329262a08b31bc9bf8523195a) (ReplayFast.packedGroup 6 0x4b3c6cb8d8f189e3f6c5c493291e462df479f4b89a5de4a8c6c78c4f1b962e246a48edf24fa392c7d38d7b02ba33c46188f4f19ea4acc7c78e7b259e39ac6758c4322d249f467a92b319e230c47d38f4f1eaa35ec4aa92ef25464b3c7359305101a303474c8db31e163c7c9578c371d923a9c4e78d870a264c3483e51699ab24b6c78f800b16523b24788916922da45bc6dc8dc3139e40748de93871a2a4bbc95192cf1cd633ac67188d51b7a362c5d65387a55e4bdc7918f43270e4b0c472867319113f6e9778f011b2e313c7ed919d21864aec5e28bcb1e7d3f6e7918bc11e8549f67258cf5256633c46188fa71e9e3d546bd89551cf64bbc95192cf1cd62ef46638d5924fa4c144068c0d1d3236cc78592af186e3a9c6c385131fb61d9c7648d57139e0ce483e4b899f4e35ec0ae92ef17223c8c994931097234a8c63d8f01259e363c627919d24a6430c22a92ba96fb467492990c3174e4aec14b8fef16fa2e425d2d2cf174a311c5c44d7986722eb683e8ca11c153e8629d8e4b259e39ac67a8cf113a622fc7d08bac97132e1c5c48d6e9c2f36e46e18e16a5ef4a8c63d8f01259e363c627919d24a6430c97b4e1791ca385a7f9d2a318f64b3c6c791971f764bde3f492ba975b2eb48734e179c2e41e2740cccf199a4194740857925ed385e7158e171e094bbe9778fc51f4d4bbe9778ca91f8a3fcc6bc8ff319ea42749528bcd1d022554916843b0a824bfc9658edca45b48b49a6509da53a3d426bcccf51af24a747a84ff38e4e3b7a977d2ef18de3b7a977d2ef1fe642746548bc91bfa3d6461c92cf1cd633246cd80111ed6333c6668b531d222f246fe92a502ba475a9a8cf011b1e313c8ce9351222530e69a68fc5251230e495252ef99ea4bbc94e8f50a5df3fcc84e8ca91cea4bba84ecfc51f4d3e2e9678e6b1dbe4d3e6648d15269d3fce7f98f8b1eb234d27c5cd5d1f8a3e9a8f8cc0f23e134d66658cc9259e39ac6278cf519e23b7c6378d151b4e4e440f58e311d923ac47f281831a693fce67a8ff31f1632a27f9d29d1ea13e2e6c78c4f1b963e2c6628d489f173e2c76f8f59259e39ac6678ceb199a338c637911f1fe600447b5915f16a614ac84e4f8ba4fa3f147d3934d254a48b65e68ceb02ba47146f58f8523163c7293ed27d245a32a293ed34d1f8a3e9a7accf5919514c764db8f111d4a18dc98e8ffc9a27396c6898f129eb33d647e28fa6a65333ac671932897232e4493e8d6e9c2f39b48ec4f599eb20dac9a68e1719ea4a7270bce17254936c67c58db09f333e649c1524b9f32492a797cf2f1e994ab67c592aca5b33e6496c4fc79f323f1a79ccf8b0e2a3ce494691889ea33d7c7a84fbb9f76445286bcf8b21ad3abe7cc8eae9e474b147914d359f1634d2872cf8b21c943a67c590e8a1cf3e2c87351379f1644da887cf8b221d436e7c590daa32b3eec8ca4ead9f163ab2883cf8b220d3d6e7c58f5aa32f3eec8cb4f3fa58a3cfa7a1d2c51e853e3e7c78f509c2f385c6788c311e9e4a240ae91c51bd633ac8c58f851e39385e9628bc11e8636aa93ecf011b1e313c5c38b8f24152e467808d8f189e2e245c8920a988f2dec94d522d986233c494484831ab14c466fe8bc923894c166069304a46b3d447c792f11ebe4d0c6ab52dba5b6060c04992349eb33d64952815d19524c447dd8d8f1c0648b463d8c46a6233f147b652efa54a05746ae8fc51bfa3db2655ccab25dd48b66c791131e02313c8374dc1984230a490d4f6d995235e47b64cab9e024b3c6c78c4f011203e49054f599eb23f147d353519e024b3c6c78c4f14ba25cc90552e79b1e313c6e592cf02f235227accca91f8a3d646d54ca9a58a3c8c6d54f599dbe3d449628cf5253a3d7c7a18f511f1633d491c8f8f1eb24a940ae92cf1cd62f048e181b319523eec9528d8f18f62e2c5cd8b9725ce465a654cca917362e5c9a88d6f1aa24ab2654cf991f8e363a84ccfbb254a363c63d8b8b17362e5c84c53819f324b3c9c08d8e9eb33eec66492cf1cd6363c6f98e051c0637f46ae92f11d624cb4623cb8b232d2dce5978b72986b462c78e501f979e2dd43e691fd164a40fa79ec6bf2019423e7288e5d211d449e68a91269f47392c7d151f19c1a0c7c1e991f0990f2dec94d8def1f0936066a78d809f6337448754daf9dc23b7a5a8c1b71d613d4e7098c0b128e2d0e09691f09e772cbc79d8f2ca6af393c8d34e839bb20034707897f1d0531468528c511b353db65e691c49f0b07246134bab82f22eaa922cc0b1c1a49125dbc993176d456e8ad8f851eda3c92814cf65205136c67ad865d1b623d3a9c6cf9924964e345c58b591f1a4062834cb5f16aa2e2c6cc906924923e349ab53699dbe4b3c7358ceb188632fc39f8c6f26d239066cd8e410f3244b47f84fd9a59e39ac6278cbf1c92389463d92a30e7e31b46cd81eb1d923f945ab8f7ea52f32fc72491f30f223f9278ecf4d1f72356c6718f1c9ea310647a88ce71e9a4a5c6ad918b1f713d467a692971ab63ee46188f509f772c547cccf991f8a3eea7cccf99258a3f627a6cb9f1e994b069608d5a96972d2c5a18af516a23d4a9c6cfc51f772fbc7808fbaa0d33f145f68b631f773eec6ad4f999f8a3e62679cf99186233cc7a74f99989e3e646ad4f7196be2d548ea536f863a156c9b781a31ee149a67138d1722e5)) (q (ReplayFast.packedGroup 6 0x4d5c6bc8e0b14563a726e2cd971c9e3712824cfc526d24aa476f835318de3e9c67a8f8f254a2554785904919720e5c9a68dc10a4a4d6277ccfa71b2e3a4465c8ef9269932ae7d38d971d2232e46559356a6d33f147d392c119d64da495d8bd3254a2de45ed8bd52322462c78e4cab959e4d329b4d36919564da476e93291f8a3e9c9b18f890cf630345e88887208e25549524f899aba3e247a192de99573d0c6555369a6523f147d38d971b1e4a940718edf26d23b7c9528d9719823f147d392cf1cd623ac9638b951f8a3e9c963934d0afa4a944aa8e9522b12e5697f875f24062e547d3934d1b2e23ac6378cc11d2a4b3c7358ceb19c6366c59980111d82457c74e8fe7255a3d4c8c58f1c972b00447699356a6d33e645c58b89232e4da465c8b94a6d34d342a093689f13332c6cb88eb1c9e330471292cf1cd6313c6378f8913de418487e4f89a59e39ac6658d97189e3e246608ceb18863902830cda519464182963cfc51dbe4d8c6cb88eb1c9e31bc67a8f8f254a0f2466093291f4e4b3c7358c4d1892150488f92c726b22ccc4c48e89138247b46e092ad1c1e42347008d5d26d2441a9b1cd9711d6393c6608fa71d2232e49b1934ca6533b7c6cb8c7b254633049948fc51f4e4b3c7358ccf19d633347ea8f2f0cf64a7c7488cb9269a150439f8ebd223d4a7e9528fc51f4e33ac7ea8f2f18f64a8c6cb8955253e11446498f7f23d6038c6cb8c7b254633049678e6b25ce39247f28fa71b2e31ec9518cc1259e39ac9ce8b95267d47ae8f588eb274630346ae8bd1110e411a94fc3c912aa038c7e28fa7253e4ab46758fd51e5e365c63d92a319824ca467a8f8f259e39ac6c793931c924a5c6b48e1d17263abc88990871a324c2c74c86611c0e3702843cf7f1fca002c8b39087172a27bc7ec934ca10f31ec95193291f4e334466688b5172a15049a653939aba2f444438c0d208d47ae63d8d8f22262e4c757530ba61647aa94bcd9718f64a8c99492cf1cd6313c94b93931efd4a7e6758fc51faa3cbc9948fa719ea3e3c9678e6b19a6333452b8e21253e421c6ae8505110e3c948448e891bea397c9528dc1079238048464fd598f64a8c9948fc51f4e33d47c78d97259e39ac6698ccd10de0d4c7ea8e330e7e4d3465c8db71f8a3e9c71092ad18f64a8c6cb8e330e7e4d3465c8fd5101a41e26dbd1df210e459c2828db7181a20347bf92971aba2f44952907912aa4ab48238f2502121eb46e0507998f6363c9528b9301c63abc8e891129c6731ec951835310de365c66093291f8a3e9c9678e6b19d6366c599801126ce47cc76992ad1c66469c74892a516e6462c78e4fd590de365c63d92a319824ca49678e6b1c3a47cc4758b331b45328629d8d971c9e4b3c7358cf519e241f461c851319420fdc4f790e71faa41e26bccd97259e39ac6758ce326ae35e474e4ff3a6723fca7ccd2cf1b1e3e6496c529fa652365c9678e6b14ae388484392970a0a4a7c7bf4cab9e02363c6278caa9713363c6278dcb259e4b9c8cb82711a914bbe70091c0a65331ec63692a296d32de47be92fe9af7273c02590b0a473333c66889b11cfd386e6cb8acf1c3546466ef9190a107365c7279082a6b3365c66092cf1cd64d6275ecebd16a5365e5cd8d971f8a3e9c67a92391f1e35ec6e08b6926523d449778ceb246a23e46ae8e7b1e5d365e7e28fa719ea48e47c78d7b1b82365c9a68b890e1e4bbc9518dab1f8a32a484c8f4297132e247e28fa719524bbc96092bb17962ffc8e18df325de4a8c6d58f2116d24ca47a88b891f8a3e9c65492c125762f2c5fd914325862ffc92f8d5d0ce63a7c74892a50f9a365c9a68ba7259e39ac6678ceb199a4bb48d98f2f00160e247ab8fef25ea41925ffcdab1e422fec65481b31e853a7e6d58f211f8a4a947d38ceb1d3e4ab48c58b731e392fee7e28fa719524bbc96092bb17962ec45d38c4d19d6310c5cb92a5217e35449568e9f23163c745fd8bff21d637b45ed90f49d3f3f147d392ef25462e2c5b493291ea22e246bd8ca925824aec5e58d97269a48e463d92cf1cd6363c67a9311238a3a7c6ae8df9232e48d466392c313823c7c3398e1716514ca67e28fa719524bbc96092bb179630349529329174e3db45ed8de4a65305749524d7b9af605749524b8982ba4a926bdcceb1f8a3e9c6548d7b1c0a4bbc96092bb179647126bdc31f18692da667a929ca6734a8c63d92cf189a3b6c6219338a51306548234e179c8a385a61cd2cf1cd633d4678853b20f641d428984d721cd4ce604489ed267139ee9518c7b259e313476d8c430abe09c499c52eda59e39ac6678ccd198e2af49768eb0974f4bbc9518c7b259e313476d8c4316f22e9c99cd1951a9d4c9668a8dbd264a056c99c4d979b2e32a497792c125762f2c14b8b791cf630e45cd8b971f8a37a49529289188e1f340ae91d91ade2da48034d979b2e4bbc7d38d7b17124b84791932925de4b84791815d254631ec6268edb18863d0c7a092ef25c23d0c7ed8f2302ba1f349518c7b1b1e2de414b8fef174a471470191969e83353c8ca8fbb26ea2e926cbcfa71af605743e692ef254631ec78092cf1b2e363c6278f211e824674929932921862e9c5d292bb052e2f2c8038b6923b14b869518c7b1e024b3c6c78c4f233a494c86192e122252e267d38d7b0f9a4bbc9518c7b1e02) (ReplayFast.packedGroup 6 0x1cfc7148e2f1a8a333c89c8da11b1e4d447908f4325862f0c1fa92a511b22f6c3b25171a1ca45c48d84d7f973635441698a3b1afe2e0c6b780e31e0215448284f0185a63c046188b6316e628ec6bf8be517be45340e8534da69a3f147d352ada55a3f147d34d8f9b1e313c6e58d351a9136ae6cb8e9125461cfc9c08e551b1e36ac5c592ff269a4ab495291970422038c8e84ccf999e334c3fb87871d0d4e0669a93291a2a4bdc9518c6f1b2e330471292cf1cd6313c67a8ccf19e2334c9c08c7b1dca4ca468a92a318de365c6608e25259e39ac62788eb2722369a772cb891e5e3b94950939121ce0abc3fb87870662366c8528a670a264b4439f8c9d217236f461c85d31a8a0814743ce8721754e069948d15254631bc6cb8cc11c4a4b3c7358c4f25b223ac9c88da6a5b334d499492a3259e39ac6c792d927024c6c79792e705da3abc88953819b1e313c6e58d351a914b666c78c4f1b9634d496c93811a9134d699492a31b2e33049678e6b189a312469a93291b2e4a8c66092cf1cd64cb49a08c9a9a6b34d44758f991b2e392466593291a2a4bdc9518c6f198238949678e6b189e418466593291a2a4a8c6378d97198238946279390a0c341848524f999f323cbc56f8c9b220e1e4269ad3291a6a4a8a97bd2a30e4e4ca2951d2a31f8a3e9a951d2a31e5e4bdc7a192a50f9a4ca496092bb1cf60e345b44e7ba5824aec5bc92a31e5e4b3c1c48c2d1f8a2e5c6c78c4f1b9639ec6a492f71e863fcc67a8f8f254a0f243e68d972652330c5cd8c4d19d6310c841934d16d23fbc85f8d5125364ab46f78ddb1bd23b0474c92f10dae41248464ec19a2a365c66192cf1cd633d46788c9b00161e447888ec121724cf4421910e9e5f33ac79752a3a65234546cb8cc31b1e313c9518dcb1c4a4b3c7358ceb11aa3b6c99488d519ea30b47c792a5158a1f3468a8d971986363c62792a31b964b3c7358c31199e33c46698e4f1b5a344c9e08d4917223b2c7a18f4f17863e9c960934d1b824aec5b48e011d5a04e46d1836506f64aa47a490709db73b6c6a48ccb15be326c0058ec91e2245c46d289cf2172104c8588d3f027246c276dd2cf189a3b6c6219368a783365c72788d51a2a330c9518e25259e39ac6278ceb15be326c9e0800b0a2604e4653917123623f42689cd971c9e4b3c7358cf519e2081447c83391b7a344c30d931d221d3ab67d38b972652235495280e3158a2e6c6268ceb188638046d18b9f1d5a008470792cf1cd633342e9823322b6092483a4e0fa55a383c92090bf0aa241248288947186941264528c349b473a645eb91c09d9733d494e52a98c220dec83d5369a6d2115452e8fbb1a9d4da69518c7b259e363c8ca91970cae4aea6d5cfc51f4d3cbe7e28f2ea6534ca467a929d1ea14ca66168d8f26523f1c7e28fa71b562f1c6068edf26d24aa46cb8ecb0f32368c660904514fa4bfc4c987b32091368e76588c11f8a3e9c6d58c0d1dbe4da495492c125762f4c0ca8da31c364d3465c8cd1121e4bfc5b487b322921eea668cfc51f4e2e5c5cd92c125764da49548edf1d9606545bc87031b2e31346688ccd188632ac6598cb5197e22d46ae85d317224ab47a192a50f9a3fbc6a890be995732ac4aa92a499573f146d18ecb078e32ac7d392c1257606545e984350776303476f936925524b3c7358cf519e23d9c823880b1d323c2c19c907d20ea144c26b910e9e173f147d38cf51f1e365c9678e6b1d32326c6ae81091b8145268a48f0a9b573d0c6d54da39f8a3e9c96092bb032a3b2c1dd8c0d26d24aa49948cf51f1e365c9678e6b1b1e368c9708f43254a2e2c4aa91970cae357476a8c9a9d973b7c7e2936925524ca47d392c1199e33447658ce31b464c4c65c934d13a63be495d92e117a62de40ca8f43254a1f348038f7d1cc64c0497f5313989e47e47e28fa72652338c6d18ecb1dbe4da495492c119ea365c71292cf1cd631346788edb18864c4c6718ecb181a3b7c7e28fa726522e5c9b492a91736363c6678cd11cca2f4c0ca92e11e864a945c58955232e3c2c97d8e930f664d3497f89d31cfd4c4e6a78c6f06a63b94941851326263f147d38ccf19a220344c9934d25fe29f48645313a54a25549898c0d17a24d447858f431f8a4da49548fa71d261ecc91c92fea627357466593131936002c7648d7b22e53be676f8fc526d24aa47d38cb9269a274c6cb92cf1cd631bc77c873f09523b1488f51f9976647e26d1d2c11b2e4b3c6c78cc1197e4aec6ae865708aa465a671cecb225a303476f8fc526d24aa47d392c11b2e333c6688ce3177a330465f92bb1aba06545c88f43254a1f344aa8da316f2365c7278edf1f8a4da49548fa71cde33ac6668c431d2232e49a689d3117e2b3c7408f7b09523fc479388e51f81368e7858e930f66368c97f4ce39d9644b476f8fc51f4e4da49548e9519c637144aa92a49b8b3d9c7488cb9269a274c6e24f679f8a3e9c96092bb032a2f4c6068edf26d24aa467a8f8f199e334478590471d263d9c74c8edf1f8a4da49548fa71b2e4b3c7358c9b16523ea46e18ca11f423a24119934d255a28ec82780e325493d9e6ae8b911ece3d0c3e68b691b47243c73fc1391cfd4c4e67a8cf10ad611849414ce39b2e393c9678e6b19d6310c6718c6f06a623ac9898da31fea00448028ff11b863b4c8af863711ca)))) (q (q (q (ReplayFast.packedGroup 6 0x4afe67992be98cb319463390a09a57349c6968ea19d4e3a826d4d26d158a3d546ab8da91d4d348e6918d2b1d5533de68a87271b79369e6d38ede99e733cc67b929ca59b4b347c74d259a4a3e3a91acc2d246937066e08f8ea43330b490c52dda5ba3e3a8f6d1ed1f1d4d0e6169342a60f30b49834eab985a3aaa7cecf9d1f1d3a867508f8e9eab30b47aa521ba4363e3a6abcc2d1aad47a672d8d1909ae47a29c0cc712211491e57a8b452416491c91450df9c4a32fc86f511f8ca6331488f4e859e723a149c04f8f985a1dfc7c752f79b360d4c76f4f6596f2283c81f525b978a496a5a5ca5723bd4afe5af8b55276e4afa6accb251dbd462e8dd8c991d6132960608ca498d733148144e7d8566329280ccb79052e3fba990c5fb05fa3ff2906cedf1c4a3314665920d1fea1e8476989ef23ea437a851cbbf1a2a43d45e88f509b0339546378d1527223b826b0d26d158a3582670cce118624a7494851c3a4da05745e08e052385320e6848f4ea59b024c0c192cc98d331a46329108a1af30f461f90d6990b2bd46428c831b013d2e74c8f4a994f115c6de52678a4a1eb49334ca5998a3ac2885c33321413f3e1cd8cc31b794f2e62693caa71b31349c65069989a41a26adcfcf1ab5481e9038d5aa4ab313492a53ad989a4eb29dbcc4d276d4f2662693c8a5273134949528b989a4a2a70acc4d1c293d167a28d5aa2c331348b05189a312356a79acc4d1e69438e62690e29fbb31347ee510d989a44328bacc4d22e94596626916499f3313467c50d3989a434a78bcf171ab5441662691049f1b31347c6500f989a403a7a5cd191e9547de8fb910aa48f1f948145015822640525c3ca8121213cf668b8e5d1e7931de6398c77221540566059014a27f313489f511183463d3a705c29f1e9d3b9e5e18ee724b5405e6428d4f1b3144fe63f8c7d227d487e6268c85190644fa7d1c5d31f454c467739310988313dc76f8c411dc134966958d25184230a49664bf197e2309460e921ea5234a446ad4f1f8d2622fc1b580dd198a45ac78f901718ca1e4459491071b8631d47055113a33a444c8888b8723aa491a83dcd9122263d8a80bccc5202e41ec6528ca72642428a80bc6370f8a401480b524b989a492c5a68b591e6a2e2c7f69018a02f3134949865309ee429c6599054a46748cc6ad4e3b990631f47e35227984a3d44611920499df482c7b18d8d1eba30666428c83257d308e6118c191a4e33bc755527595ea482c8ea8f6324e948966268e1d1c2a489c9124ee782ba49b2674d113205147566428c8323a94a4666f8ecf25223d3a7c7cc311f1e33bc6748f4ea4db49b46ad4be79036156c4898cc317ce3b9c7834ce5998e36f2909c79f00160d1c7268cc71d6246ec82f8c99113246da9dec99f05b64ef285bc38d019a42da620cc412425405673a8e9520294dbe4898cbf26dd485e7138ce5242d40d67328e95206936d65e38e951b6932c63f28cb11c752dfe70681c916fd4c267278cc1261140f680b903ca31f32b48c751f5995a2ecc8fa51f9995a47e28fbcc7723ed34366868c6b1cf93ee67dc8d5923153d3e7dc8f4f231548166ac865c9d9f3d3c32e4ecd978a3b3287eccc521f93a3e7478ecea69f1c9c9a74ebb99823aea9cccc6d2731378e6628de2a23f31bc88f516b856645aa5a8ccc516a1407e32b901ea003431c800532f96f24cba5f3ccc317cd321e37b8c86a5b74b6c3bf4c9b997e326a8fecb7523f94cd63f99334970f2e1c902520d997e48326a4cd49218d2e1e5c38b4a9ec73d947b152b18dee3e12757d0c31d5e4652670cd5b19c233a49584cdf9ab6337c67392b0a6532e2c7918d8d17263d729c0c42b1ec13ee67dc8d5b9ab631366268ede971f38648d34da99c0206746d45197a32e444a5c3d113170e2e3c8cbd1971d5f31ec7574c4d989a4e0471b8e2f26524bdc9518c6f1b2e4b3c7358ceb188634d44758da7242a3fd269ad3811cae39547178d352652345497b92a318de365c66092cf1cd633d46758cf118862e2479792f91a6a4e0472a8b891e5e395c9948d1525ee4a8c6378d97198233d4678873f208a4a8c6cb92cf1cd64ca469a93811caa2e247978e571a2a4bdc6608cf519e2398c53e8c9d194632947148ec30ba646c48878a6720f618dc7888dab1b7946c669a93811caa2e247978ca5259e39ac95193291cc629f464e8ca31c523b0c2e98d1525ee365c6608ceb0f8a177c30d907b14ce46c46d58d7ca08b41143cc8b3303d63b149418ed11e56299c9688dbd18723a2c2e98e911d1230b4956934d1afe4a9297ccda725f23fd43cc8b33002207ac762912d25063b448ae8f2b1fe2299c2898f8b25a242e461c82050ba6351485d8607199d31369c08e5526524a8c6cb92cf1cd6313462492d9220e23ac5a04ec3a6524bdc9518c6f259e39ac7618f4720e538a669a93811caa2e247978e5726524a8c6378cf519e238a45338a7b21ca459c7614e299d124a8c6cb873f1a6a4e0472a8b891e5e38a472b8e2f265233049678e6b19ea33ac6788c43264e3a2c2e991710662186c4db91391dd644f4887915d185a4a94956934d1afe3a448d28ff11ce2046405490baa2e334d49c08e5517123cbc95192cf1cd64ca49938e571a2a4bdc6cb8cc119ea33ac67890b91b7a081425f91711d2634d49c08e5517123cbc2e992a31b2e) (ReplayFast.packedGroup 6 0x39cc57891c11e9643a27cbccf31a4a41a495f93b725ee40a49a787e509ee15547228f971c56387c6928cf31b724594036938522c5387e70f90571aca3b7c6378cb1214e1d7c5ad90d519e64b3c4948edf20d24edc97b9029257e4d3c3f28c6f09ee429c1a9875f16b639142aa8b471c96403c6fe91fb17823c141528fcd16ba06ec0e98cff1a0a120482d905f1d32470473990dd1a8246ba86ad10d091a2c1c86a8e7921252d2e5a592329e0b33cc9368d25259e4d3c722906916f647ec5e08ddd168e392c8078e091f0237f49db92f720523b7c8498f05150222647398da923823b3c7544cb19a4a33cc722879900223f347ee8dc300da3e5c8b18e2b270931666928cf320d24afc9db92f720524d3c3f28edf18de2d1c7c68b4521421e6459980111f9a370c62c855519622d5c98b92171bae4a0c7ee8b87244e47ea5c3d1991c8a2bc40368b8698b333cc0088dc320d247ec5a392bf276e4bdc814934f0fca3e345a2938d1c3a3e5c9139198a14333cc83492bf276e4bdc814934f0fca3b7c6378c51214219644f784f718b24e3472a8e1d23e6477c0c68da51c622fca725ccf320d24afc9db92f720524d3c3f28edf18de33147258de3271a38749d1939c9bc733cc6928cc50fca3b7c63784f71962378c85090fd120a1e645ab8d0925054d3e6799069276e4bdc8148b471f1a4afc5a291fb1dbe4d4c9a78cf320d22d145a38f8d26a647ec76f8bc3275633cc8fd8bc320d24afc9db92f720522d145a38f8d26a64cac9c6920d1a4a4a72906d15124da3b7c6378cc109ee09b48508b7b17aa37747c08bbb17b649429d5d3ab1e114d3e8078ccb20aa3c245e093aa977733cc0088ed31c4a3b7c7a88d151c162eec9c8532ba59e33cc692926d20d237449db92f720522d1c7c68b7b257e37748fd8edf17aa4cac936906916f63ec4936906917aa2dec6ee8edf05e60f4c9a78cf320d24edc97b9029198a395476f8c6f168e3e3495f91fb178e2f047848e2504da39249068c5b1b02428490292171e2d4d3e5ed90f4a657403c5e18bd71bfe3e048e08e9917b22f6c94e9151275643ec9288f0926563d44705934ea0ab34946798cc51dbe31bc712826d1c9248344898c5b21421e6459992171bae3f727facbd523f94bde8fd8bc520d233849368bd516f62f6c8c851fda4da47ec5e28e6520d22d1c7c68b7b1bba2d1476f91fd05e62f6c87a4e4f9a4a33cc3f283531c4a330472792f71fea1e6459989132212345c7ee51fba0d22d1c7c691faa4a349b47048bd124a144be199938c96972f0c5eb92bca0af38d482b53179c5e4c5a889cd251a56444c7675227a54635d2902d2051a5a489a995c26d1e124c445fe8ce0a57b4b3c95e4de38fca378a913cd251ea2489c7538f54a33333cc8cc8c7b265530ce692926d17962dd45ed8bd518624a748c89290a0d333cc57a90689f3b34946ab8f9d1a4a355c6198c1d16964b727ced21b1f3a30946938ece9d530d4c393918923da3d42806ccf319860e6c68b8e250662186c77591a71c5e38d49508ad520194e769ce8ea9225e4154885865918b249da897c799002244bc6e18f97236d2d2e6968ece9c4331c47108b4a98d73ac45a78c6aa703395476f91f51a2a4e0272ece5d0eda3622889cf551a47348c75352059a4a3d445f89204a20b33cc63f8c7d22092fbe6798b8b172633ba8fdccf31b9647ea5a7ccf31e862e2c5c9920aa6434c849488ce71d9e3a2451587ad11f60ce45a78cf324da0ce43d68e8925222fbc5f68ce71d9e3b7c8898cc1197e330c7a88f5b1f1a403c6e593532052407c7b851139dbe39443d68a2b1d124a446738ecf0f3e002c8898af5249a3bac19891271ea23d6c933511399e63b7c3d68a2b1d122fb48898edf1ca2389419c87ad14563a249208c7323ea47dc71c8f5b1ea234548939109066231bc775913b171d444e30d91271ea23d6c5af8b551f1a36646e59248969f49b45f78bed19ce2d3c8658f5b1ea2444c5cf8db1085635447b0511399e649b46738bed17de2d3c865911319e6310c76f8d1511aa432c6738cdd2516310c67590cb1dbe2e7c6d8842b1de63cc47b08f2d165e384c6e985511f5e07dc826528b973e4a2c6d882190f160abc198842b1cb2449c85b8f61196634345978e131ba622d47458faea2272e7c8898db11e4610ac7988f611e5a384c95853219a4a1e7c9908ce723d209f487251e99a4a1e7c9908ce721ca47a476f4c0ba4da302c3ca8b42a4eb33cc7918b8b172649d2784ccf31b963c225a7ccf324da2e7c7c68db11b964d4c2158f71169e2dec7d84f5b9eb6072479d4f5b9eb63cb4675812d101a413a8fbcd251ca23894673905f0bf622648878e5723ed31ce6798c73185631fc8824f5b9e6210ac5cf8f5aa48333cc5af8b552209499e9368cf307a60ce45158bef17da2e7c7c68db126a647f421592f316a2499c8078e131bfe49028feccf324da372c9a991fd205134d64aa926c98870b4c9364ceb81c649b2967cac524d9365e46c926ca54705749364f8f84a649b264cc7cd24d931d66398c7520ed46ee64d8c9923754a2672686611d614ef66798f3120d2432c7968f6119e60b749de5151984230a46954ed9998a06dc5a88c6f06a63b629dece1514ae38849de4dd99bb22dd48a84da78666369a73ece4b1cf92f4e5e98c0d2511319e54e8c7123c1)) (q (ReplayFast.packedGroup 6 0x46545a68f2326523704991919d02862e2c7268eb11bc6002c6c8900525e6447c7965307a5224c1c6ad51bb8016435c7248cbf2375423e7128edf1a2e2c2c8478ef7182a1e8286dd0c51e7e33be7918b8b17b62f546709253232230965e29028983b3074612921aa64730846e08c290db219847504f319e6235566aa842a9f2338140d98f90a20f20c47584ce59a2a056c6724c3d9ede30f263bcccb18de2d446d2800aa6b731bc39392a126b5462e9498791231531a68828c6918ee441a89ed0b506623c44775913d21ae4c8a8d5cbc11c0a06cc8d55113985230c46109112a18f431c7908b93171633bc5c98eae99df2d346774eaf97163aba8cacb8b232930fe606867b208d46ae18f8f90a0a3316c7834f6597963d92829d053099a41428ecc1b323b14c4637b93109a03469c68091aa987b30f461f90daa0ef30345e390f498c33f1c8144c7598ea434c86d8c611c3a41da8cdcdd722e9431686290c3169a466c7598d9298a331bc3938c509e272b7c9838f509c8f391c7894c5d9c1a309a75dc541198209b47128ebb18ba316c8d587a1078e3bac8fa8dd70952442468b8743279a3f7275dc541198209b47128d851d762ccc0f592171226375c67c51ed8cf647b489dcc0d208d3ea67138d171979337678b8cdf19ba3ee26d3c7e51b4e33249c08b32a3b748648c491db24093e367028e011f1936f67248cc71dbe34546de8edf1a2a39247128cc719960cc430d92131dd63ea489d92a1275a469c64d8c6f112238626decdbd216a1e8468191a4a42726dc78892131d4a396c7fe85fb21c934466888331194e43029d6d3ad21514cd67088f84a73731bc9cd4ce99bb24bcc6744ee79bfa3b9a6dec4871a2a36f485a865915564cd488752139c9a121c4db8f111d4a484c2fd905ea5133f949449136984f0f4c6134c438ab63cb47988d55085535868148d6124152f4e7d48c9aa4db2c948234b71853e46928edc2011232444a951d2a316e2476a6eccdd924d934d669a8bd2a197432c6218e84a4b74a8c92d52cfa59e4bba80ccc992031471695191c4a48f33cc92350a3a14649b26a6d2a31a993d9664c8f649b0333cc6c0532999e64ca278fccf31e3d487e679921ea44b33cc912513f99e644fa677ccf319dd492e679924aa32346449364fb19f6249b2741cc431d05321e643926c984f309c93651f1a3e249b25b9cb7324d92dfe5bf926ca48b49149364f539ea649b2692cd2519e64f2a91acd252469450e9519142a0df33cc8374f859f0a49b27c7cf8f19d64e3a96dcd2525b5407e80f926ca6a733cc9a953ad9a4a33cc9d64ecda19632647664bb79a6a2eda7fcd2a31ff136966798da4a3cf33cc8f34c47988e49b29e4cd2519e64f22905ccf324154cbe64c932ea6eb4a8c9ba535da59e4d72979d2f324d94d0e6929342a60f3494983529399e64a4a950ccf325414a76692929c9c2b33cc70a4cad995a2ecc687815505ae2d22755cd251d553fbe64c8feea2c333cc8b04d519aa249b27b0cf612195439669290e4a26f349489b510f9a4a443a871cd2519e6438a7eeccf31a4a3f72886cd2519e644328bacd2519e645d267ccd2519e633e2869ccf321a53e967d290ca9e5b3cb45f6539199e64e427aeccf31eb9466e679919aa33b33cc8ce525399e6494a914ccf324513d566928f54a1f743ec93650f5a1ea49b26abcd251aad36d669a8db49f234a8c7c850ab9f1e42aa8ecd2a323b1475e95191d6a3974b3c8e551c7a59e471a805d2a32389470696791c0a37f4b3c8df4f799f1e3de2829cceb20a541466759050a09f33ac82750479a6a411a81fcc99207d40ee675903aa07334d481c4c2d99e634946168c4d20152eae967921917552fc668c8ede9f7334947dc8bf11ea13e766798d251a1234448864c159dbe47d460a4f39a4da2fb48c48f391ab63e742158b7f22413cf63b68f3c9f1b3fb478450cba1962fb66798bed1f1a372c8979029257e41a4807938d0e0e3fd29c6ccf317da41a48078f8d1b9644bc81492bf271a2f5430e91fca0d333cc64c92cf1a4a49b495f8e6b20d247ec5f68f8d1b9644bc8148bc51ae24cbc5af8b55249236645bd8ddd1dbe38248fe8f8117ae46fc8e38dfd1d323c244f48bdb184230a46aa929d22a249448c8911308563d447058f1719864034992512f99e62fb495f912f20d22d145f68f8d276d44be80780c102864e325f6cbed19c14ede67992bf276e37fc9a9822d225d4ede96791fb17864afc7358bd7237d4afe67991fb1dbe41a45a28b47257e4edc7c692f7205231bc9a787e51c96403c850926d19e64b3c8348b471c96403c70493b725ee40a45bd8ddd23f62f046fe8f8118b233245eb91c1257a481c6799069168e47ec7c68b451aea4d3c9c693b725ee40a495f8edf06a621bc9cc8e45244e4662903cd5b231248149039015196142867848e25198242843cc8b33002247e46e18ed31ffe244c0cb8c5f23324c5c6fb8dd71c9e2d2a658c201222535d68a892a320d247ec5a38f8d168a35d49368d2520d22dec8fd8bc11bba2d1c725900f1c123e046588bf9253a4a426bacd75233148666929219110e3d42658ccf3259e34949a78e4520d24afc2aa93b725ee40a427b91fb17822d1c725900f1bfa1f9476f8c6f1962429c32c8353169601b47cb8901031a0e146e18b5d22ee341478290911c5a) (ReplayFast.packedGroup 6 0x2ec45bd90d6a003491c5d89195169a2d6479a932317aa40048638fed1bfa2f245c58b9317ae2f645ed8c2118524a748898bef24364af48e091bf1e424624670919116f62de46308b9b2622475c7968e9117fa142c29280dd21f63d446bb8cc911fa453c8168d4d1ba63b748a18f611a2a4b0c72f8e46a003491c57a900117922dec8c75035a06a3b7a800d247232a2d345ac8f3526463fb48008af516f62f048c75247a32a2d6479a9323248e3a6487a90c722ea3fb46428cc117ae30c494e915124363a848888e511ea22f448e091c71bfe39ac7698c22990b46545ac8f35264643d48638fed248e3a647e38c61179e2f5c90d8c851bce4702769c8eb1da64c22888ce911c1644447a88f2d17a23702769cf831da63dbc480801118c943d6923932321ea486a6e0cc0d101a411a87acaf516f637746428af516f637748ca8b4d16b23cd45ea8fed17b64a747508f51181a43d45e390009d4330a46108ea0990b2f6c6108c29253a49447a88ea18fe6220c7505247a32a491c8ba8c851b824a746994c6598ca48748694d33a32a2d6479a9323218e3fb46998e91131228641028f2d18623d3c7a8880d21b62f4489d4d339a6639446608e252646454467b919516b23cd45ed8bd722a230c476790c71fda2f0c6608e95243239ac76f92871f063b4c0088bab18de33041a98d9b0e7e4c847a74baba312221c5d58bb718463e944759202a50f3b7c6378e95178639446609309250e469c6118e6d0e7e2eac6cb8d2d1cc60d4c7a790a5200a4c826cbcd9707d133de7a88edf19ee3454198861b136e4d6c90f8ea51c72395c71b905f221e47dc6a28119227934ce8ca8b52a43339448e3935d2432308c69688eb26123e0c480879f1a6534b66ad8be91a5934ce19c86931a6532169239195190a2d4a7e3d19520523f1c71d9016990b4c8c94e8c61232a2d6479a90c71fda2f0c5ea8c8517b64642642cc31252131868ca8b7b16f232146305247a64646545a68af51bba3b7c5bd9247187a491c991921b1dbe2bd45bd8e6504da3ba479692f326a62f0c8c7535395ea2dec8ca8b591e6a2d347f6924b26a64a748c78c41178e3d42732caf516f646545a68b591e6a2f5478493291fda13dc5e18bdb2322399261ecf3f1e8643141368dc11a922e2c5c98bdb253a36349288f5d1ea213dc10290349dd333047288ee9131213dc61e8ef6a48f2bd45bd9323232a2d34923932315ea2dec6128af516f62f0c8c75247a18a2d3c6a48ba3a0522f3c8c750db9232436a612ccf3184a463a929cddd232a2d6479a8bd51e123c8c7f68b8b17b6494c8148b75179e43d2732caf516f639946ee919516b23cd45a68f091e464ca47f68ba317162f6c94e911324a23c5c7a8858b206a194c92392f31e59436e1008d2aa647370499190db232a2d4c80592351d621d249a18c311e61402e8ca90db26462d4c6708d4d18462fa48058e910dee142c796870f1dbe4a748a88f4f1ea2484c672500ba32a2f0480591d91bd6309c5cd4d4d9f623532611cb4d184641bc5d18c191716465a5a9cb4d1e862fba7d8cb7b1f6135369ba8b9aa3b32f048ec4fb187a63ec2623cbc1188e47645cd4e039c063532991d3231b8144ae76f8c6f1c4a1cfc2a08d010f420f1c7758ed3182a44ac254801116a646b46c24e4d978e47b2991d19521b645d49918e4d197e332c8c58fc724aa3a449de9029216a3cb46708be9025a454494e8f4f1b7a3d4292ad195169a393465f918b20de38946659255172e42d47968f85143208146348f93193639f45a88e6b184646249798f8f17353e166658cbf1c9a462c85a8f2d1f0a37bc6f581c9266a2dcc7b08e5f169a41bc7128edf1d6e308c9798b9b2076203423a8f1119ce36f49028f5123123aac5f88c76a077393481d4b97a32a393465f918b1f8e2d348148b7917de463c5e28f42a4ab30c494e92909e632f1c74c8c3f1a594ef68ca8b4d16f22fbc7a18bc5231d42d64c490b49d6f4c2475b8e7c9aab35549de524b9e62492a679cf3119e64952766cd551d993d866aa8f60a0272e5c8094f359e623cd27d2cd551f493cb67988f2c97372e6c5cb903ca18b3f4c8624f3f9e7e431285ace251dbe1cfc63785411dd2469c3d083c71dd6305479e8dd7225612a45a9910d235b26848d65175969a3c8c5f74f119c9a462c6658f1116a248ca788cbf900161e446348f1122ea3e7468590b49d4f3d447538fb89a5b48cc8c48ce71d9d349e6938d2d25b931a66aa8bf900161e448cd917519763a9c6348f511cbe3d4c7b0503ba076413c5b78e89215641747358bd3000d466e005919b0f21308e5c5907a98672d346194ea79eaa34b46118ea69d6348d42858eb1268630c4948521b984230a490d4c159dbe1d0c60a50db95ea37748ca8b4d21b63b7c5bd8da51cca331463791c51e8637049918b8b17262f6c5ea929d1c9a363486b8f511eba1c9c27b8143214a3ae46354da5a1b62bd48ca8b4d18662bd45bd90db1782463a8e2caf516f62f048c74c47988e37a48e24c33969e30cc814518f97b62f548c88ce0a1af2f3460690f4a0ab30c49484eb19aae307494850db99963b7c86d8c6f198a3ac47128e4920aa09b40a190d71f06463c6d28d0124d2378a86dcaf516f6436c9918cbf23763e0c8548c3122a2370494e8a191e9d378e68491749d633cc46628edf15ea))) (q (q (ReplayFast.packedGroup 6 0x4a2491a90a90182323c38387a11f0633a43cf8f611cbe47da66eccdd1c0a38949c087a116e1337666e8f5116fe355a7c9ce551c0a345c7968e49197e389457a8f93183a423c78b8ea7181e30c44068c0b025a38446da8d2b1a463d3a753cea7270208147184c25984a2f6c618929d22a24934660826d1b023d3c68a829f23ce41427a1d0c51e8630c48a88d4917264a746708d171e9e3cb49798b7f2452486c38392889e132e8472a8e0515ea2dec76f8c71168e3cd46ee8b451e123c8c79f8fed249a2e4c6108c29231e3454663920b259a2f1481480c118a207ac7649390a27f3854882913f1b32434c8b0800b152a01a43d0833d101645d47b18e49197e3b7c6568c7121c6437c6738d011a3221d44f7874321ca3f9473580c10e0e2fd470c9371034615fc6838d0320ca42bc7448fa51f7631f4997901317263aba7ddcb53218a3abc7dd92c30b563de27b1ce0519e63d8a8bad17517263aba944cce71c9232fc50c90a9078e3e0c00592889a2f381472a8e49197e389476f8c711a2e3fa43d091f5182a44244f7936e9a2f39547028d171c9232fc7128edf18e22bd47c9919b1e2e0f4c6eb92451d063c4c88391889baf32fc6eb8d27221a2624718c7a121513b267648e31194930766938b7f19c1349e6938c1d1aae3d3a871ce051caa31c465f8fa921be34248714d179c0a395476f8c711c4a32fc68b802921521e848fa9108a49b4a7483b8f509baf39547128d271bae26243d0924c98f731ec7024ba19742381263ecc7d1c09395672a8e0498ff31fc702ce05232a2d4c7489247232a2d647738b9a96b33a449238bc916f6463a702caf51d22491c5e48b7b231d491e9238e911c0a3a5c8ca8b591e6a31847e391f1218e3fb47ae8cbb17364a8c8ca8cbb17363f1c8f88b591e6a431c7f68f5d23562d4a951cf2d102e3fe49518edd20a61c9c74488f708be3ce265dd19523e232ec5a94f5da32a47c49238e911c0a3d748eb8bc116a547c69238e9115ea47c46704fc79f8e30b48ca8e9118662bd2630d2471d22381474b919516b23cd46308f9118c23a449239195169a2bd486b8cc923e240e476e8c6f218a3d0c6a48b8b1726444c6658d8c9f23431c7f68f9124422e6c62391951f2248845cd91ab16a5311e7968817188e4a8c76e90530e4e3a2422f86d71e73139c6118f391f463d828d5ce91248e46548d5937520aa337c8b58c22a44346545a98cbb9d222dec5e0918ea2d712dc662916b1cfa32ec9104f91a32a2d4c9238e911d2e46545e08f5d188e3e447018f2d1736308c8f88cdd181a47b46e38d5b260e3c7a7aece91248e02c418f8cdc9b1b363478b8f5d242e050c628503995ea3a445bd8bc1231d435e57a8e9117b62f5494e90d71ea13036748924717823d4494880b1181a301481c4c619f8e3a448ca8af5185a30ca7e3cfc718c23a445e5918e985b3a446308bc1231d337e66f8b4d16b2206c48f8c2c99bb481466e4e91a48e3a446708be91bbe38949948cc11c023a6408484eb004a06748938d2d1a563d447058f4f1dbe34547758b7f26b63cb4717873f1a0138067008e91232a3f3c5a94e019bbe33845f492471d22380474c8109004a06748938d2b1ea22f9c7a74e0195ea377c9948cc119c22fa49238e911c02472c70689a3184d472e76f8c6f22a22f5c94e91cb1ea22eec925ce6b18a14ca66ef8ce117d2491c748932924963a64012819d224e34ac7a78be71f8e2f3c630918e97cf3b7c5f38b7f1e59492e748924b15ea2dec7489195169a2e8c57a8b7b1d222f0c8c74ba3969e2e8a994ce91248e4ca493a8d3519c149d694e8f50a65304248938f50a4973f1c5e7924a9bbf491c6708e0d1bbe3a447008e09232a2d34791932924ea45d48ce8b8b17b24a7487d8dd116ca36449228f5124a61f946205253a32a33845a692751d2239d46079252a24f00940ce8d229f9f491c5e18bd7259d3bae46a8d150f423bac1988fcf224e42e467e910ca497491c5eb92ce9d233384748924b2316392465f924716fe3cb48ca8b5315ea46ec8a88c5d27924a744d190011ea1462e6a490c4a4973a4479f4d35a48e38344d18c271a6a2bd47e34e9199c22fa4923919516b23cd4748924b248e332c65f8e4916fe3cb48c58e9917f21cfc76f8c6f178e3aec96d8d0122564a4c3d0524b9fda492c67990c7253a45448ea8f4f12262dfc62e8b7b1e5a310c4d1918f184a3d445de84f71a4a36ba748cce11bbe491c8ca8b591e6a2d34784932924ea45d47f68c2118524a7462e8b7f16f641dc7488f2d19de3d4432984f7259a40d296dc73f1c9232fc5f48ea725b617bc25b8c831e9e469c6858d9c97f3462c74c924718c23b7c5e38f131d063f1c5e2918e9d073b7c5bf8f2d197e332c7128af518ba3a0c7488f6121520b743d08eeb23ea0cc45fc8d6726dd2fe65fc8ea7221a3e740ad8d0b1af92f1e60789a3248a2f1c936518ba48e2dfc7968e49197e332c71291bb23163d5439f8edf1db244ac9198e4d1d4e34542f7935a9c9b3a5c4d18e4c9eab46ec6308fc7178a463a8ddccbf248e2bd48dd8c5d1f063a448544f139e26462469692db2409348e6918f54a0ab4b6c82a512b834644aa83bcbd517b641da800c18301264392923d24720023a649918dfd17922f5c8e05323a002491c9918bd5249633cc5ed929d24363a848ea8f5121af) (ReplayFast.packedGroup 5 0x46fa889d11323122f5c89f8dfd18f64af2757cb931d5d31f663e90131b3147867028b7b23c131b66368e04a2c321bc7024b7b96f631f463f91609b332dec63f8d989c2b2dec70a8e0496f731ec57a8b7b231d31ee63d8bc9227d37f663d8dfd227d2ec65d88c7b9c0a31fc89f8c7d1c1231ec72a8edf18e22e8470a8d9921a645d45a98cad1c4a2f0c5c98bdb18624a748a891131d5e330489f8ba116a62f0c5bc918e9983404c6608cbd1f522efc68a8f4f1e2e3d448c886d112ee491490d8e51216a28647969321025a476c8234ba19c1238145d08e55227e3b7c6388af5168a37745bd8f23227e381457a8b7b1bba3b7c6388e25214633041368bdb18624a748a8925117763d4477093811c16316c3d08f069e473c8c79f8bc3249a2e4c5eb8bdb2226464468a8f171c4e39d46d38cc924524e44925935c9ceb2e8473a913f1c0a2bd45a28b9324164a745eb8bc3168e3cd46b090292452387479681751ca5428e7048e051caa44fc7128af516f637745a28edf18e22f5c5ed8c31253a4544889925121463d4466193811c164a843d08ef71c6a37cc8e08bc3179e2d3c81451c19c1244fc76f919123823c5c74c8d109ca7394c90d8f8d259e4af474c90411a593876702913f18e22f0c70e8b751bb23d8452b903f1a5a2a741198ecd18ce477c7478dc31d3248946f991c0a07f44fc488855f207d476e8ed913e9ac344fc5d08b45203e3582704ce09227d39d673a913f9c0a44fc6438e15220a3d8c0058b3320de1c1c70e8edf18e2477c2288b531d16331473e939b273e3a5c1b592dd1ff23cb2745ce8b17263aba745cc7f1c0a31f476f8c871c2a41bc70e8f630e0e31c48ef886f1d1638847348d99227e353c5bc8b9f1c0a321c70a8f6320de1c1c76f8e211aa23d825cfcb9f173606cc80c925b1fde470c6f58de9141e35648654b5396a62e4c757506fa0de2e4c757506f9dbe41bc6438b53190e44fc5cd9375184541be63f8c7b1742381463e8c871ec6366470a913f168a41bc861907b1f624bcc6a88f611aaa38846b58e6b018220c47a28f651a9d321e89f8af516f6321c6a490c517b62f54618929d178246449484c8795ea321c7028edf15ea30cc060911f16664d9c6a88f60986731ec5bd8b4520de430c6198bc1231d321e7968c8719c13a5e74b8bcd2469394e63f8c7b0e1e394c79e8e5d0eda063419e8c7520d92f3674b8bcd1d324d0c3a48eb1187e34b289fcc7b1c0a395463e8c7f227e2e847028af5168a3c247a18e051caa389457a8b7b1dbe31c46ee8c25197e392468b8f2d1f26244c66e8af516f6377483b4cdd99ba31ec7028cbf15ea2d148378e971432)) (q (ReplayFast.packedGroup 1 0x38547104bd997b2376c6368edf22c2444a636ce6b18da47825eccbd91c122ec46fe90fa98db31b47578c7d16f231ec8c74e6b9cd62f5c6fe913f18f6) (ReplayFast.packedGroup 0 0x6708bd91c263d8476f8e6b1c0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40040000000000000000040000020000800000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40040000000000000000040000020000800000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b4 : plus l z d 4 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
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
  exact peel_all [8,59,77,102,174,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b38,b51,b87,b93]) rfl
