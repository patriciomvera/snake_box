import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 139104933028021)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 44535523156041) (leaf 58384737)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 4276485) (leaf 1109252612881106658073752371264)) (leaf 4342049)) (.fork (leaf 4235779) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123708011454623)) (leaf 123705863938193)) (.fork (.fork (leaf 141304358985951) (leaf 62129454243913)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 87421577420827)) (leaf 56628003282983)) (.fork (leaf 458543538941) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 432904823479)) (leaf 4309361)) (.fork (.fork (leaf 58384665) (leaf 4268551)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 85216110796819)) (leaf 110512261111943)) (.fork (leaf 130303739076653) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4522393)) (leaf 35736342749201)) (.fork (.fork (leaf 117111747322053) (leaf 16079760531812474907)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 985462537371051437238592258062)) (leaf 112713566560333)) (.fork (leaf 4325725) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 1247918824308831417896466317432)) (leaf 114912858284177)) (.fork (.fork (leaf 57465681) (leaf 53332287234073)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 4424189) (leaf 4588003)) (leaf 4260161)) (.fork (leaf 136904298930329) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 95118829920301)) (leaf 128104447402121)) (.fork (.fork (leaf 4440475) (leaf 4309321)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 61028197326863) (leaf 767577834835439091427274276902)) (leaf 4456953)) (.fork (leaf 4424129) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1143923699357457876775989264462)) (leaf 4301323)) (.fork (.fork (leaf 4358513) (leaf 18144022454287)) (leaf 54335955))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1084509830141125496230477217846)) (leaf 62128917192777)) (.fork (leaf 18143888236565) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506789388489)) (leaf 443509318355)) (.fork (.fork (leaf 141304358969569) (leaf 4489665)) (leaf 53746059))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4571571)) (leaf 140204444672231)) (.fork (leaf 1059748007188411278803332268172) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 17044242358287)) (leaf 86322065793051)) (.fork (.fork (leaf 31339772813353) (leaf 4440501)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 58384753)) (leaf 955748349207967563039883952259)) (.fork (leaf 128106594902153) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4292929)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 4489631)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 4587983) (leaf 4440571)) (leaf 56892171)) (.fork (leaf 99517816021045) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 26941189365801)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 453979579121) (leaf 53762445)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4563499) (leaf 76424849481731)) (leaf 138004616012003)) (.fork (leaf 121509793800269) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53331750363153)) (leaf 70926620958785)) (.fork (.fork (leaf 53330676293663) (leaf 30239724199943)) (leaf 4522493))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 136904835915945)) (leaf 70926889394241)) (.fork (leaf 136905372803273) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 124808731320451)) (leaf 55401045)) (.fork (.fork (leaf 120407060602907) (leaf 4366867)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 42817151055) (leaf 911196409186092210183895384112)) (leaf 130304007577645)) (.fork (leaf 4325697) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4260151)) (leaf 44535388905541)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 4407695)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 141304224686305)) (leaf 61029942616163)) (.fork (leaf 130) (leaf 4440469))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 455858856691)) (leaf 4456887)) (.fork (.fork (leaf 4473321) (leaf 125909316690019)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 123705863954585)) (leaf 55958169)) (.fork (leaf 62127843385361) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 57809787)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 45636067449) (leaf 4473257)) (leaf 4473289))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 1109271653573455062323789299776)) (leaf 25839664226311)) (.fork (leaf 35737953558581) (leaf 4456855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 51132995575837)) (leaf 69826572574767)) (.fork (.fork (leaf 66527500754985) (leaf 48934106112023)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 451026428647)) (leaf 106114751766673)) (.fork (leaf 53823291506) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4424137)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 713101823203226734181224775704)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 56367819) (leaf 4538849)) (leaf 99513654485013)) (.fork (leaf 112711552868493) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 467671458581)) (leaf 35737416605737)) (.fork (.fork (leaf 51407077454) (leaf 643)) (leaf 57269049))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 35738356146207)) (leaf 822024830477183337389646970892)) (.fork (leaf 118208171548823) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1188499817268455151218130681952)) (leaf 4309253)) (.fork (.fork (leaf 55269957) (leaf 871577492225609516479219892256)) (leaf 54172095))) (.fork (.fork (.fork (leaf 58384741) (leaf 4366867)) (leaf 4424093)) (.fork (leaf 4432411) (leaf 12645390409731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4243797)) (leaf 4227373)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 812149115899509319876720754696)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 40266702889)) (leaf 114912724066449)) (.fork (leaf 120406926319643) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48930482233367)) (leaf 140204578857083)) (.fork (.fork (leaf 127008828317795) (leaf 4260113)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 130306155323469)) (leaf 841863303177095435342177665044)) (.fork (leaf 55073325) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4465183)) (leaf 54494462076)) (.fork (.fork (leaf 62125695672361) (leaf 464584073995)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 55450203) (leaf 970595771292620742025836265480)) (leaf 70927023743073)) (.fork (leaf 124801482776611) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 67623924949019)) (leaf 4555181)) (.fork (.fork (leaf 128107132035271) (leaf 55089711)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 34636696870927)) (leaf 4473301)) (.fork (leaf 131407143526567) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 54893079)) (leaf 80814775779332)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 53025075)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 139105067032699)) (leaf 120407194820635)) (.fork (leaf 4588017) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 132506252353741)) (leaf 132505178546321)) (.fork (.fork (leaf 57662313) (leaf 89619258433539)) (leaf 4325717))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4555237)) (leaf 129207851311203)) (.fork (leaf 59928820162629) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 1208304440340565946931072008296)) (leaf 4407759)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 57629541)) (leaf 4506089))) (.fork (.fork (.fork (leaf 58384681) (leaf 127007486189767)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4227417) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 747768376060085867642511212558)) (leaf 16408510665058967587)) (.fork (.fork (leaf 4571549) (leaf 138003542139035)) (leaf 55777923))) (.fork (.fork (.fork (leaf 49796268086) (leaf 85221748859011)) (leaf 56138415)) (.fork (leaf 123710025212113) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 134702322327605)) (leaf 139103053652125)) (.fork (.fork (leaf 4489697) (leaf 443777786579)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 53598585) (leaf 66526963769429)) (leaf 131407277777123)) (.fork (leaf 123709085556881) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 53332555735117)) (leaf 134702322458677)) (.fork (.fork (leaf 4555179) (leaf 7129)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 461630923525)) (leaf 599)) (.fork (leaf 55530505150469) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 42686259806) (leaf 4571559)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 107212249784323)) (leaf 67624193450011)) (.fork (leaf 85214097530891) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 78624276406403)) (leaf 35737953542169)) (.fork (leaf 44535523123217) (leaf 47245819920))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 55040553)) (leaf 123710025162911)) (.fork (leaf 68727329169461) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 472235418401)) (leaf 80823433846787)) (.fork (.fork (leaf 4424109) (leaf 138005018534011)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 133605898084451)) (leaf 4530727)) (.fork (leaf 127007083520135) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 123709622395033)) (leaf 4407731)) (.fork (.fork (leaf 4473239) (leaf 110512261243017)) (leaf 4489627))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 127008827564131)) (leaf 103915996995637)) (.fork (leaf 655) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 112706183602245)) (leaf 66526426767385)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 66528037642313)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 56154801)) (leaf 53330676293649)) (.fork (leaf 1158785629363652716749034520660) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 140200686117023)) (leaf 4522397)) (.fork (.fork (leaf 50601672770) (leaf 458677773053)) (leaf 4342113))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 53331750395921)) (leaf 112707257376845)) (.fork (leaf 138003407855771) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 226)) (leaf 72019286728707)) (.fork (.fork (leaf 123709622493337) (leaf 62125695688749)) (leaf 58384669))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 55237185)) (leaf 448073278175)) (.fork (leaf 4456905) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1158785629216065251710269030484)) (leaf 98)) (.fork (.fork (leaf 99515801968661) (leaf 87421711769627)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 53221707)) (leaf 250)) (.fork (leaf 46734143692805) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 475188568873)) (leaf 61026049777679)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 140203907735783)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 66524279136309)) (leaf 4399639)) (.fork (leaf 4538777) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 101717107974297)) (leaf 58006419)) (.fork (.fork (leaf 4407767) (leaf 4407779)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 141303956119769)) (leaf 74225826193411)) (.fork (leaf 66527500755017) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4407707)) (leaf 4309265)) (.fork (.fork (leaf 53565813) (leaf 121510330736797)) (leaf 1104319288916514748262704857150))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 4407723)) (leaf 136904835801289)) (.fork (leaf 123709890896077) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 54712833)) (leaf 129208120270947)) (.fork (.fork (leaf 136905641205941) (leaf 141303419248833)) (leaf 172))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 114912724066501)) (leaf 1109271653573455062324326301760)) (.fork (leaf 101716972740661) (leaf 1104319288916514748262167855166))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 85218258280459)) (leaf 124801482793059)) (.fork (.fork (leaf 4571573) (leaf 138005287166179)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 4260137) (leaf 1257824460501553204927940493436)) (leaf 673482905652376172523805573128)) (.fork (leaf 1228113899115946189564484649072) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 478275953455)) (leaf 128106595147973)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 103916265447477)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4571585) (leaf 70925010313249)) (leaf 67627280851043)) (.fork (leaf 665) (leaf 4456937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 50467438656)) (leaf 4522421)) (.fork (.fork (leaf 7194383321030331514884) (leaf 141302345474265)) (leaf 55433817))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 57072417)) (leaf 1158785629363639204299945443412)) (.fork (leaf 448207512287) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 92919001391241)) (leaf 98416693764227)) (.fork (.fork (leaf 58384725) (leaf 732911281978543932467369508872)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 16084304263614980227)) (leaf 4571537)) (.fork (leaf 140204713140347) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1084492905179650891422031331382)) (leaf 4505993)) (.fork (.fork (leaf 461496689413) (leaf 137997098901595)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 67626072694811)) (leaf 101717107974313)) (.fork (leaf 140204578824383) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 762606125262424593148619816980)) (leaf 1084509830362490931464203714614)) (.fork (leaf 443643552467) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 133606435217507)) (leaf 5218380)) (.fork (leaf 437603017411) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 99513654517813)) (leaf 4391241)) (.fork (.fork (leaf 55614063) (leaf 65427854876743)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4473337)) (leaf 4456961)) (.fork (leaf 641) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 56695539)) (leaf 4587977)) (.fork (.fork (leaf 4571529) (leaf 66528305913909)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 123709085556937)) (leaf 52231030431771)) (.fork (leaf 4211023) (leaf 16512158879041937563))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 48933972287513)) (leaf 68726792233005)) (.fork (.fork (leaf 4473317) (leaf 140202699514015)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 140204444672215)) (leaf 141304224555201)) (.fork (leaf 110511187435657) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 123709085573325)) (leaf 4358447)) (.fork (.fork (leaf 4972718) (leaf 33538661785629)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 4571561) (leaf 70927023808609)) (leaf 53332287332425)) (.fork (leaf 70926889525345) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4473299)) (leaf 4210967)) (.fork (.fork (leaf 16480603444543774819) (leaf 1010224360840251973481320742936)) (leaf 4309293))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 52642485)) (leaf 58384685)) (.fork (leaf 29138736029701) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 100615985504407)) (leaf 124808194449539)) (.fork (.fork (leaf 54909465) (leaf 1105924)) (leaf 53002939))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 105014032031887)) (leaf 95115071070253)) (.fork (leaf 4424105) (leaf 51272843340))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 118210990497927)) (leaf 457066963705)) (.fork (.fork (leaf 16516610251866202171) (leaf 47380054034)) (leaf 55827081))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1138976170440675999679115264076)) (leaf 15971660945005240323)) (.fork (leaf 132505178595533) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 441898509007)) (leaf 4587989)) (.fork (.fork (leaf 15940171481205268579) (leaf 841863304062557166928214392852)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 57056031) (leaf 4522395)) (leaf 118209782210711)) (.fork (leaf 455456154355) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 137997233119339)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 4260209)) (leaf 4522465))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 688339999733990172990103502854)) (leaf 4407743)) (.fork (leaf 57613155) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 58384687)) (leaf 48934106603603)) (.fork (.fork (leaf 99509896388629) (leaf 62129856897071)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 42334217674757)) (leaf 55056939)) (.fork (leaf 56908557) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 460154348287)) (leaf 99517413531813)) (.fork (.fork (leaf 53205321) (leaf 99509896421429)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 55630449)) (leaf 114912858317001)) (.fork (leaf 123709622509721) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 85214097530899)) (leaf 4260193)) (.fork (.fork (leaf 4374789) (leaf 112705378295877)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4538769) (leaf 139104664461493)) (leaf 671)) (.fork (leaf 473846227747) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(endC h 22 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 123709890863261)) (leaf 35736342732817)) (.fork (.fork (leaf 123709085573265) (leaf 124806046703747)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1163730740281207899548793618518)) (leaf 629)) (.fork (leaf 58384693) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 141303956250849)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 95115071037453) (leaf 70926889590881)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 48453926946) (leaf 140200686117047)) (leaf 91819355463811)) (.fork (leaf 4506001) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4391285)) (leaf 66528440279095)) (.fork (.fork (leaf 58203051) (leaf 72020360585219)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 61029808201775)) (leaf 111610833232003)) (.fork (leaf 16079734143533146123) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 88521223397525)) (leaf 114912455172233)) (.fork (leaf 124805644050563) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 44964896879) (leaf 1247920940039705221737177874552)) (leaf 53582199)) (.fork (leaf 1228113899115955198964373258352) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 123708011454621)) (leaf 123709622493385)) (.fork (.fork (leaf 4424097) (leaf 72018481422339)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 881482221023039860632889884708)) (leaf 1138976170883411369896697167948)) (.fork (leaf 4489725) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 132504104607917)) (leaf 57645927)) (.fork (.fork (leaf 4276505) (leaf 633)) (leaf 4538755))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 14844950634499)) (leaf 134705544077493)) (.fork (leaf 136901614297269) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 911196409186092210184164016176)) (leaf 122606352326811)) (.fork (.fork (leaf 72022507954179) (leaf 693292363247137775041065943048)) (leaf 4391281))) (.fork (.fork (.fork (leaf 470893077275) (leaf 136904835670185)) (leaf 436126442177)) (.fork (leaf 4588027) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 673482904471784551806394269704)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 61029808365639) (leaf 136904835899561)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 445120127705)) (leaf 911196409186092209084383756336)) (.fork (leaf 593) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 58384719)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 67626206978075) (leaf 141304358904033)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4538837) (leaf 85222151577731)) (leaf 4588001)) (.fork (leaf 4432411) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4555259)) (leaf 58384717)) (.fork (.fork (leaf 464852542219) (leaf 132507057823917)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 92919001325703)) (leaf 1049843277800734667185996464168)) (.fork (leaf 48856629288) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136905775440055)) (leaf 141304358985975)) (.fork (.fork (leaf 21441483431939) (leaf 4506057)) (leaf 4506063))) (.fork (.fork (.fork (leaf 51809779796) (leaf 5218508)) (leaf 58383297)) (.fork (leaf 4260169) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 55974555)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 35737416622125) (leaf 49259331630)) (leaf 4424141))) (.fork (.fork (.fork (leaf 40132468775) (leaf 577)) (leaf 473980461859)) (.fork (leaf 4424149) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 140203907735759)) (leaf 56531679)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 5021876)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 54139323) (leaf 26)) (leaf 4325661)) (.fork (leaf 439213826761) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 127008962797667)) (leaf 46732801122309)) (.fork (.fork (leaf 4587981) (leaf 57432909)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4358445)) (leaf 30238650343447)) (.fork (leaf 583) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 70926084087873)) (leaf 139100905971885)) (.fork (.fork (leaf 42334217707533) (leaf 4440525)) (leaf 4260225))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489645)) (leaf 4473241)) (.fork (leaf 68727597867061) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 127004935774343)) (leaf 85216110796811)) (.fork (.fork (leaf 112713566101581) (leaf 473711993635)) (leaf 4235779))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571575)) (leaf 85218258313243)) (.fork (leaf 101716973658265) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 65428391780451)) (leaf 24740152582149)) (.fork (.fork (leaf 56548065) (leaf 46173003905)) (leaf 4506085))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4440477)) (leaf 4522491)) (.fork (leaf 129207986053219) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440541)) (leaf 134705812644067)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 54499815)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4571523) (leaf 62126769446957)) (leaf 4555235)) (.fork (leaf 4555177) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 43433863553039)) (leaf 645)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 132506252353737)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 435992208065) (leaf 97318390276241)) (leaf 4210959)) (.fork (leaf 58399683) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 39058595863)) (leaf 62129454227497)) (.fork (leaf 113809185431687) (leaf 56711925))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 46734412161093)) (leaf 1084509830362490931463398277174)) (.fork (leaf 970605443289509498214958530568) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 38521659407)) (leaf 16516663028425121947)) (.fork (.fork (leaf 135805190037703) (leaf 125908377215173)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 137996964552763)) (leaf 53332555767885)) (.fork (leaf 1005271995260933923337441165334) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 16476112489837125755)) (leaf 4497955)) (.fork (.fork (leaf 647) (leaf 112713163448397)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4227369)) (leaf 4596271)) (.fork (leaf 53959077) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4342021)) (leaf 4538839)) (.fork (.fork (leaf 47834058006599) (leaf 66524279119897)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 62127843434573)) (leaf 122608365592731)) (.fork (leaf 631) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 54368727)) (leaf 66526426865737)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 657)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 122) (leaf 140204578889967)) (leaf 4227333)) (.fork (leaf 747768374289135386171611070478) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 140204578791547)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1208304440598833875863278780520)) (leaf 4407803))) (.fork (.fork (.fork (leaf 455724622579) (leaf 109411541508227)) (leaf 4407719)) (.fork (leaf 464449839883) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 56629748359175)) (leaf 4440531)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 140200551833759)) (leaf 4473223))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 67627817787491)) (leaf 139105067163771)) (.fork (leaf 4497955) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 693292364427837482149534138376)) (leaf 136905372803303)) (.fork (.fork (leaf 123709622509781) (leaf 29139004465157)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 438945358537)) (leaf 85214231765019)) (.fork (leaf 1188499817268455153417153937504) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 95118293082253)) (leaf 4440573)) (.fork (.fork (leaf 68727060930605) (leaf 140204577906811)) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 70926084202601)) (leaf 57731273269289)) (.fork (leaf 100615985488007) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 132506252353681)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 35736342732825)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4522401) (leaf 119311441764563)) (leaf 45631544647683)) (.fork (leaf 88521223381137) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 137997233135739)) (leaf 137997233119347)) (.fork (.fork (leaf 575) (leaf 1129071441495734758279226654792)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 454113813233)) (leaf 990414901474535384244131266576)) (.fork (leaf 1223161534422098876556561989742) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 119307817394313)) (leaf 53331750395977)) (.fork (.fork (leaf 92918464454791) (leaf 53332555702301)) (leaf 56351433))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 53286355050)) (leaf 445254361817)) (.fork (leaf 141303956250817) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70927023743041)) (leaf 56171187)) (.fork (.fork (leaf 57105189) (leaf 109410601984131)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4506083) (leaf 30239724216359)) (leaf 136901614280857)) (.fork (leaf 141302345244833) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4972590)) (leaf 434515632827)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 140204310323383)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 4325665) (leaf 4260143)) (leaf 87421443301511)) (.fork (leaf 137997098901619) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1025081454921766890906921844766)) (leaf 139103322218701)) (.fork (.fork (leaf 140204578660475) (leaf 53332287348761)) (leaf 4456919))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 673482905652448238364382052364)) (leaf 123709890928845)) (.fork (leaf 4473315) (leaf 1178595087880760525202285363292))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1138976170883411369896697168012)) (leaf 4506061)) (.fork (.fork (leaf 44535388905489) (leaf 58384705)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 57285435) (leaf 4243741)) (leaf 4456927)) (.fork (leaf 70926621089897) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 70926084202577)) (leaf 140202833862815)) (.fork (leaf 136905775308983) (leaf 4358465))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 137996964618331)) (leaf 970605442699177659059233914888)) (.fork (leaf 4342093) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4440499)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4440533) (leaf 97318389293101)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 990405230067978467210733617168)) (leaf 123705863954577)) (.fork (leaf 66527500738601) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4407683)) (leaf 99509627953173)) (.fork (.fork (leaf 457201197817) (leaf 437468783299)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4456857) (leaf 46574649350)) (leaf 861672762837928402911926845468)) (.fork (leaf 67623924883483) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4538781)) (leaf 141304358772929)) (.fork (.fork (leaf 4292909) (leaf 43433863536647)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 45099130993)) (leaf 67627683438675)) (.fork (leaf 52212482138) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 124801482776643)) (leaf 57088803)) (.fork (.fork (leaf 99516339658901) (leaf 106115288703129)) (leaf 681))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58219437)) (leaf 4456943)) (.fork (leaf 91818818592899) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4506027)) (leaf 138004481663099)) (.fork (.fork (leaf 107211712913411) (leaf 86322064891931)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 134702859460661)) (leaf 4276521)) (.fork (leaf 4342091) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4391293)) (leaf 4489643)) (.fork (.fork (leaf 48051224604) (leaf 56515293)) (leaf 5021748))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53328528744465)) (leaf 1054795642494563965795006758954)) (.fork (leaf 133605897822307) (leaf 72020360470531))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4571565)) (leaf 62129453998121)) (.fork (.fork (leaf 141304224751841) (leaf 120406926254107)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4588005) (leaf 140202833862863)) (leaf 140204578889919)) (.fork (leaf 53331750035473) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 43891023967)) (leaf 107211175518211)) (.fork (.fork (leaf 85218258542619) (leaf 4456849)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4563499)) (leaf 4440493)) (.fork (leaf 52883652708) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 47782756376)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 4227361) (leaf 4505991)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 841863304062557166928214507588)) (leaf 16480616639220310139)) (.fork (leaf 69827109511271) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4309289)) (leaf 54876693)) (.fork (.fork (leaf 106113677861009) (leaf 99517815234611)) (leaf 4571563))) (.fork (.fork (.fork (leaf 476933612333) (leaf 43435608825863)) (leaf 42336097181701)) (.fork (leaf 83022322917507) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 16404006515675783203)) (leaf 5014110)) (.fork (.fork (leaf 623) (leaf 123705863938201)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4522453)) (leaf 124802288115811)) (.fork (leaf 4407711) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140204578824415)) (leaf 67627146567723)) (.fork (.fork (leaf 112707257344069) (leaf 585)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4391269) (leaf 649)) (leaf 132506789159081)) (.fork (leaf 35738356211759) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 116008879808643)) (leaf 615)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 113810124972175)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4243717)) (leaf 51944013910)) (.fork (leaf 4358441) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 53385567)) (leaf 55253571)) (.fork (.fork (leaf 44) (leaf 931005867666333557036501762104)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424089)) (leaf 103915996749877)) (.fork (leaf 4555201) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 836910939368709853920291733522)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 119311307448473)) (leaf 653)) (.fork (leaf 70927023611969) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 4473305)) (leaf 639)) (.fork (leaf 1143928535577249675705230868558) (leaf 4555199))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 990414902064898750246649167888)) (leaf 31339772813337)) (.fork (leaf 121509793341517) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4505987)) (leaf 132507057627309)) (.fork (.fork (leaf 17043571204103) (leaf 117110136348821)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 673) (leaf 1049828770395719859609753681960)) (leaf 136904298930377)) (.fork (leaf 31339638497305) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 29139004497941)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 53795217) (leaf 1228113899115955198962762645616)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 54352341) (leaf 72019286745091)) (leaf 4571547)) (.fork (leaf 473577759523) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 141304358969585)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4473237) (leaf 4456841)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4227393) (leaf 57990033)) (leaf 4358529)) (.fork (leaf 437334549187) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 931005867666333557035696324664)) (leaf 123710025179351)) (.fork (.fork (leaf 53008689) (leaf 53975463)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 15971647750865510403)) (leaf 4210991)) (.fork (leaf 85214231748619) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(monoC true 7 5 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 688339999733882083300511727622)) (leaf 56631493189671)) (.fork (.fork (leaf 130307497500845) (leaf 106115557138605)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 35736342749209)) (leaf 72022507970563)) (.fork (leaf 4522431) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 42280214599)) (leaf 57731273482279)) (.fork (.fork (leaf 137997233119323) (leaf 1188490447982663666200514658400)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 21442020302851)) (leaf 4596271)) (.fork (leaf 58384761) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 53689057392)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4374849)) (leaf 4555191))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4489713)) (leaf 136905372803301)) (.fork (leaf 931005867408065628105368862776) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 30239321546759)) (leaf 69827243532351)) (.fork (.fork (leaf 56187573) (leaf 4555257)) (leaf 4440451))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 56875785)) (leaf 455590388467)) (.fork (leaf 635) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4211027)) (leaf 54532587)) (.fork (.fork (leaf 88521357598865) (leaf 88521357615247)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4506029) (leaf 124807791796355)) (leaf 46843117578)) (.fork (leaf 132503030833297) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 72019286777859)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4530727) (leaf 16408563441617887363)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 625)) (leaf 137996964552795)) (.fork (leaf 30238247673863) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 54155709)) (leaf 58186665)) (.fork (.fork (leaf 53330676293661) (leaf 4465183)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4489723) (leaf 43431850270727)) (leaf 931005867666333555936184696888)) (.fork (leaf 76425118900227) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084238292916330507)) (leaf 87420906365063)) (.fork (.fork (leaf 66526426865689) (leaf 56924943)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 55220799) (leaf 123708011454617)) (leaf 53331750412365)) (.fork (leaf 72022508199939) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4407687)) (leaf 114912724033613)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 58039191)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4506097) (leaf 70926621089889)) (leaf 4210999)) (.fork (leaf 72020360519683) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 138004750229731)) (leaf 52822711)) (.fork (.fork (leaf 4522451) (leaf 85218258296859)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 2163392811492445440261135065858036871672676356)) (leaf 18144022437905)) (.fork (leaf 101716973494325) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4555249)) (leaf 138005018599603)) (.fork (.fork (leaf 4334095) (leaf 1158785629363652716749034913876)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4211019)) (leaf 53942691)) (.fork (leaf 132506789388457) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 466060649233)) (leaf 439079592649)) (.fork (leaf 58022805) (leaf 54729219))) (.fork (.fork (.fork (leaf 442301211343) (leaf 1049843277800703140339202981928)) (leaf 4456945)) (.fork (leaf 57449295) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x346e3448b33054d346657d8b03155a33d44c38063125a210468bc43b0a3d34563448d0d186a2a1c28f825d0109344e5098d0e9a231a9c687c7db08ad34366868b33167a0a9c6168a6c9a1b1a246158c33054e2cd45364d0b99963344684c46917921fba683cbcb17a634162348cc90fdd340e6818c9b1996256c5e684689a070c245d08bcb12b633342344d0197360c2464d8b9912b533fe51f8cfd938e33ee55c837299f3129442b882499ef129426c882499eb1cdc30c4cf38e7e1692678c3750b4933be46b85a499db159c2d24ceb83321692674c9cb0b49339e33485a499cb0a042d24ce38fd21692670c4630b49337e01f85a499bb1c3c2d24cdb848a169266cc5a5084e072a66bc5a5140a072a66ac5a50576072a669c5a51056072a668c5a50952072a667c5a51232072a666c5a50b56072a665c5a5039e072a664c5a5076a072a663c5a508fe2092662c5a5017a2092661c5a514aa2092660c5a50dca209265fc6110d2932f611786949977103c34a4cb980b61a5265bcaa30d2932d6412872d0b4932ce41288bf0b4932c641285510b4932be1058824995b0fa44124cab8e2e2092654c5391049329e2598824994b1dcc4124ca3904a0e9c2524ca1904a24142524c9f904a16642524c9d904a07042524c9b904a27d42524c99904a1a342524c97904a0aa42524c95904a12542524c93904a034c2524c91904a29c42524c8f904a1bf42524c8d904a0ccc2524c8b904a224c2524c898b4a07940704c878b4a0f140704c858b4a005c0704c838b4a2b640704c81904a20c41d84c7f904a12b41d84c7d904a039c1d84c7b904a247c1d84c79945e1a5263bc31f0d2931d6441869498e7142434a4c71828a1a52637c9730d2931b6302869498d70f8434a4c698d2a00f415b4c678d2a0d0415b4c658d2a228415b4c638d2a14c415b4c618d2a057415b4c5f8d2a18a415b4c5d8762029c4124c5b876228f44124c5987621b344124c5787620bf44124c558a960382629c17901c131464d680e0989f191c0704c4d8f8a0382625c44301c1312604580e0988f287c0704c458d620382621c01b01c131063b480e0987f23f40704c3d891e038261dc0e114ce244a61cc0e10652244a61bc0e10a32244a61ac0e11302244a619c0e10c26244a618c0e10462244a617c0e10822244a616c0e100ba244a615c0e1154a244a614c0e1106e0ec2613c0e1096a0ec2612c0e101d60ec2611c0e112460ec2610c7550d29307e1c48694983b23ac34a4c1b876215f40704c19876206ac0704c17876227640704c15876219cc0704c1381e60ec2608c92b0761303e2de83b0981b079c1d84c0b878e0ec2604c0190761301e56d83b0980b1d9c1d84c03872e0ec2600c8f907612ffe1d8814b00012ff61d8897900012fee1d8860b00012fe61d8822700012fde1d8878700012fd61d8840500012fce1d8805500012fc61d88a9900012fbe1d8872700012fb61d8835f00012fae27781ca97d304940e54be78e26072a5f2c1cb15d616925f1c1cb0ef216925f0c1cb121616925efc1cb0b3e16925eec1cb038a16925edc1cb13f616925ecc1cb0d2216925ebc1cb055e16925eac1cb103a16925e9c1cb093616925e8c1cb01b616925e7c1cb14ea16925e6c1cb0e0a16925e5c1cb067616925e4c1cb113616925e3c1cb0a8e12925e2c1cb135612925e1c44d056d2f0604b82b6977f1af415b4bbd85d60ada5ddc4a509ae072a5dcc4a50216072a5dbc4a50baa072a5dac42f09492ece50684a497631a7c2524baf858612925d6c83309492eae25784a4975303a42524ba78b6212925d2c4a5130a20925d1c4a50c2e20925d0c4a50e6a20925cfc4a506d220925cec4a5118e20925cdc4a50aae20925ccc4a5031a20925cbc4a508aa20925cac1cb028e244a5c9c1cb12ea244a5c8c1cb0c0e244a5c7c1cb0446244a5c6c4a50d1600025c5cacd056d2e26489838703952e1e48988e903952e16489857903952e0e48981a903952e060c082b696ff26cc15b4b7d8c9e0ada5bdc269056d2de63e682b696ef112415b4b75944a0ada5b9c6b9056d2dc617182b696df214415b4b6d856e01d434a4b6b856e281c34a4b698d360ada5b3c2b7057a1a525b2c2b70b5a1a525b1c2b703a21a525b0c2b701ae1a525afc479056d2d762c6891296b727a44894b599022244a5abca6112252d56394891296a70d844894b51922602540704b4f9226289c0704b4d92260b9c0704b4b922621540704b499226134c0704b47922604240704b45922625040704b439226174c0704b41922607d40704b3f92260f3c0704b3d9226009c0704b3b92262afc0704b3992261d140704b3792260de40704b35922623740704b33922615ac0704b319226146c0004b2f9226260c0004b2d82d60ada595c99d056d2ca612982b6964f1ed415b4b2588660ada591c0010d46244a590c17d00012c7e4d78000963b192c0004b1b84c6000258cc7c900012c5e00084e707612c56000811d07612c4e000895107612c4600085e507612c3e00083df07612c36000803b07612c2e0008a7d07612c26000870d07612c1e000833f07612c16000889f07612c0e000852f07612c06000815b07612bfe000898f07612bf6000862707612bee000824307612be600087a707612bde000842507612bd6000807307612bce0008a030761) (ReplayFast.packedGroup 6 0x17f452887fb0eae3432740c703038539fe1668e7d92c6343a73dcbf317f234d273cce6b10c139de4f381dc9ceb368c0564e65983e141c19c8e731cca0aaa739cc1f197e12ec19c887a9ce30eac5784e6f90d2294a736c1eb1266297c3cd85589cd71dd4734c3c908b1399e4f383b69ccb294c4348ae69cc7162c2da4e618e0621ea72fc83b1a1d39761928e5b90d2081a72cc20710d2168272bc79b1312297c4f38933076e07ac6e786869cab1bc4729c3ab001d39461de85050011393e57883ab15c139365438a6c9a872ccc59a868914da1d5c6a14e4b94a217f2724c113071634a43fd857f0eae17f42708689037a2cf45f88a6d1a6a340e543825c9ac32fc45fb8d349a3b34746b08825045a12926b0cd610b4a145c0e54d61894a1afc0e54d1d9a3a358425282ed039535862d2888b03953476412860f094935666ac8d1d1c8e120c1108d591ac238e45cc895b191a327466c8347179e38fc6a685910de6104c32d84db0e961fcc0958b9d0589347668e8c9b19b20c245ed83469a3b256c5d08bdf1a3935363248d4c9ac335846698cd90fde2f5c1a34d6192b62f545ef87ef19aa0d1a723ce470eba13945d08bd51ac20bfc1ee8d030612199c6688e409c8f256c64d8ccd19a6391c71c87ef17922f4c7224e478eba139413e866705fe0f746814e4588d20c2467d8e4385fe0f72720ce390fdd35666ac8b9912b535660bd8c8d193a2e74162812b0fe61d2c26d865b082612446ac839c9c7f09f417f83dd09060ffc3018a5912b62b4c6668e3d89ca199c2344e3b841a02bc47189450fb22a9c53485910c92355c263839d0922104c32d84db0e961fcc0958b9d058938e655c873c99f733ec0cb4cfd99fa02a2697c8ed1a5d34a605b8d289a5b25ac6964e378e6e26fa687c2791a1d38d60508a329c671b1c1784e31821e251a717c5dd03f938b61ea80309c572b2c3a84e29870a239a713c577034d38964eb86709c470a2c3fb4e2188e602ca70fca490db5387618688769c3713dc0984e1987de012270bca830e3538561a588ae9c2714f40b64e11933e18da707c2570f71383621b80809c1703bc4944e098b72078a703c3c30025381656b87609c070e4c4794e0193c61a026ffc29b1015344e2c18d129bfb06bc6894dfb93ba344a6fcc6791a2537de14a8d129beb20046894df39a26114c34a4df19a26027c34a4c7998f2344a6f7c5db1a2537b60fc8d129bd70f4c6894de9805a344a6f3cac71a2537963a68d129bc70e0c6894de191ca344a6efc5751a2537760d18d129bb70b2c6894d119a2620e46884dd99a2612e46884dd79a2603b46884dd59a26249c6884dd39a2616dc6884dd19a2607846884dcf9a260efc6884dcd9a2600446884dcb9a262b546884dc99a261d7c6884dc79a260e446884dc59a2616146884dc39a261f9434a4dc19a26117434a4dbf8e6e01fa6deca0f1a2536ee3508d129b730b1c6894db78e6e25a26dac7370bf536ce39b83f29b631cdc28883b09b5f0fe46884dad951a34426d5c7231a2136a61a98d109b4f344401982b697172e2c6884da59a221d4c15b4da3949634426d0c6dd1a21367e1878d109b3b21e46884d9b89f234426ccc1331a21365e4b28d109b2b17dc6884d93842234426c8c3f11a21363e68987631a21363668983951a21362e47a8d109b1334442c48d129b0f344414e8d129b0b34444068d129b07344c2438d109b0334440638d129aff344452e8d129afb34443758d129af7344454b8d129af3344414882b69aef34443fe82b696bf2d7c6884d759a220a946894d73892634426b8c0cf1a2135be5358d109adb1bd46884d6b865a34426b4c88f1a21359e39b81ee9acb1b642b885d90fb209d44a2816311c625dc236807a9ac721c45ce82c49ac333ec55c827d0e7a065c5e68bd51a09357e0078d5d8756154a67fccff19f62ae401c85e305fe0c2413e81970e7a341a6adcc9d1ab61bcc2c88d571942180c2418d5d19f62ae467f8ca1192209f40cb8d470e7a0d1c683849106120e742f18299028605ec6ac4d5d85fe0f745cd83089ab72e644ad4d598d66352a6abcc910c9235326aac28b0fee31f4640893c9aa733ec55c819705fe0f7424186031a9e16444468a6913de0d1c6a88cd50f061fbc52c873d15a6199c2724d5199261f1c07f8d4a9a9f19246498d4d9092352e5cb83e69a932bec5818b09161a1e5a6a3ccfb15722f5c5e7827d032e1cf46824d459a6a1d5c12e8d4394a235062fe8a869a7f33d44968aad16962d1c0318419130e147c536884107ea269421d4d3d8cea00d46984d3b9a520e2c05b87fb0eae17f43448a87186a34e612e8d349a6f278c34082aa9a6b286469a8af315ea261c28f8085097d34d667a892d01ea2104042898715fa147a68accfb157209f40cb873d1a1534ce6978d291a6615fc52885fd11da02dc6868a8704ba021468a851f166630bc1534d158dc215fc52885fd016e23b468a4d339a5234bc476857f016e2cdc59f8d31854e30ac3444d2f8dc234a610a8d2d916e097450c8d2b1a5a2bd457e8d289a5b34b416787bf116e0d3c12e8a6d010a2fd428f4d2d81ea12fc4968cf515e6261c5f68bef0a3e29b4356834f0f7d34ae57b8aff1a532ab4693ccf5130e3496420892c9a470bfc1ee84829a4308dc41a4d1f95f62c0c5878797037934761848cd7068d)) (q (ReplayFast.packedGroup 6 0x2da4764852d155a35dc5c18b89164a2da43d280711d12381c7628aad164a380413b85c50bea0b346874ec58f5a381c5928e011aee09dc4e28399008a359c4ef8d6b102d3a262968aad1aee2e0c5c48b2516d23a242968aad1aee2e0c5c48b2516d2037c3d280711d8a2ab45928e011c3a3aec0ab806b12c60924687883b10e6062a75dce1d164a380403d818b1d7631d47088c79164a35dc7458597102e359c6f38d751ae6058c6898ec10b2e38741f28eb91452092435a87a300893b06056835b02921a1c76083449d7717d43d68d0f06da3aec41d4ec59d8a31d47188b6d155a2c947008d771c2e23847518e991d42122c05c896f0a060d542e282d7152a09dc6b38045134e35cc40b816302e2344c4bb8e5c9d47258c1668d0e9d8b01ec7628b6d1b862e8c0ac80711aee3a64751848b0bd209347618d67074a058c689853500fa36ec716837f0ade205c1d18e7515693a8e63a8e1118f22db40ac80711aee2b8405c896f0a063a2c2cb85c5102e359c6f38d891b061a1c7518e31152a0d54716837f1d2d3a8e71a835b008a02b41f286b51d453b164b182cd1a1d3a264378bbf0bea0b346874ec99d923a245b68bbf0b8a0b5c4378ae3106a2ab46bb8ec5155a31c41bf8b251c0235dc5c28b831d32062c6b388731b063b0c1248d21040e0db471a8a5f0bfe0d52762cec507453a262fa82cd1a1d3b264b182cd1a1d3b1e61d8c83190a322466c8be112b62f645e88b4d17ba335c1848ea5082626e4667846919aa1fbc71c866709ca2b4c52c87830f8e24d43ec8aa7111a23fc4f781ed011a014c060831d071e21944a787e711aa03fc038852d1d6e3afc44e86f91d8e2e245c28dff05e62b8c124897d0e813b1e7638aad1aee32246418b89170632f460f8ec916563a245b48bbf10de31dc3818e8115ce297c5298e9910f53b262fa82cd1a1d3b1e4b182cd1a1d3af62c581cc9d2735dc7058d991cf32ad45d586209c2b382c762c5811b321882761cd751ae6058c68985349cbb3a3472e8a9a9d43385c6e18ba3155a2bc4378824d00fa3a846028c130f113aee43982489d83396c3b64ebf81be01c475f8b7315c53afe37c8ebf1d822dac5f88b89197a307c75d883518f23b0c65e8aad1d122dac5f88e8b102e0a5c7628c1f1c2a18c4124873b05e639e41554ec59d8a31e45c4821d0bfe0c8c52f89150bce169c7494ec59d8a3af45714ec596d63b1470e845b0fc601144378a9506a93b16556859716d63b145ba8ae29d8b385c437870306aa2a541ad8045015a1ad41f286569d8701ec294869d10f61b8c3ff832313ce245427485a71d253b064b182cd1a1d3afe2fa82cd1a1d3af65ba8b6f10de0dfc1d14ebb96e22b8a75cce170b2e18c43e94eb7972e0f9a75ac3ab12dd3ace282813e9d03307c7404eb19b82071a757cbd9169a217c51c866100d2054c24b859d124a1ecc2f780af11c625143ec8aa71aa62e7c0de4d27837a2be45808d269ab32d345a28ead1c760d1c6ac820d015e238c4a287d9154e22344f78be1169a3ab471d834719b2256c5ee8cd706122f44667846917b233543f78e390cce13945698a590f061f1c07f8d4b17c22f745ec8bd1169a2d2459c8c8d191e32444ad83091d4a104c32d84db0e961fcc09582c51a3226941fa81390cea0a9c61883471c76180c71f8eaf0905356661c8a6c9d5b3ab424182210c063562756cbdd17b22f443ae84e51d5a2f845ec8bd11d5e38fa756c309199633447564eaf9c720f743f782ff199233ec2344d3d88ee2d0459c8acf1a793ab623487ef1c72199a755c9250b3a125c0a980690cc20bd46a2cb4516822ce46a24ea997c610aa752c6f30b2224d43e3878314b22b4c2728ea50fde38e471f86670c9211a42638ccf073a12441a34ea792622d9416a4ea599923354234834719f6124417f839d07ba131c24186030c913a8e1d780df00da2ecc04c4e9f9b86324c64883a10eda0c8c52f88870bce36c460a8c1918d53a865ee8c8f06122f84646895b0cc201a40a984970b3a24943d98afb19220b142f780af11c625143ec8aa7111a27bc0f6808d00a60c741c7894f17a237ec23487e7194e344c6fb8dd11b1e370c5ec8b8717062d346bb8ea117c232344ad8bdd191e0c245e88dfb08d233ec17f83dd0906180c32484c7073a329c6898df71ba2363c330806902a6125c2ce89250f662bec64882c50bde02bc47189450fb22a9c6e18b87170635dc5348e3b0922164431a899b082624d425b89b90f8e0ea40b18783103235cc52c889515a6107c27286cf0ab6199c0568563067a362c6ce8da11d3e20d2750c34719aa1fbc71c88d50cce0cf4272886515a602b452c87830f8e24d42c886f30826196c4dc84db02c61d2c6b987f31b1604ac6ce8da10c6a266c41a84b70752206444a841f0ab63a7e1d18c6d0b453a7625b877703b1351669d82a7185630b461786891a8a29b269dcd291a761d5c5368c330d113a6e2d18c0505652d5e0c58b5704ed3a666bb8e1300f2359c6b981629d2f2ad41d14e959a0629b2749cdc3197a307c6354e9197da147a747c5fd0ff60a9a729ce5315e13a3671082c112ee36ec0b04e8b9ad62cac6bb85971acd3a265958d770c761ef403d88170b2e35ac6b34e87876639dc0e14e8593ce1ffa741c3b702a2262268bcdeb121d34ae5828d171a5534361c5871f07ea) (ReplayFast.packedGroup 6 0x359c6c489029d333a643304f919c2e2a6c603860c9f1f2fec5368bf717e234d412e8a870bfa24942ce849702a601a44e18b39022634c277ec4690fde235477e4d31871629443fd87571a6139e67058b5f1cf13e362bf8d2f1a5234c27c5ce0b16be08246d0823a9a83370c34e807c9c8731e470889009a8f2f6c6a38e43061134165fe8bf917e62494755859d037a125c57c8b01160e2c2c0a98cf5130e147c5368069125a1984420885f087626941fa8d3d027135465ff8d491aa20b144f783ed06561b643988571013a176267dcbd917a209f467d8e391a09354e64f8be112b6328c5ee830917b22f445a68d5308d2332466783470fde29a471c85911c7e353a6a1cc3b187230dc618838b1a1a350c4d282a71a561fec6a08a6c9f1301b46c288ce9f0f14141de4f85964e1abc4614e539ca6243a7c1c8b51a2d335e2fa8cd69f03127c6e889fc9eff382c45a831b1eed3de67088da51ef13df63f184c29ef7024465d8e0117f22fcc1d0800906460a7c55883bd027e27dc5478dff102627027bcc92f1b36186a7bbcdc1121e394c69b4e899d1211627bacf671caa34da73bc3b71cee34da779ce21190231ec72e8aaf1de6081a7b9ce09084539f641d8e7c9ee338045b985f103153c4e2968f129edf266c41a4f6d84fa1b3a7b5c19f11a627fa7b4cc790d0e05344804f6798f631f41154f659be612ec65f89549ec70c8c5728ca49ec331e422388c503753d7e0c78a389da3384463c890107b616526b1c3ab12193b561a38ed504660624177802b0cda25746b187f31ab63b42691ccc919a2334c2348d230611386657d8af51c313d7620a8f5b8f860cc275aceb512193cbe1608f4d15363bc44604f3393be384463c8a951e5e3cca7acc4970a493d5e75980089eab138469786889ea735745704f5180521a7454d4f11972e3c42798ce1118f2153425d8f309d473adc5e48e3e99af0b346874f29833e3ca266cccd912b6335c3018ea309053b6e24b8edb07453d067068f409e9f0f240584ea399aa3a8a7a6cdbb12ee1b0a751cea317922f2c7a5c7ef061238e4777c3dd04fa0bfa751ceef1d4539d64bb8e749e172e5c32488491e160f9a6d7cdaf15d93426272845f0cce23546844f4992e222145164f1d97362e5c78e4f478fb204327a2c20d1336094475585ef17e60b127a1c9350b21397e2fa8e5e9e7f31e479f4f41915a21d279fce110c022402792cc7b18fa1e2275bcd0b09060ffc3018a591d6e256c79283089a97324c7238d4a9e7b38845764f3b95a6030279cc58b03a93cde6ab85909e6b196c42e82489dd33ba44ad4f33952a277c2ac4f318ab23cbe74186869e5b02b42348cfb0d9d3cae3db8dda9e530c1402b4f279a9e1642792cad319a63c8e27287ef11aa117a685c56304fa0bfc3ae83dd09ca0c2422f866711aa342a788c4c71c8e19241f38c8d191e3c42790c50318d204f25e3ce21178d345668a801c99ff33fc33e4ed59daa0a8a723ce470d653be62b18ef89e0f3c1c4a74f0b9e16323c78fca5915a60c22785c9351a9a1f1c6468f0a9e3b324464e8ca107ce256c18480ff15a61f1c52c87829e1f3c3c54d4f1b858a3c662f787b29e2f0eac2f44f158a0a000a789cbb717762da2788c30912b60f747744f0f891a3af44ff4f0d8f0613945698a589e171e0c4ad4f0991c611b2772cee50f5d3c1e3f788d50fcd2f1e5e28bc700093c160658f0382a20eca780ce1f18513bfe1d586f09ddf2f4c5d08ccf19aa336423487ef1dde256a77ec7e714b2253c4784d078ac6117c33388d51a0d3bee2728ef988be199c46a8d049ddb0a7c3684e199c321e3a71fce3f0612332c7768eb69a0338fc1848d0119963bb63018eed08d13bde402886e9deb0bd43ab4ea399ae3a8c1844ef390d21e6a765c74b1d953bc614f8a629ddf38e43018eed8cce120c272875c9dd71e0c3e34ee98906180a773cdf312a93b9643485fe9a2f370468b4ee3883a3b861e482e49dbf054c76ec0690cc13b6e0a98ed980d2270a76bca69154d3b5656f8d1585b6391e0bd8e47053233fe01c8cff1a2a0bfa73ac0af11c639d44a24ed38e961fca768c74b08263b3e32d84da9d9b353447f80449d970a1c03d4cfd87ba33f40564e9793ce21fa73ac65b1372136c0b1874b1cba0a1c160807a9d87162c3974e5d94fe34443884ea19032225274cc49702a601a2751cccf19b211a4691c95b19f6348c3014c29985232046438cc503a53b0607f89ee9d17357411c4ebb8fbe035430f8ab29d8b21242c84e478442050c72384829d130f241d04ec9840a31aa763ce3109853afe55689869d6f326c68e895a9d5f058c03d89b908da3a964a288e29ab32d043448d590c6a12dc1d48819112a107c0c78be117ba2f645e88b8917062d345a48b39186230ec6418c85190e32246678cd519ae3364153851f08d21fbc184895b1a5219d43568e391d4a1d5c09c866708260fd4272865b134a2b4c26d8d19087629643a587830f8e24d47578bf317fe39ec12e8a870bfa1fec01a8a391a4d3abe1628eaf006a1fec2fe8d2d150e097431e8d3517e22ab457c8d77037a0bd4330855b00d2054c19a84970b3a24943d9899b0bde02bc14388e3158a251442e87d913722a9c44689ef11fe07b407f808d00a60c74060838f129e21943f388d500e21e940ac852d14f63adc75f8ec7164a))) (q (q (ReplayFast.packedGroup 6 0x383427a4e3b997625b2756c3ab0fe93e364a48b711ef134ee41e8f209d23099c1708d209d7f1dd457383c910d224542f38c6b18322d842d34afd9832169a6a0cc7511c238c465e8ba31bf605fc6a04f9b8d5a0b3c25f8f9b15fa2bd475f4f9b9d223e6a7afc819112a107c7af4f979f2e34ec0ef89f901aa187c55987df09c23e3269dc1df13f2035430f8ab30fbe044c69d81bc987330e47568e3a99f730e467d82ff1e220e742484c399d5630e45a683469f4f30e4755cb9f1d56028c364818f083e225440c83a9096e18d46a581bc9e331cc468fc09d1dab17646abc5711dbf1b647a2cf4508623e5c76f4eab91961e7c37f82ad15d20b240b48eab1aae2f7c76a4eab9aae2e6466c4edf9dbe3d1421881df13f2035430f8ab30fbe13847c64edf808e1ecc76f8b0382722c040de4f45808e1ecc1f68f4496132c243d985ef17fa2c0c1624b0996122fbc7554b0996122fec0de4f459e8a347c57d8aad1d553d1668282c49a171d7468584e49f1b2d0459c8f8c96272c4c78c8f4496272fe458982c49e8b3d145f68eaa9e8b2fdc7a281bc96032c044d283f51f4d2c06580843b160e3d1428f4d3b96023d1469d4d039f4e2c046818a1896032c0457c8cf496032c0457c8ebe99eb349467a4fa796162c245364f4596022be40314b0996022be45838418961b2c34581cafb16062c2420c4b1395f62c0c0314f0b9e16340c5898af51df13c2e5828f9f14d93be65568d349a0b2ffc6824f9f9f3e3be407089b507613be677c891311be038277cc001139e0ec27cfcf9f1df2000433583b09df3244c1be80e09f3f03840c283b09a332dbc7058b5f13b6364c3104b0d96122c347cf8d189a3f2c245868d1e9d6f38b4190888510b1349e71982b09a5739ec12e8bfd17f21c7c54389a51a5629b2699cbf31f3634cc5ff8bf90226138469d8d269e1b36b416f855e9c7338b45154f1d9c221a1a690cbff1a0a1ecc02386d90ae2176404e873118622d341a3832b13de34845cc8f1d09ca38e43338bd108d134865ec87ee9cc331fc63d8e609a9f38846408c7b029237e44524f1197362e647884c3998722d146a78a6c9ca7382c6e08e011ca6241a7c7cbf117ee34d412e8bfb14da2a1c62c8edf1f1e13fc1d18d17102d2f6e5b38b6502b201c46bb8e791b06359a5efcbdf17b62f5c5e78d069a732f847008d1b031609dc2cb8d771a7234846bb8afb15f22e0c5c48d4516d2044c29687df1566187c06a89f903be10c47868d4502261f7c559861f01aa27e40ef8bd917ba35dc5c18b8916d214b475b8bd11df21394785859115f62bdc75587b3008e1b642b885d91e8a29b45fe8c39058a3e9c1a34f0d837a2ffc7868d53058a354455383470fb235644a287b311c634ba6acc9250b3a125c0a980690cc2217c5678bfb186e2d146ac8a6c9a732e0c5c4896316d2343c214899310760c044e4887312fe0fec70c86449a3735dc5548a410f522e0c5c48b689a5f02bc2f74eb99c1a2682690cafb15f22bdc7c68bef17e22fcc53681bd058a13843ef8ab30c3e03544fc81df08620fb436c85710bb23d1604e87310b2e35dc57d8b83170a2e245e88bd917ba2da421487a9048e18b44c9852d06022904230827f13923adc77c897f0a420d8c329810107820fec6ab84e51ace05a47858d831ae60b242c88ae9055a1bfc3cf88cb0146353c1a3832b14d223fc55387d904ea25140b188e3015e3d1441a8d210a8a38d402285bb0b0e152470c8eb907ca2a043e84e499c6a1f42694cd29054d350e70282729c9b2e8c6bb8d851c993b966d2811116e208da6a0c1571a823b941aa4c3b82260e2c23b81391876350c5f88aad15f206f461d8c39186e30c42708e491a5e346a6a1cd431a71353e61b8b411ab23e760ff86889eb73d6c2204d4b97fe35241628d4b02562f3c5eb87f31f3a353c7d78b990fde38e45cd8d009f3b3e743a54f9797e2077c4fc8d4501aa3e5c0894fc798b2315c0fb8ded0b453f167198d891b062ada614ce1f123630a27e1cc1f197631dc38181c306aa3f0674b81dc9f7f2d3c1144c899906322443d4f7d95023df2686c7d71b9e28b269dc38b1a7611dc28f8139087634344d24fbd9c0e01326abcb9d1aad3eee5ca8b8f177e165c2a44fb9950e18f2726c9031b06075c6b3856505b934ee57a8b0516262cdc59f8aad1a6234d469d85fd04ba30b47264d3b966e2cfc69d82a69f6f29043d48b689f6b188c2934fb38a4e188c4484f9f9f3e26927d8c971115a11427c7cb411f1d3ebe6a78b991f5d3b7e492859d1a7a125c76f885e9f5f2e6c6914fad8fb225127d5cb5f047533f667e83089f531cdc1094fa794d217bc5538ea5815e1f647524fa599aa2c045818b11058a06f475587b30bde02bc47189450fb22a9c5348b4d068d3e8e70d8c7d18fe0bda786cca3193e2f445ec8bdd17c23be41848f0d12b53e862788d830da93e0e7058f829cc332ec7304f9f87ea29b2742cc6b10f63a142744d578c92131c1ce80cd04660624177802b0cda257443887f3058a1d2c6ab8f9d89b6164432d86f308253e6e07a84bf125a261c5798cf49a0f38fc6a6cd231c81352e5ff8c931a92352c162839d02561fcc3a584db0cb6104c37984910b220d1c6a68b9919b1342e6838d0a9f3317bc1284f978c3e3e5655987de9f272e8c7058d77156a055452089370ede) (ReplayFast.packedGroup 6 0x44a60de82f50715449e0de84e10afd44960ec89251211448e15388170cea13fa696c2a7102e1fec6965121854e19d409c4f3b86123cec4374eef9dde0c227cbc309071e0c727a3c3e7008a212447f4e4787ce0114723876a9d8b3b141f34ec19d820f9a68fc3470a6e347c534805e9a2b0d1c0228d1509213b5e76b83469e333c6419583469dab3b5413a81629aaf09247a38d569f330b1441a8f991f2d3b4e1628ed30255447e34481130ead3aae01a86889f3b3aac7ce511d88d202b433388649e0f3c1c2344f6d9eda02b288dc7910a6d3b7e76f83810f593c2603d8f091e8933fe4ad886f19fe180a775ceeb12b544664ad80530119445e02284c70ed54456022893511fd2da63e1862d16d1359e3e184c91acd444e3e18aa0a2231f0c44b510f8c4604046b3510d8c460a0a66dc1511146336a652c1510b663292795c1511e5531ae0a884e918d5442e0a88aeea213054437b510782a219ba882c50503b63292881c505023e31aa588c505142e2c426d8c505101e36c2880c50501f543fe2828658a1fb141438450fb8a0a1e7287cc50508e943de282847aa1eb0eac1dd8ca4a1e70eac3558b10a1e30eac0648db0a1df0eac13850ed875623da875c3ab105943a61d58284a1cf034416e8d66a1cb034453750e381a21c02870ca3113262da286fca310a9d43765188260a1b728c437d50d994620cda6edc5af04aa376a86bc5af10ce31aa61ec5af0b1e30f286ac5af036636c2869c5af14f143462d7828ca19f16bc4e950cd879218ac66d503b87920d5c81d50cb8792205461e50c9879220fc58850c787920392862c3c90a39430e1e4852aa1830f2455850bf8da60e3285ec6d3085942ee3698572a1731b4c40f50b78da614fa85ac6d30b9d362e31780151b153efe317897b1f7d42ce31789371acd42c63178828a15f205c1478312a15b205c23b84fea157205c5288d2c9f3729b437c83f502e53ee653686f91f723e6a854c8691322336a853c869001a3292852c8691422376a851c8690bce31aa850c869054230f284fc8690dde36c284ec8691165426e43484aa9d53229c75450998efe3aa284bc33d1b1542561238b68a12710a45b450918a5a2da2847c5131f7d42363128fbea117212c6b350898b96359a843c0711acd42160af8cdaa1070d0c66d50818a66336a83fc921194941f621a8ddaa0f7254c6355079952240ea83bc1b7187941d63428c3ca0e727b461e50718d0636c2837c8f114b141b654987c6a0d707b44f7506991c602ba833c4b707514196492859ca0c7044c1c5506188ee04e282fc819066933d62a18cf49b5f269467ac43b19e9341e5ec8be117ba2f446834f939c022224378832309162054007859b0a0e120461e4f759c2e3dd2726ce4d1f253cc67158f309ccb38047324cf99c1633e2779ce2b1de53d4670b8f509e9338147a44f0d9c663c327c2ce011f092d5e7008b569e9b38147a64e219c4236ba82ece210009416e7128488a0b338c454750579c620ff282ace2b00cd414e715836a9c37386c17b50519c36138a827ce1b10c141367028a42a097381c3ad50499c02166a823ce0113ed4116700868ea087380448350419c5a1b0281fce07151140f671282649c1b3834097503b96a222ea81cce011185388e7118022a06f38344b050359c1a17ca819ce0510d540c6719855e978b2f1410d502f9c4214d2816cdf103d540ae7198820a053388445250279c420582812ce210689408e7158738a04338ac464501f9c0a114280ece050135406e7158558a03338ac55750179c4624f280ace230209404e70b8406a023385c54d500f9c2e08aa806ce1700ad402e70286c2a013385c3064b11962212f2803cc5d01854016706816ea00738cc34950019c6603727ffce2b15913ff670281269ff738ac0fd4ff99c660dba7fbce1701313fd670b844e9fe7385c5144ff19c2e09ba7f7ce3101f13fb671885c29fd738d42004fe99c561d3a7f3ce2b005d3f9670082769fc7385c32b4fe19c2e1f4a7efce3110853f765d189029fb738044dd4fd99c0215527ebce010cb93f56700818a9fa7386c33b4fd19b8601f27e7ce170f113f3671880509f9738040e14f1d98f23c727e4cc851c521fe2772ce111dc92e2e5bc8e789f7f2e2c7df4fab9c163eaa79fcde71e7d3c9670b8f249ecf385c7b34f699c223da2749cb791d25345e7058d169cbb388472e4f819c663e026d3ce051a1936fe6118dbe9acf35dc6b34ea99b4e3aa27c4ce331f113e867028fa09a03388448b8d890b513a9e7188ea69f172dbc2c08f8a9f0731bc7c14faf960608d27cfcf9f083134be6978faf0b4a102c0704faf9f5e072c13685a49f5f244c56080e09a5f34bc7d789130e8e03827d7c1cb0caa1692697c5a50f1a03826accc791bce3c726a8ce3106a93d967428dd91ec9354e70d8a47132e080433b4cf996be367c55a4e859be62ffc64e8bf918fe31ec65f8e730672307c25d82931d0a16bc5b086970b4d3bb60b189b912893d965f18c7f18f639cc7b28eed08f534f6282866299ef38b442c4d4f9b76353a581cb0319ee34f467c8001033a0ec269ec82500b20ec2581ccf91606209454f83b0960733dc000856d076134c642f8d2b0bfa2ffc3448d31006a0bd423b8b029a8b217c5ff8bf31a8a34f417a8b029a4b383443a4b0798ee1c0c60f8d369e23)) (q (ReplayFast.packedGroup 6 0x339676a8c67969a3b5a803cb73025a3f6a80acc2b1be230c4712922123762c0c6958bff19422ff46408c7b16822e1c5e88bd917ba2d3461c8f1f1dae18d48338f5f1d5642b40818abb011e3b5468f91a51cba37e46f484ed02460f8c78b910b1dc2405417d894d200e34846ed864d18ce45e280acde9202a349c672864d1a4146fe3249221192246fa912cb7b08ce3fb2911d221237632845ee91911e3d48865a68f18a43f435c5b08cb50b5e1a5c57e521d990231ec6fe902ea4372f445ec8bdd235148662cb9086a42f45f45739042a3772e6464e8c91237548565cb8ec4a4274134908d10d112144b665e8079225940566408c7d202941562dd88cd20a9483e61a8c33213d48366b69032a4172f7c32452098dd2174484c52079bda44ca902cad1200936c66178c2d1b61463e856918f1a59480e5ba91b699cf0f5c8a64cef98723dba671cce319de414a679ccf319ce414a900cc37219947fe6679072a327400475a8d50a3fb418c8fe91971c9642b488f8a1b232547f683190611602449c7aa90ab1856286c69451fb862e39028fcc8db03e6353285cc25b134642b47dc4b8d9e123eb47d38ed6a07b2c9456e8b56a0bb3cf482e903d093a0d6485c8b8ca07b3cf482e849d207947de52b897123e147d66dc883d184247ce6a18d5d22d947c677a8d289d5f16ec4c682c1201e39744368f009a07465c6818b411672449c7aa8c2b1a513d167a2800b0b2e3aba6b2cd651e8946ce89491b2a0db2d3478c8bdd17b22f446468ccd19a63b047838f9720d947be7838f96a3db341c3248f4323d62e5c76251eb97c22f746468c8f23d33c7c7754bbb9f5a355c0948f08a2b342f485b8b87170a2d048028eb900ee45625dbcbb717763eda8f3cd9b1ff9432686483aca3cb36648a751e39c5a44ca8f0c1ad229d477e62c8bf1149e1df489c9133062236d28eecb3916822f745a6919123b63c646518f1f2379476e72590651d32476461591c31dea418458051d990be2b3c7479121160244a28ebcbbf212146465ec8bd1232147567558e8ea3a737b474d51d1a0c22b3c7558b33224144be57b8aff155a44ba78ccfa71e31473e54e87151fbd47365958d73210d472e5a28f9aa39339fc0278cd69a13158c68451c79c7a2f4c72051c5972e391a8e1d0651d32217c6158b411d55465e5f88f0b232e2bdc57f912ea383324c32491bf972e3d1a8decb99193e324c8ddceeb172e3b028dccc8f19363bac76051b7953a3df28dacd1300f216ec81351b3a15634b46158ef4a3632e545c78bbf0a9146be6dc900aa35b34ac8cb90a6a3573bdc8d4ceef2347468c72251a7984630946a151a59eda3cb48d1ccc91c812fd6268885319fa3bda8cbcbfb232d46568ca8ef49f733ee45fa86f90e3e05ca5facbef17ea34d28d0ce7f191a32f475f519f8eea003c8618d5d1ee622b46a1519d89be14ec8cdd0431abe350a7bfcdb918de308468b8f7f0efa4666320917ca32f3a546b04b3b9bca44e25a1cb9f16862cec5ff8d2b1a624656894919398563a3a71bcb9f16962d1c7cf87971f5e38da8c8c5631df5463e6178c2d1d2a3be28c6cc1f0e7634da797ce1712ee3cba787ce171b823c3a736cb4f1be239b272bce1118f2395a71bcaad00c638da8c5c63f1c022df47bc8f5d11853dde6378e0b1eed3cce63a8e2b1e65343e70b854118260b343c48d0f0a52258a6d7c0630a3e261c53683f51b5d33d6031851f130e1be40258cf49f6338146f08fb09eff31bc6f58f7ea313369470883d70c353df67188bbf1ef93ca62a08e171e51461e65a8505104e2bf2803ccc70b5e2784803502d969e16bc16c902ca30b331c1e48485200d460e65a83c9122a2bf2773cbe310d213ac7735181998e21a44039006a2ff32d443480e315f945f65a78869126640b27eecd7903923f728bdcbe302423b9a8bccbe306063b9a8bbcbe301563b9a8bacbe30da23b9a8b9ccb5094e2bf28b8cb4f0b9240b28b7cb4f108e40b28b6cb4f01fa40b28b5cb4f098a40b2686c21f1c0a1ef429d8d0c9b47368c7864fbb8fc62cac7dd4e8798de382c6f68c1f1b82380438e852912863a1c1594f6b9b82382c2a08f6a9ec338444408f609c2b2d7c5bb8e14a2d33094701830aa2cf2d7c70587a0a2cb2d7c7058ab4a2c738a464280b4a2c32c8c6ff846ea2bf2c8c6ff8288a2bb389c6418638a2b7380c597891ca2b3380c597882ea2af36947088798a2ab36947088064a2a73694708841aa2a32d7c7058ab4a29f2d7c7058620a29b36947088236a2973694708861a9ee731647b9514998b2382411f51479c2231e42ca51459c2231e44f851439c1e105a8a0ce0f0f2944fe7088c79037544f67178cb3073544ee6ff8c17138144e66e08e0b121d3ac67058eb0a26f370470589fe9d37382c6e08e9aa26b382c6e082b2a267382c6e085a29d0331dc7008e80a263389c64182589c3f320c71387ba971b2e3470f8b3114ed36fe6ba83ab049e36fa897c0630a3e261c38f8dae9c3335d443487b11b7d3f1e7058c711f8d2ee65dc8b951c312f166c7887d17893f465d1815113323f42896cba30a0a18cc7e8512b97460eac1268fd09f2b2e8c43487af1fa1417e5d181671fa13b6657183a320be3b6276ecae320be3b727accae31eb23e52750c3a31d42107c2ad4ef5837a3bd43444f559eaa06f27afcf5f0379) (ReplayFast.packedGroup 6 0x2e148a99235034a295c8df4d5598fe31ec7908edea07b36648a8526994f61e945be8b2920722d6c0969269229639f481e925f9b06421a92bc9671a4130fe59c8c3f24ae497c77092230f4a2b3c8908d5519e93366688900097bf2f7c66c8ed69aab2df47f28b2919ad3b865818bff24763d7a622d06924c73b5c7d65257987e497c5818bff24ae488c3d29263041a18d48338f5f1ab633d4622923f16e63b72622cc3f24c6083431a925f1a0e3cdc6828f6f188a2c0c5ff90671ebe34ac4408f4a988b31148df4c4b99ae3b745949006988b2c0c5ff820d0c6a419c7af8acf169a3e9c7128d2b1e96311462586012246040c5108abb1dc233945c68d1f1aaa024c35d9131244d356e5678b392241498e8348fad24a6495c6828cef24be488c9318cf524761e946ad923f16e63b726add25f187e2e6c911906924c633d45cc8f3719b2356c2098ecf193a3ba43d28d2b1d1e499491492671d96446c7eb8b0317fe48ec7af8eab025a3b7288dcb0317fe48ec7af8acf1ab6104c7d68e251a56320463d8c4518961804891810315763bb488d8d5501261aec9138e5b1cba44c689886a91cfd44c684e91310c82335a934cb2317fa2fcc59e820f1b5d499e5818bff24763d7c5678d5b082634ac6508bfd17f228842e686b522463bb467e86011a9e3c5c83a52659fae2c0c5ff923b1ebe2204755812d1db9498e5818bff187e48ec7af8acf20c244845998eab0c02220485792291ad22fac66b51798ad20f3449f91a496c731f463d923d20253f663c58fee9faf3f5c5b18fd89a4f333c66a8d08a4af328491091bb187e497c5cd8f1f1c4a34145818d2b17322ffc64e8b432252476492a9061186e31246228c4b19ea2c9c92b8c3f24aa497c5818bff2252418467a8d2b23b22d0c5cd8e251a0a1e9491f8b8116e639f472f8d2717d635a4856860119dd495e2b18d0b1dd23cdc76b8fad20d208347b78601110242b48df8d691576023c7708d1f1eda389c6aa8de91f7e1f3c5548f39247e2dac5c0914706b63bda693cc371ab6104c6828d2b1732328464e8c8118f6349c79b92291dd233fc440897119763dbc856820d24ba495c8348e27101239147768dfd136245e2693cc371a0a34ac5cc8ca1193a320463d8ed71f5a41a41068f6f0c02220485691bf24ba495c7748cff1c4e20247228cbb19ca37f40bf91799cba3c5c8bc523f964e3f9292fcd0724bd49865df8ec6a4af19fc92e525f987e2c0c6958bff24be3cdc61f8b031a562ffc92b8c8324c2495c6418c3f1a0a2c0c6958bff188a087c625814124763d7c567923f1e6e494a91fcfad20d208347b7923f169a2e6c79b8e251b36040c5108abb011e33945c68d1f1aaa024c35d844b1de2396c8859223194248848dd8f1f14f6349c92c85d106ee4692930cb4d1dae3eb4834820d0c6a419c7af8f4aa4bf46fc283923b1ebe3d2a92ecd69165a423292dcd9f02b22dbc73c524b9ad63eba5aeca7b248e2d747558e8f2496454c8ab8b631b0642327a5cb3916824752693d243190231ec6fc83d12052373c92c92212376328471a885306ee349c77b894d1e9549665c29156a4af495c10690691f5a3cdc9294fe794f6335466792471fcd30f666a8ccf249a3bba92bcca124362c0c5ff863520ce3d7c79b8c3f1c4a34ac5fe8c8117f231ec7d3925702820a5c904810319ca397461e84eca4af18d46828f6f16062ffc8338f5f159e3cdc61f8d2b24ae311410f8c4b1dc248fa92bcfa71e6e2d3476b8fad1c5648848dd8c3f1c4a31f45fe8c8117f231ec83990cb1de2080c1f1904b1cba04dc67285cd171a490c8078e2d0a52126473e8edf1dee2dc44298bbf1fda2444911524da49a391292acd2b1c962c0c5ff9250a4a72d346978ed6a4a33bd459991d8a49f3cb47b6924d97923902904cacf224642b45b2cb331d5533e65b78cf897d72cb452d908c9fcf492c8a9915716c62dc46c1908d14b6397a925d24714f6492c9238a0114f62cb452d908d1fce36246c18beb22aa39045b292091c79492e72f8b71022245547208d851b0638f4062908d16ce4262924cb711292454a5aed247140229ec7f386a516ba39048a991571c7a2d946c29098a48f17441bb92419c8238f291fcb3922453b865a68fa71c4a320463d81031576339468f8e5d1aaa3b841f14c3f9c4a48848dd8d05160634ac5ff8ca1186230ac61f923b1ebe48fc240831b1a8a33bc9118a7b1a0e3cdc5cd91bf1e3e49048348fad169a3b5a920c20d169a18d45a08b8517a22f6490d8eab246a42b45b58b7116fe2ddc6cd81031442023c73e8ef71d42455c6728b8d234a14a465d8ded1c6a490291fcc3f1a0a48fc5818bff24763d7c6158b411d5548fe8308cf519de335c594923ea4672e6464e91bf1dd2342c53d8ca116fe48cc8aa524598fe31ec65d887aa48731f463d901309fa4022920cdf907a2464a91fcb7d24461e947f2523d9e0a44d291dd067247330e431a4ea59dae3a94106523796fa2d0491acb0317fe419c7af8c2b1a563aac8568d9b170a488c53d914aa4672e6c8fc8eeea46331fc63d8cbb113221ea67acbfd1cf62fcc57fcf9b15ee2bfc5828cf4a45f002c8e6522d9ad64862915c98d244d40565a08eaa987f30fc62088030dce341c80a522999224712913cef121f231f463d8bf31ece36de80483111b6d405679b9015237d)))) (q (q (q (ReplayFast.packedGroup 6 0x33d2954cf351e114a9e6ae91aea54b32e46fa8ee69ef740ec1d0515d98ee325c5f98cbb183e1c0c5838e6120b2354482383d103ee28dc6d9913d1a9e457294fc7031cc23dec94f50299b7a285481492a3a05a13b2950c8731fb54a7e21c8d20a53b3aac830529b8dd22f0c55e929aa053320463d8dbd1bf240a294dcda921314a667c39080a52f307c44c8e61244e414a94ad2951ddd4236596908ca47f33d45b9923f19e94a564d88a2324994a4e7b991329d073a0c8104d5f915a31bc45a8da71abe34da81eccbb18ee3acc6a88e2d03ee40f293cc7e324f14a3663b8c1d1be22ffc41e8cbb1fae4a34730529193e63fca947cceb20414a366eb921f05254a2e72b901aa51336f40788e6ca50f206c63b9285910a4a0e1a68f74a503341c79b527ba4f63bba93fc743064233f293ecf39205a373c78e527b888e1534926522ba456187480d52799732327479b8ee91a1624447f78ba71fd9336666c900aa4ef3bc48075253826a413a7ebcc21107a48c4644d0f722d547fe223854d1a41312e4d88a231a4146ae6f28f1ca0972dcc5a5c12d20712d8e2eb888516c52d1e4298ef69a9b15a41e68d4c9d4b2ce47524b599f4e319a752cea51dc234ac5ac8b47169634140a08f4aa4cf02440bf835b249d499659f8b3d24e23e846b59264a4db12646398de524d92c8e59f8b3d04822c8c88d8fae969734ac5a38b9b1a0e2d2c8df922314f63a947708acf24ce412c6958b4724762ffc76e91d8a4cf499c10f91231b3646ac5c29156a4cf3b847a58d2aa35748848dd8ca106ee214c2e891aaa09734ac5a38ee1159e3a94747904b1d56087c8918d9b244629ec5b88b85229549b638e926ca09738446958b471696488c53d8ea51dc22b3c5fe8bf918f62d44825926716e2312a933cea5026e31dc6958bff168e47646838b4b237e312c5a88ca1244246ec5cd8f1f244629ec5fe8bf9129249248a5837709a217446c68d99234a48ec75081f7226a1df478a90a123fe499a825d12320963e3408d82031cfa43dc60f8703197632248654c4b9a562ffc5a391d924763b72933ccd5248d2d2e6958b471d4a3b842838f4aa4d344a48564b4796b23a9405f8d0506362d1c91d92691db92d1e6158b411a61319e6338d56a4d334ac7708c2b16823aac8568d9b244629ec5b88b8522952d666838f369cd739ac828527596e2366c8aa4e3b983e31fc63d87031c753a967528cd6a26305fc8544ea596723a92846cd7110124232752cd2b17fe49cc67a8b291d4a30ac91d91d91a0e488c3d291311a563a94615922314f6341c9398cf51dc22b3c5be9275138a46fc4b891231b362e148a5527596fa488c3d28b291fc944c689891bf138a3f945b98edc9aab142c79e4ea59d4a49cc67a8b291aaa3b846959275138a2d64752927319ea49d44e28b291dc234ac6839223237e49a491182410f4a2df46aa8ee11a5630c452b8b411d5648d48568635041a41a47d68ed7168e2d2c81c91e71f422c6492552699d1e49a47554b599a0a2d644e288031a0e46fa5acce8f1d562cf459f8d07244646fc3d2824113be48247d08b59037240e47d78b731ad639f456e9086a4eb49cc67a8ee11a5649d49339069041a18d483392230f4a351462590671aaa3b8469586e716823aac8568fd71db9312e7478eab189633d2744ce8920a1499e752927319ea49d49338d551dc234ac7d6925324461e9450092771dae30c4747923b18963aaa93bcb91171e3fea933cd551dc234ac68391bf13be200c9048e8f1d56488c3d2824124cd49d67528d0524e633d4594927319ea2df491187a51fc9494e6958bff168647646188ed69a0b34147b7820d20d2494c7d652739dc22b3c830912118562d0475552719b3e3ff2937c15724db175c91ed23d1e4949ae0ab8e7ca23735ac597cb2b24312c8e0dc8fa09faf2dcc12087a517fa2fcc7eb8fe51f422c8c2f88b25165e36ba933cfd716b23e82932c1b91f5d44c6682888119dd4576664915c9d4b341c79b4d55967235526dbcfad0c6a41a41064c3f9c4e16ec8468d711da931067708d5aa07b40f47504d559aaa3b845679121188234ac61f8d051b6e341c79b92529b6f3eb4834820d1ede05047a54c3f969a3e9c6838f371a5635549118a7b1dc22b3c61f8ed71b6e46fc0d28ea5187e06947d69069041a18d48338ee1159e35548908c411a563a3c5ff91d9043e3aac9248edc9d4b448c6cd8b8522ad36de7708acf1aaa44846208d2b0a0e3d2a913ce6f0f3535566188d051a0e3cdc6aa8d07185630fc7708d2b244e120418d91bf034a488c53d8b41170a3aac6db91569aab355462080bf1ede2d347524db79b3642b26aacb0317fe4184615923b1ebe2d047554c41987e489c67a8c411a0a341c6aa8d071e6e41a49298fac9aab08347b78cd71dc233d461f8d2b138a46fc4408f4a9883341c6208c311c3a38946828c7d18f62fcc79b8d551e6e30c48348fad169a3b5a6aac20d169a3dbc76b88030dce3eb48df88d1138a2e346aa82931b6e02e2913cee1159e489c830912118562d0475552279dc22b3c61f8d2b19ea2df49138e8f244629ec6839131170a452c8a98d9b034a448c4b891bea26333d47708eab244649a466b4db7a1a23bfc6db900ea44f33d45be922720d23eb461891311a0e3cda898cb4d1dad489e10686351a0e30fc9118a7b1682) (ReplayFast.packedGroup 6 0x48ec76e4bcf96724a046828b7114f6357c650922123763c7c61c8ee1159e448490d8ef724762f3c70e89c519ea2e5473f4bcfa50230e4650922123763c7c6af8a7b24763b8456791211a0a2dc43d2926319ea2f3c7708acf187244843d292811a0a2dc49318cf50e0639fa5e7ce7f172b32ec63b8d2b18722ffc8ec92811a0a3a947708acf170a2f445ec9153229638d42688d991b3646947509123116a07dc5c8cb0717273f046a850299a4a371c6a1526396523f926afd2231abe4a0493190290fc64b040c9894b1c3a351468391bf167230e49408ea51dc22b3c6958c7d18fe448467a8b93186e319c91d8a37026a413c0c88e631cfe307c823904918de0d348aa4d5f9a8a48ec76e5237a4b6448a8aad123207b496c7504b9398723b847a58d2aa0534a1c9318ca1244246ec78f8d451a0e486c8df8ef7167240a26dbc71d258140a674c92811a0a2dc415a8a7b02b230e47708acf1a5644848148cf51b6e2e4c73f4db798723b847a58d2aa05330e49408d0516e229ec13d92c1247640a45c2914aa0533b845678d2b1b1a36646cd8ea1224631c45b15263a446498c6a2923b1db94abe6cd914aa4c7498c9578b392502328491091bb1e3e40a46db8c39188229ec6828b7f1dc22b3c695903d19ea39fc8aa8c1f250230dc5bf8911246e35142518a7b1d4a357c31a820d20d23eb476b8b91172a2f3c5eb8d3f2476208c0ac8b7f1cca22d495f8ea09ccb39946378ea11b322e3a732cc1f186e4a047528c7d18fe31ec7328d371c7a1dd40078e411cd23bfc27d92c92582354c6338a37209d34fe69f8fbb16564b048d8888500163bcc6725155a246366c5c2914aa55f341c8df4ef38b763bca5c7c04322c9357e91d8b7f170a2f445ec91532296041c6c88d99234a3a7475083211abd40f694087a51a0a2dfc5948fe49b6f30e46958bff1d322ce48ec4ef3867230dc6508c9d190231fc63d8e5d1de6255c78b84fb21ee39cc842502998723b847a58d2aa4c7488c93192869ae320246b88fbea50f48ec76e8d44a4c7498c650922123763c7c94390291a0e46fc90d8ef716724a046828b71056a29ec0ac8c391dc22b3c6958bff23b22e4c73f5287a50234145b88c3918821e9467a8b291fc92e4e5c98c1f103648ec61b92811d4a4a1c9608db71dae3eb4834820d0c6a2e145e88bd922a6452c71a8d9d1b2236648d28e9d1d4240f419088ad116a2e3a5c9d1231b362e148a54b8f9182369a6dbcbcf17ae36dc5eb8bcf171e2e4c40d8c77247630dc9408ea51eca38f472084fb252e16ec67289f31a0238942659021234a40f430e4db7944626c49205029987234ac5ff8e9916724762931cc391dc23d2c6955163899e458a61fcc831dae30fa61ccc3919ad3bee2b181f311b63bea76fcedf169a498a61cd2811a0a30e481492cb244540a661c9029250234146db8b9b244639fc2e28ca1244246ec78f88b91c6a4abc650921aa55f3bdc95792c716e245526dbd223250240a461c8db71cfe307491091bb1c5638d46188ea517323274500923516d64b3c7748ef725861c0c9628d6d1fd2339471285cd250548d653d92811a0a40a471a8b8522a54a0e94192c0a59f328490d4c4ba4363bda6dbcdb7187330e49408d052052312c5bf8b9b259e328491091bb1e3e2efc71a8e911cfe4b1c0f4922322ab29ec8aa91531b0a3674088909923494b3e625922316fe2efc71a89111fde2e9c7f64d3188063bca625cb9b1896341c8df4c4b98962dc49634c4b9c6a48848dd8ca11d22312c77b8d0b19fa29ec6ce9154a0532e6c9408d05205234c496592229a634a0468290291cfe30c469892cf12961f8c0f48add18ce48d47528b99193a36e492b91bf2466351c77452cfa44648d473f8b171a0e46fa698d2811a0a40a45bf8b4f24e633d469887a524454b36294923c9eff22d47bf52cb90a62dfc53d8b8522a530e668391bea46b2dfc5a09235187218d271bc71d1ee9495e19c883d184231fc63d917d22d61e6c87b90531ce6495a58bcdb901be308461892811d4a2c5c63f8c7b107a0ce48be916b1cda1e6c87b8e25110a08941ae90531ce64b046728d2113e6259c6338ff1239a092c4cb8e371a3d34c60c98b291fc94b2663e8c7b131a22148075237847a036463392c10f163df2814d221237640a477b8e7f246e2e6464e8ee9237e36dc9408d05259234c491152c99ada488a963d23b185634ac7258b0317fe3b745a08ef49adb30c49408ea5258a33948df8c2b1a0a3b84695824116823aac8568d9b1ada040c7fe52c59b7a285464452c398624a047528e270a1632246de8ce49a6330ac5a78a7b168234c45c2870318ee32ec91d8edd184248ec6f88ea517fe32745b8914b1b324af47504c89984232247304db7a5022d3c9398d0519ea2714594922316fa1e947f25237a44246ec8148ef71cfe4a045a7927318623414752928d1fae33d46dc8b4d1dae36dc91b52c1969a2e3295fc1ad23c92d8e5428b62a053328490d4d479c0a308461892811942351c76b8d0b056a3a946c28d831b3a417467e8ce51aca40a28d1ceef06ee17448d152bd9b8222d475f8d36a57720f46108e6ca5733bbc0bf809124994ade6e7917ca56b3bbc35b864d24994ace94d8e44a56305fc0488d20a55f1f2c4278d20a53f002487b8c731856307c718929ea55b1aa490e52aba242)) (q (ReplayFast.packedGroup 6 0x371c69250e9916a3ddc8cf8d3699f3335c732928119f24b042948e7ea28b28848a24cf9a502399467c922312223514718923b21d21cec5ac8c891db943a667c922312222a045df8e1d1cfa2dd454e8ec69ae32cb44f985cd1ae20d8c7f1503d916a44d267cce65194248848dd921b1dee1c0c73f4b1799ae2c5c6958ee11e952c5e9118b1719f2199491091bb194240f490d8ef6a07b4a0458b8cf908b64b0491d8e65183a38746af8ea51dc234ac7258b0317fe4ac49368e77258e2d047558ef5207a42b267cd2232476399460e8b171c3a357c6398ea51dc248848dd8d2b194205646a28d0724362d048df8eab23fe33e473b90ad21d2357c8ff923b24da2e54750925b1cf943a677b90e900123e1c69b871d1d42496c96350e9a4763a749634cf9a50248848dd92c10fc633e477b4e7798e635641a68e76962f2c5c91151459fe63fdc2cb88ab1f5d2c5e6958ee1162e3d2a726c6d71c992c5e58b889d0482357c7328c73194248848dd8ea51dc234ac7258b0317fe2fcc60e923b228a39fc96390e9248600243b68ae11f0e43dc78a90fb1a7a43fc75690471a6e3fec6ff913b1a422c8c90d8b41168a3bdc7558ef516ea49945a2923b1cca22d47508b49257d499685692651abe31cc9408c971922379438e92c114423e847018b49170a2e2492583cb247238244de9133206a046471c5265a4b63a82591cbf32486002487d8ea51cca30748748d5f18e63e1c823913b1a6e34f477890f90eda4b1c73f9145162e05641208d2b1c962c0c6998bff1d3244a477a8b3d167e2c8c76d92bf215a49946d952bf96de396c618891114023994940922123760d3495f92c11c52353c7d18ef71c5e2efc2338ec6a4874b1c8a2923b122205646af8e6518e6328491091bb1a56392c5818bff24362d0477b8ef5177e2dd474e8e35153a3fba874d281258e39fc8a28e6512221cec2948b592582322691091bb1942486c77b8b750f163df27fdcc7f18f610e465f887aa57f307461892811d4a36e41a6917d2582389c50a92bf1ff52c8e9408d2b116a1c748568b23258145167328c1d1abe31cc63c8ea517fe4ac473f929f19761c0c8a28f1d1b9a373c90f8c89063210e482c8cf11a41492e7d08d95073e492c7fe4b2394422c8a58bcb1721d13a765ba8e991abe3a9478e8d8d1bca377491c8ea113b6010c7d550e99a563b847a55163a036458c8294e738e3a3c92945cb751c6a2a747f74b179cca351474c8d07237e39fc6af91ff1dc22d047558c1d169e09046398ea51a5631fc63d8bf3067220f458b928b24fa395c82990ad1c4a0a4c2678e731a4233cc67591450eda2b848be90e91d5a373c6ba8dc722d23ff47068d95247348e474e4cf99d4a4a3473f5265a4ca33e47128e2d2485353e5b7815919422d9467e8d4f19ca27cc8e68faf035a17ac8b34b659b421fb48a84e65a4c639945b28cf5138a335a931cb3924e52d965b28cd69883023c7fe4b6596ca1e949114b6596ca3514615923b1dba310467a8b7324c53db66a792ad1eda38f455e8ea89a1331d478e8f6902fe342291fcd6f0b2e423e6b3908e96cb335c9118b6519ea2ca491f8b65200e33d291fd255247e48ec76e529da53a4022633cc751bca175c8258f1c97af055c2eb8d50a00f2ca43d292c716e63f9291fcb6519ea3b8469592230f4a48fc80391d4a57f1734672517b8d6a27347ff4e659cca45ec6158c4119ea4afc8bd8c2b188233d47328cd71abe48848dd8ca103262f5c63352bfa37e335c5cc8c9d1dd2357c650819318ce4ae467f517b9cca2e6464e8b6519ea45ec8df92bf173232748bd91bf1dd2342c73f8e651abe328495c8b26a57f33fc0c98cd6a2f7488c66b917b16ca33d47329221237632840c9921b1ded30fe63e8c9718f6324477890ff20123d9c1889040a2f739fc7328d5f152a2c9a5ebd27b152a3bda732ce6519ad2e3e2a690a89ccb488c7328cd71cfe2e3c9118b6519ea2ca46af9221237632843d28bd724f62a5477b8b811fc92e3e68391be98cf39fc70e8c3725022ca40c9827b022e4b046338b8f186e328491091bb1e3e357c7528c7d18fe04d48bd8135185630dc6af8ea5244246ec6508c3f24363bdc63a92bf167234c28bdcd0b1dee31d465d92bf1e3a45146e88c51118a413c6848e6922f52e3e68391bea2f712ec8bd52bf9976328464e80090eda3ce4759852320b2414c40984bb215134c691d8c2b1abe3a947708acf1a563c746ac8de522463a8492d8edc987f4a047528d2b17fe2d0c8ec8c3f211a34c46724e659856310467a8b290f4a35147f2923b16e63b72825cf571aa134fe4af8fae964f38749408b6519ea357c7708d2b164e1e945b28cf51a7e495466b8b6519ea2ca491d904b1db92c9e7558d07237e2e545a68e8f164e30fc66b81e904f6497496090ad1bce22147994d3f99ae2ca43d2904b258d2f5e3d28ca1244246ec5eb8b6519ea486c77b8b8119ae2ca47f24bd7a4462e5491d92550f4a3b745b28cf51dc234ac91f8e8f1d56401c5948cd6972b357c63a8ea52463308441e927d052648c25b2cee120c22d94939529d9de200226bfcd811afe424291fcee116664a7491f4d5f9abe335a61cc3191aa12f3e45a8e52a597320c64290529dbf3e9c76f4d5f9736488c6af92811a0a4b2c59c8bce9d532f0c7544bcf979e30e46958bff23b2) (ReplayFast.packedGroup 6 0x2d445848b1323b62fc48e58d349f7344bc7dc5221a442335a936c2f91fa9488658b8e07244246ec6508e7f24da381473592230f4a3b846188b4f184249cc6838f36a4e748ec9398d0724362d245a28cf5134e18fc59491bf1a0a20f48ff92311dee2efc5c081931faa492c72b927d052648ac58b8b2924461e945c081931faa037c540922d1f5e2c7461f80411fed48ae960898d2456414c7fd84031a4233944b3922f1a7e2d62770cb171dc234ac9658b171dc22b3c59985bf25554b2e75590611d1e3f5e3578cf4a57b2134948526d9cfe2c5c7038ee1244246ec6958e4b16062ffc650926d24c633d459492bd24da498c67a8b291cfe2c5c7709221237634ac7258b0317fe32847eb92cb1cfe49b49318cf51fae2ca491091bb1942486c77b92231702064c3d28b56a5973aac77a90ad24363bdc5df81932596328491091bb2446037c3d2921b1dee064c5c08b29162e381c6188b49168a308441e8db922da3c5c7928ce51d224b044f98a811faa47347f08b1d1f5d4b2e747923b166a2cdc5a9843d1a0a30fc960898d244624443d28b811faa4b2c7b38e351fde2e9c7f64f67910a379c911891102b22c5c7038c7d18f63c740048ef11ece40245428e2d1d423b1c8b384651db94af65a08eab1dea42b4683921b237e0d9c2a287c11a0a3a3c6f38c31184236e491d92bd1842488c3d28b29162e381c65d8c7525623c74004876d1d6645f4320843920b2348440992c716b22dcc4398fd4a57b3bdc5df8b8124964a1c8be8a1519ca2ca458b8367168a2d2491187a5258e3dc47d78cf780164732925cb812476488c3d292cb1fa94a1e3b6877d1bce488c4888b171c0e356471a8fed1c5a2a0402192c11d422a1489a52cba44624440ac8c6d1dba3a84021916708ca3b1a61fd2230f4a064c5c08b291faa48647d785f11db93a4658b8e07107a30846dc916b131a22149388e91187d3f5e58b8e071dc234ac5fe8bf911322d0475590ad1fae3a3c21e8d05152a31d46ac876d1e72148c96590a09faf2c5c7038fd6a4e338ac4428db91cd93f5e6dc8fd6a46331d458b8e07246149b66838f369d131e94594827b245a3dc47d74e9d9faa21cc5ac4e6b962e34ac7258b0317fe44a477a90610b7e33d2752cf351abf21cc7ea4cf98bae4a66542923ca5032d04755515593e617347f94e6597823f72792cc8118f603c41128e5c962f2e6c7708acf1a562c5c615923b1e4a39949118d451672455476e4e659cca39fc60f928125324b0467c8b17186e357c6398c791d4a2ffc6508c9d1b82379438e8e6b1a6d4a6694c8e3119ae2efc67c8b172476357c7328c73250231f463f87e324463514540815912223b745ba8c8925163b1c5ac8e9d1c5e3a22735cae703ba3afc7338cbf1ed242a2792d2991c6233e458b8d5f1cca31cc9408ea5192e2fcc6488de71cfe307c7928ea51abe399458b8cf91cfe307c94c8e3119ae2efc91d8c73250231f463f87e32446351454089111dba32245ba8b591d8e28dc7178e6b208d3c96960834d1eea34dc3768775001e07748618eff21de399c7928e432082197c7b98f769d1328dc7445299962e48ec6158d5f1cca328491091bb25023b845678d2b2446486c6a28ef716724a64891926d1a562c5c66b9271167230ac7708acf2532448c91091bb1942486c77b8e7f1976399460f922301be09045a48b451a8a4a1c91d8d5f18e631e47528bff08b628848a2924b0bd648e47508b891bba197c6e08e430012461c881526da58249b4750925b1db94a667328e7f183e48848dd8ca12502486c77b8cf9162e30dc6af8c731d4a327494c8b17247635147528d5f1cca33e473f8edd19ee3a946af8e6519f239fc60f92212376328490d8ef7197631cc63c8bff193a4af267bcea116de48848dd8ca124363bdc65d8f1f244605649438e2b185631cc64b8c911c2e2d949338d5900121db47c390f71d6643e487f91011cb642746a8915d19ed4a66960834d1cee34dc0bf8091253149c66958b1718562ffc74c91d9160644a49438b511cca48848dd8d5f250234cc52d8b2d1cfe49c47328e7f183e4a1c6958b1718562ffc74c91d914b630dc9408b431dae2c0c8948cf91abe31cc7528d3317d6423492e8d75215a379c8748edb248634ac58b8c2b17fe3a648ec928717d634cc7ac8d8302b22dbc2f59164a4e3342c77b8cbb24e2158c7328c1f1a562c5c6158bff1d3247645968a5b166e2cd467c8c371abe31cc650922123763c7c9408ea51a66379c6848f5900121db47c38e5b208e2c1c51b88b5069a2d6476d92c10bbe2dbc2f5923f1f5e265c0d68d7122ce33940aa90e31b763efc6c48f6ca4e342b46b48fbf02aa1fac3d58f5924e2296c5968d691f7e1fac26e8363166e2cd467c8d5f1cca31cc650922123763c7c752845b144245147fe8fe91c5a363471a904b1a11490e92192c0a1d3325c5f990e8a4e34b049368edb16de367c9388d19229e413455d81ad22b54a1e7328ca1244246ec6af8d072446486c6a291bf1dee4a1c54a8e7f183e32ec6988d5f152a2c5c7328c731eca32ec67c8c371d4a328464b8c9d19223564004876d1e723e1c75990ff2152148c5838d5109f622d475b90209a632ce458b923b1856357c7328c7318f23b845678d2b17fe448c698925b00123a846e08b23a20643ee5b09186a4870d346b28f74972b))) (q (q (ReplayFast.packedGroup 6 0x40bc3288f00a6332bec78d8f6ca6433e9c76b8f1916e6335c6b58afb1656464498a931b1fca3f544d3887323d6355c990919117062e246108df11b823c645958d7718da379498c931f119a2e0c5c48b2b1aee1504094931d1c26002c76a925708060c94807531da11643845b68bbf17824c74770531f971a165c84590e116da2efc5e08b231dc2002498f53218c7e3e6298fca951e394c7654a8c66a6372e0c5c48b2b1aee2b742e2910f21294c667038803262f3f944e291eaa62b2cac5548d1b26270b5c85953118efa39c478a90e91b6642a465f930fa14645ce5b091729f233bc47c8511d9b3e2cac6bb8b891706447416b8fb5a12a3ed473c504597264112986cb2904f62d5a985c77523423d8a984c31b1b7231cc9819304a60f36e46b98ed51a32495c92e81871d47378475153059bce3da2981cc2100121db47c3917d2603190469b52f599a64bd466485631c7e2f3471e4bcb9a3a29ec72091f91dc949de460855d24ed471e5e591c6a5ff0c6c3de8db922d645f47c38187209230246a152fd942a4a9a825ccbb20962f5a97dcc211b7219044d4916b21f6353a7d1cc211be210e47d190fb22d54be66f387bd259e35f43ba800f218a35748a18ea38e32350a68ec3ff1a3a38fe71f8bcb1d4534765ea8f231a3930a65738e5b0eea431c8178c29204d4bde63781411bca3da297ac3ff0eba347477452f39bca3a6a68ecba11a3a3c7a978cae71d7e375c8be4f579eae4162657cd93195d4bbe5b781591d514bb60d685eb22cd353e6f88db91842353a95dcdb925753d5e7ab9146995f276c7d55037995e40da936cb7324d94bae2c085eb22cd4ba607b808723a94b9e7558a1b1d1d4b9662b8c5b1be632fc851520d909a4832970cf1d1ed22e3a96bcc591e2a4b5c970504d9ffa28248264cf39b3e39e28c4c3d723fe46226b6cd6d0f023ece5b783d71a323ecc8a64b05984220f4953cdb9254e45b274acb4d1a5e3b5a897d12f160a3a527bdcb6f16c93ca66178c2d225e34d27a8c5411ea23ca48d64ea59c3a23347525195a32a392a768c8811ef63b428b4cb4d1a5e3b5a971cb73164a04b42df903896972dcc5928b4aa5c331645f88f1521f236d459d52d79bca4b5a6a3c1411a8d38fe685856307fe3ba471f906f199a334c5e98f06a5132b0c74d8ebd20bd3a8e2b18ea2a5ab308471a92d5107a37c470292891c6a2c645908b1f03e238bc9708ef719764b8a944d20d20663b546ba928924ae3e8c8b7826b0fe211c43cd8cdb22d233cc69252e3a0964162970c8fb13d63fda96fcb6f1b3e4782902cd95073e481296ec83d09024ada96bd2d716754b6e0ac8b6f1b3e39e296cd13925af0c4489952b79a6e3ddc95b8ae6a5ab389442692891da94b4e29492d29af730846f88ca318ae327c62d8dbd142a35ec8168fa31ed2420a969cde50e3a3dda802c0371d7240145d988a91fe94b4676a8eaf88063aba88ecd9f1ad642cc0aa8e78994b067c2eb8029194a332c66891b91c8241bc71e911d1e0e1d7453d8ef7020e45326a3cde51ca543265c68bbb0a82432459d52339b2a164c826518b825a25248c55257984236f450a917ca423366c90852139b36484c8a5528382b245428dccd1d237148460ba8103229648448f35235852e48d48214d6d9b322dbc68c8fb323114b0e60f83390cf634da967cc1f052e35f491acf871bce3bce0048e42a363465c8ee81591c293eee72590651db6447e5a0911e9afb14a469b50b192ee0b047c84fd1997a1a747e84e039ae62bcc93283a51c06378461f925c9c0736646dc91af1a863894701871924ba0f5c4ed8d191316055485b90b1200a35f479e4b33a15e42ac5868b011e36419474c885f1aa62ccc5a78ef52412465a6a9d0af16022c9c8cb90ad2386448a593d0651d322d048d950079806407a754c5810086459a86bd1971946315c64f8c5b1bce31e46988db918421b9c6bd8f691f46420c81691c921ad3e8e6108439197e353e635916e9af7308462b8c5b18f200243b69103239245f28e6cd8523994a06106863520ce418489091c31e3635245878f5f25012d1e8de8ca31a0e486c5a391c0a30335ec8c04db39982331c83e4bd799762f5a95fcb971dc149c66108a57107a26349385265a0ca3a646948b411de93d9675d911e9a63419474c885f1e95412e85185fe9edb2d048ed4d719346345a91fcfa716122c4c3be8f152142295c6dc8c21107a45aa5f5d0651db62faa921c3a5210d43a665a8cb1214549768928ebb17d72d047aa4b43955a36ba805cdbb044a402a8aeccbb06da3542936c87324d94b1e6c891889ecf449461fcd93187d3d0662e8c591e8130fe68c8b1d131533ae69290351b9233ac85491770d5230fa8e6c6991e793c965cb906ca55742148dccb972371425e5c18b871aee35cc84b52cb9aea36ec84383a51da934fe8f58e1502b2464261fced5245735cc9154b1d93b64562811d021062a408a710cd0b056a1d745e38f3d1c4236b47968ccb19f92ede5e68bd5176e05543298b6522a2119c724522b874a42cc0aa8e789caf448c8cb91b2a49734a483191271d1e465a5e7cdeb179d48c68a591ff8f024532939c331222239e28f5d1151a0e19248f58b971e8d3b868c88d0b17c22f748358ef7237241b479d9118a25f44bc74a4e6b98562ce489051cb96722c3478d8b491f72) (ReplayFast.packedGroup 6 0x2e6499b8eeb1e3e3bdc7918bbf1df6252c3c58ee51eb63fba866cd991b722be43ba8ae7001e45f46ae8ea324ba34646b68155160a3b5407880831b2a4cdc86651f79bca47da75fd0e91d7d40163328feca66f323c7664d95991a3b326b8cc1d017e35c298ecaf90de6104c7678afb1da618d48338f5f159e2ccc98e8e071ad63c6c5a68f1916262c247aa912f1a6a335c5958d7715e64cd49328d9515f2499460e8df11c0e31cc8c58beb04b6379499b91709b2b3e646d28d9b16e224bc0ba8b85170e2e245e88bd9232247ac6ca8beb1a1e2e342cb90b3221e0d8c29088b10fd61eac3299095229a2efc8028e48a06734dc60f8e7ea00b0f94222900520663fd40b2915a9a1f096c6378dc1183a37c406c8d3715ce003c0ee90e91ce23bfc6528e9b1d62373c6058d0f242e0d4473f4ca5928632927e4c1951bbe4b626cad11d1cfd4cde0ca8c0b266e410a8c5cb6f23154c766b58fa715f22bec78d8b4d1dae2c4c5848f55225e34d466b8b2b266a49946f88c1d263a2e342cb90b30a421fac6038f9918e602fc6ca8d6b1656165c859815516de4c8a6cacbeb04b639fc8b88195181649748218d9515ce3ff492b884d1da945c673f8de51b8231cc59d8f771ce226a48b9907aa63b2be457d8f1b24ca30746b58fa7169a3b5c66b8b2b1aee4c7460e8af9017e35c48b88beaa63b3e646d28d9b16e2301c0a783310a42224487290b72222359c582910d1c260ee476a8ffd1c4a4c8c5f58c6f263a0f5c01b8b8717a2362c75c847d17894c766e08dbd1aee37c457c925d170e377c0ca8d8b25b2363c3be931d1cb6020c8134c0796e2366c5c2914aa2e32dbc8c5d11d1cfd35c6639863b1bca39fc9698d7d032a4cde3ba81dd218a399c8a18e42a66b2ce499a508982aa39e27dfc171110a369a847cd6f165a423c7f28aa9216621147df508f9ade2cb40f48add211d4cd699a90691d2a3eb27cecb411f39458673e8b2b15e640e47f2811715ba458485d9088a66331b46f28ccd0a9a4cc40048f1c9983263444289df20313de644290189ceb41a47768ecf1cea3b2a5adce7d0b7e36945be8b57207217145ad8cc11ef14c8e6cf8e78a66b4cd45898b091eaa44bc77c932315ea3ee473f8b1316123d548978ef915f22bec78d92651f4e2d3476b8d3519ae4cdc6108db91be23c648358fa71dae2c4c584912f1df22be469a8de70dce2f445ec8bdd17c235c45c18b89170a4b8c3738de718422dcc6dc8f191c0a2cac57c8af3231630fc92e87192652360c6b98ed5142a495c8b8916d030e1f842bd90c723063c5c6a1901f180e30046b28225030649b47808fc91aae4cac5b68bbf17823b841b6904f0b8231d48178dd91a9d35c65f58dc1134631b47d1931d1e0e35c48378c0f2372350c7cb818721d2446299bcf991eba2fac8a0923ea66b3d545898b09225e3be457d8f1b1e554cce014907ea6633c547b58e9b00524412997cb0502aa34628fbce43239b00245708f151ed63a6c01490f49c9b165c5958bc11c9948ae2cb8b2b1ae617342858d67239a48aa653cb1316123d548978ef915f63c6c79552a3984236e450a92a31d1933061988b8916d13cae8328f591a054bf661092fca30b385c57c87931552436c5828ed51aca3d3480e8e070e324b1c92e4b059656002c6b990b29abf2dcc08b8d5ea3eb36945958d77177e214c7db852122a547fe52b91fea62337049888dc99d3600a4766523f934637ac6e08af924ca30845b98db91be23e9c5a68ed71e32419474c8b2b161248fc6e08c2116e637c478c8b2b0f262aa486d90b31b0635cc76a8a151a362db45df8bc1170a3b848a58c711c0e372291fcb4b170e464498b923f1e32271413d91eb23fe2e3291fcfe50a8a47ac41e923f23ea2c148b8916f181e1c644428225230a35c489b8b8d1daa3cac6388d731982329c2cb8b29169a3c645f08b41167209ec69c9087177e2f046858ef71d8241b477551ff910a2c125a5c4c116953726591916aa283268c6f58c2116e636e45958af91c262b742cb800b1aca3b5450a92a71c0e3f943c990db258e497438c8195203a061c1b28e5b220e442481391411b9234927aecb7315f249946dc8b4d1e32419474c8e0516562bcc6cc8fb51eba2e145c49191187e4ca492e8d731bc21c6476a932d262e495c0c3901f1aca089413d927323d647fc7f253179c0e47dc98b532d8f26436470a4f5d9b322dcc4a484c122963d745a54fb59b3236945b98b2b1aee0b5c5c48fb4a65735dc7da53299656422c9948a3109994ca686c858100422e9c8b352fd9daa359497e523382e230846dc8b2b15f2422c6b390d90d32346492e87191a8623040c38ef124ae45f476a8351201e3f3c7128e2d1e7a36148a8518b8f262aa486c90b31b062e2a971c6e71bce30842cb800b171a3b546b2817125f93d565938b0f1e364772593c20d0c6a419c7af8f6d159e3c6c9408b0ca6472bec78d906526464c645a68e7f15f22bec78d8b2715ea3ee45898b09225e34d48328f5516e6447466b4f559eaa3b6c99092649eab3e9c76b8cd71ad62bec78d8b2b15f23d549258beb25c616fc8c58df11842370455480611f3242cc8868c6d1bca165c0059233171a3b5492e85411b7a06549888b3aa6473d6499153278b2e359a992ce2d1d354c8e98c8d02a63b1df47388f1521d236cc842531fa04e)) (q (ReplayFast.packedGroup 6 0x3d463c9931521b6462a858cc711bd632ec5c281570bae3a6c3be8ebd091a0c648588d511f9a3b5471a8cb30a16454c77e90db1ea21b147128fe8998f2dcc78c8b2b15f24cb498b533198f235640048f3926622c8a5c7cb2b0b2e2dcc84590d925d537260b8853b00122b8478a8d5d1e923722791ce5b213605c470b8de70a762cac61b865f227e330c7918c8d192a36544c688851d5e1c9476a9041160a40345548d5f17753c8e5c78f229987330c6638e0c9e4738d472d8d0b16e62e6c88a9337173247a477590a91e463bdc66e8cdf177e064c2048e8d1fde3b545828a1ca30f335c5b9917315f63c6c8b48fad169a3c64832923b15f23d7c5678b2b1aee30ac6878e0721562ce45c48b832322354c6b5911d134e18fc98a8edb23d63e646af8dc118f231b46f28d57026a461c5a68f1923de326c7925187919a3c242cb908b21c22db45df92bf152a3c740048f39230e440c998c52307ee414a8f7cbe117ba2f645e8906b22323bf499891ee9dfb2f645e88efc9da337946368e431da200246078f15167542ae893924b0d5e42aa687cafb1e362cac8478d531ad64c5498d8fe4a2e745cc593cf9d1d2a3eb48348b1316122ce49408ef916022c9c89751b7965646da7adcbc1212147de63691f69bbb31cc6ee8f5b1a6d4a8e92b818702e24a8c6e88f4ca2e745cc68753338a524cca8b9cb4d1a5e3b5a606cac313a2429a98ecdc11cfe14a460f863b18f231cc98e8fcb181a302c59d83ad1d7a39c4246917320f632f43908f63033e3f3a7eccbbf16ea3f62833c421209d40966fc90249a1f3eb48348b3915f63c6c98c8f2b1a1e3eb48348af90de6104c7678afb1da618d48338f5f159e4cd45998b1316122ce498c912f1a6a3c6c9328b4d1eaa335c7cb8f9923fe2fac637932f1d7e2e328ffc1591c293e5e6398f969a1f3eb48348b3915f63c6c98c8f2b1f5a41a459c931915ea3ee457c8afb1e36499437984131d9e3b4c31a90671ebe2b3c99a8b33169a3c645898b09225e34d466b8b2b1eaa037c0ac87a51a0e2dcc6878f9923fe2cac7038af914f62dcc6b88beb1cfe45048b151ffa3fe2e3413d8597261a33dc7f28d391daa15145e18bd91c2a2fac4d18deb1cfe308450a92a71c4a08940a48ff323d60f948d251ff9aee2cac5b98da51e2636e46f88fa715f229ec3d281711cfe30848ff8b2b15f205649838fb5210d47fe5f58deb23fe4b1c2a293111b2a4cdc88a8c711dd62e248cc52c79bd605c470b8b7316562be496392a124ba2eec38c8ea3032a230478a8b11226e37fc0148fdaa333486c8488bbf1ded3f6e7ed89c51d9946de13d8fe4a2c729ec8438b852317360c8a552a196e6045c9504d719b322e148a54d0f96e62be49328db91be22d345958d7702b21b9c73f92e3184233dc8438ed51b0e28548b58b8921222db46878d831715343e5f58dc118da2c8a99acfad20d22ce457d8f1b26323cac7d6906916262c2459c9319225e34d457c8afb1e362d3466b8f5522362e3457a8d07266a3ee431d9265183a37c478c8b2b1aee29ec0ac86492456343c59c8af915f63c6c5a68cd71eaa446c5c68b1316124c648978d3524ca35c48c58bea9a1f3e646d28d9b16e2301c0ba8b8517122f445ec9091178238545f58dc11a1e3d1c63791a11afa39fa915caf916722bec78d92651c0e02fc6038f98a66b3eb48348b3926322bec78d8f2b1ad62cac8438d7716e62e245c1909105ae39fa7aacf5516724cd27aace951f5a41a459c8b1316123d546b6d12f1df149666cc92589f6731cc63c8fb29eb739447215335969a4cd48348fad1a5e3b5a912cbbf0fc648927d1ce7f1b8231bc7d14fb39cfe307c8b8931d1816410a978cc1d1be24bc48194dd99a2245da844c5971ad62cac5b78d9f21664222866d12f1a694cce7e5800f1cc639c4758819f26654c9e6b58b2b264d4c766f28c791b821dd400791a11ce23d8c4699138a66b2bec99a8f551e363caa77ecccb1dfa46e28f4cb99222a4cdc8f45335a66a2c4c5848f55225e34d498e87bd1f4e2be457d8f1b169a3b5c78c8d0719ae499460e831b219a4c7457c8afb1e36499499a8b1316123d548978d351f4e2d3476b8d0719ae4cbc6ec8beaa19b2e3475f8b6b18de31cc63b8e7f17d63e646cc90cd1f6636646dc831b183a1ef419c873b0c82355c8be81871d4649746b68f5a9f6741241798d571f6620f450a8ed524563d6a7d9cd991b720c6c60e92ff22fa37842bd879b24ba3ecc6b68e3522c63d6a871c46722a2438c32191b6a42f2efc33280431fd93d6e6ca8f5a9d7f2be457d8f1b24ca0c6c60e87bd1f4e2d3476b8cd71f2e3e6475f8db9063630743de92170636466473f8dcd25f5485e90b86411cfd3afe8198e7f1c072be49328db915ce45f4713800f1aba37c47028a15009e3b547018beb1b823afa7cbcdb906361ef46f38f971bce36e418d8c1d0f7a466490b86411cfd3e5e8198775001e07748628d5d1cce3a8c8a18e42a33336e418d8c1d0f7a30246a18e7f2332061a997c31b183a37c43de8dc118de37ac73f92fb25fe35f402792f99d7e2b9a6ecc31b183a1ef478c8afb1e363e9c57c8dd91b720c6c60e8c7325f239fa6eccf99219a39fc2949049181a37646e88de1254649749978ed49bb314a45b78e17063630743de92ff25fa389c0058d7324653d6e68591151736) (ReplayFast.packedGroup 6 0x3c648b48b2b1aee366c9098e0702ea410c8f5877515ce077419c8f93218e460c72d8e9725a23bf46b5910e9dfb224484a914d16da2efc71a8c6b257e37cc82c8cb31dfa336a85bcd53043e2f3c7048195224a364485b91592312452c10b8fbca37338f48dc875d1ded457e73f8c1f18f2050485dd2f920854b462cb800b25a22e3285acdcb1d35424e73f8bd917a22e0c5c48b85165635dc6cc911d21262e245c28af3029e42d485d8581079600840d0915ea127452c8a687811f7a140486c90e1177e437a58ec14118e631e473f8c1f15f230ac9258ebb17062e2426f923b1ebe2b3c5958d7715e644746a987bd1bce48d4821919d0cbe1dd40ee8dd7224a460c6c98b1d18d62db484950df9b32452c8a687811f7a140486f8f8b1c9142de579814f006e4562872c33122223852909cb711b3635ac5e88b8317122e1c5c28b2b1aee2bcc9579213029e0cc4290889121ca42dc85e8b69160a362c8868bc1178a41347fe915b022a00dc75c52119b3635ac5e88b8317122e1c5c28b2b1aee381c28392af23d60cc4290889121ca48445b48d8b221a2f046208bc4a3eb45cc61a8c33263244bc69a8afb1e3647d479551e9973647a27a8cb851e322cac57c8e071ea24c5a8e5cefd21e94c6659c9318a3eb2ce48fa917324762be47af8acf1cd6472c73f917324762be47af8acf15f63c6c66b8b2b1856492c5c18b731aee2e2484882d7230e354c29d85c517822efc5f08b8514f605643d29169169a3c648328d070c9233dc6af90871fca3f5476a8d571aea360c7038dff266e2e0c5958d771712424416b90871aea45a46ab853b16da419463c8de717b634f299bcf990a8a453471a8e151db6268c6f58d4311823b0c2919055222a4cdc6ca8f471dd6486c827500f94f61e945958afb1c0e18047f28f990732497c8a5504f9a2644b41bf8ef6a0ab04d411290549a7b3b6c6e089a318da350c46083651e2a34f45918e67167605dc1698e431826315482752779aae3b545c68d65177605c47a682c124ed461e6b59086a3eb2bec78d9173186630d48fa917324762be47af8acf1cd6472c8c38e7ea3eb34d48ee912ea30f45cc57d8f1b22d2335c8c38b3923ea403c66b917315f63c6c8b49187167247d457c8c2b24963aec5c18b890a762dcc7d68b4d1e3241945958b5118f2379c799903f138a439c5a88b4d1e3245a47d6853b15f230ac9258ebb207e379c5f08bd917a2419461b817118ce379c5c18b89170a38145b98b4d1e322cac6bb8af3187e449432f911306ca399c79f913f18ea38d495f8bbf1f6e287490b4c679db6319c95f8c6d1c2e271429d8b7322d22d345958bbf1a36357c7ea8dff2192382485850e79e12165c87385971bce2be4615924b1d762e0c5c48b850a7638145b98b4d1e322cac5798c37187e39349948cc7224a35d46c18fd50cbe4cac6ff8b6d177e4afc63a8e430eda2b841d08f391aba3ab481d8d4319863014836913119d5439e76d8dc1134631b487389a3138a2dcc5958d77177e346c8708fb71abe0c9c1fd908b143a2ee46ba85491a86275446093251fd9439e95f8cbb1e0e357c7ea8d571bfe0db487388c106ca3c5469e8b231cce3a6c68b82d31e3a02246099050a1cf165c5958d431b4e35d46dd8e2521ce3b54206906f22a93cce6f3917315f230ac9258ebb0a7638145b991691f5a2d348328af31a0e335c7998af91856492c75d8e0516e62d3478c916916562bcc7058c3f224a331c7f291b7138a2e3432f91910a7647ac7df88c1030e0d9477890ff220e399c79f8c751e453cce76d89a318da3ccc66e89c51346379c5b98b4d22d2381478c8b2b1fca2aa468d8b05177e3b5495f81570bae3cba66ecf0919ba46da799cde723223eb478c8b2b23d63ccc8c891eb18da37046f38c790a7637247df91ef1e7e061c76190e918aa148c1fb8cc09e673c248db8aa91a362c145df8ed51e664afa807cf9923222e145b98b4d1e322cac8078af91856492c75d853b16e645a47d68b4d1e3241945958b51186e49cc76d89a31bd6426c784827b0b2e34e45df92bf18e23c1c6af8fd51aae37fc09a8eaf11820d944db8f15221240ec68b81951c1e1852807d1eb138a15147a88fe49d5f350c6d38d751c4a0d748738d1f081a05947f8509b8a762dcc5958fbf1182061c778909b1cb63abc76a8d73262a357c6ab8135201d49ce57c8c2b24963aec5c48b850a7638145b98fad16562bcc61f8d99198e44946af8de11aae04d48078f090b2e49cc994914d1aea35cc71a8ed5044a407c7459054a01f23340b888851f7e04a44608ec31de2148c8078351203141be5d48ff09e0f268c7028af319b94c9678a932498cf31b465d81570bae319c74d817f1d7a39c4783831920de3f3465992aaa2273d346a18ed51aea002c994503f9c2246445c18b89170a38145b98b2b1aee40fc8f582170a0204ec85a90e122262db45df82d70b8a4afc63a8899152a35640048ae11d6635746a890591f7e38b47178f0900422ed47f04cdd8e664c546ba8d831a86230478a8d171c1206548ac9124a1632e0c5c48b85165635dc5df8fb712762a740104f33844a16ec44c8f32998f1e4c98a90d91b0639e28facafb1e362be4615924b23222e245c2931916e63eb45a68f1920ca3a6457b8b511c0e18044b88f9923d627148fa92bf198e3b6c8588f09236e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e746838cd7265e3c2470185971f5a41a457d8f1b169a3c645898b09263244bc69a8af9167249945958d7719a2334c6b5932721160cc49158fb30b2e2cac6b590b302aa2dbc9754fb397d631bc12d8fb31f3236945b88c0702ea2e248c890e11b2a2db441e833925e1380e59987bd06364c247cc8e03170a2dc46d2831b0f7a165c5a68f19165635dc6cc8bb715f244449838d66976f0cc48a6914b1c6a1e045db931d1ae63b5492b8ae7160e462c19c82252575380e5f58dc118de4bec7019032a63b165c59590b302aa39e2997d1731f5a41a4593931915ea3a547dc8afb1e362c4c584912f1a6a2be459c926519ae3e7431d932f0a522c4c5849173164e4c648978d350c76335c57c8b3915f63c6c9328c1d1be23344669931d164e335c5b7911ca63b2fac6e08c6f263a3e647db8e071afa003c97c91a1239243d446992b69f6f2c9c5b88da51ad6335c5958d77180e0cc42908d6705ae2e247db532f96664cbc18d930917d64a8c7cc8ed5160a055470a4e959d2a39fa8c5cd0b222a365477d8ef6a1b7165c59591b70f262aa486d918b21653a5666b8b271f5a3a54784906922e64c6457d8f1b1f3a341c9908b33247e33dc76a8f2b15f22ce457d8f1b24ca285459592191b06361c0ac87a51b72308413d8b4d1e3241ac6f88b1316124c648978d351aee33446698b731fca3c4c703911924ae45ac0c3876d0b422e245e88bdd243642445b68bbf23d22dcc57c8cd11992379c9828c6d18ea2fac79d8b6522a234647968e2d24ba04646fc8149205547a67cc8cc523d22fac6e089a31bd62c8c8058c71194d48fe5938fad20d22bec78d93191e563eb483491731f3a4c845998cd7164e3a54784859716262c2498c912f1a6a2bec78d8af9167248fc57c92651b7230846f886e722c62be493286e716e6165c5a68f191c9a2e145c493291b0635cc8718ed51dc2495c0488c750eda35628b1d16317d548fe7cc923f1eba2faa653cef72229458e6e08c6d260a00243b68b23239245f2990ccd7164e3eb474a8f0920d24c6457d8f1b165648b47958b1316122c9c98c912f1a6a2be459c8afb1e3649945a68cd716e64c8274ace7f19ae2c9c74a8cf71daa1e947d6906916262c2498c912f1a6a2be459c8afb1e3649945958f9d22c63a547d69069164e4c6457d8f1b19ae2cac6bb918705ae2e245c1909116e63caa8b1cb332546381c3738f9916fa458c56e8fe49d2b39fc70b8fad20d22c9c57d8f1b20ca3a645898b0922e64c648978d3515f22ce49328b4d1f3a335c74a8b3302e2329c5b991f522e63eb48348b391f3a3a545998ca716e62c9c57c8afb1e3649946dc8b1316124c648978d3502e233446698cd7239a3eb48348b391f3a3a545998ca716e62c4c5848b27263244bc69a81711c2e2be457d8f1b24ca2d3466b8b2b1eba3e6437392e31bce4bf46b98b051552357c5ab8bbb1c3a07a491951cd97d637ac8e68f99247e2d2c00591851daa23040c389b7142a3c5472d8f6b1d1a344c7b151f5a32247d47d69069164e2bec78d8af923222e245c28b7319ae2d3478c90651d322c4c5849319225e34d459c926516563d746638f99262e4b8c6f392fd1ae64ca28facbeb1bd647347cc923f1ea2002c97e51cd9bd6334466986e718da47349824e959f5a41a45898b09164e4c648978d3515f22ce457d8f1b24ca2d348328cd71d2a3d645b99321a64244745f54e95964e3eb483493191a0545ce8b990691d2a3eb28b9d173186630d48fa8ef9225e2d4486f8b0f1e362ce48ed50dfa2e630cc61a91f51df244bc91d8f5f159e39ac5868f1b23732ce47b651f5a3ea41a48b48faca3d32dcc73c4e199a22350a6d9d08705ae4242989ce7d165635dc98951619b4a39f45958d771ad64584989c79315522e2498990e0998b27142a28fe4a2c335ac31f9160a17f22646a84fd3822e21cc6af8fd3217e1cca8facb3923e9351e12d8c6f1b8239fc60f84df185631e40a08de51a8e457c82188d31962472465e872119762b9c00781dd1f0e43d472d8d5d1ce243bc7338cc51b663a6c78e8e390e0e343472e8e189b2b36548f450bb9cfe37cc65f92f895e7087c6e68dd7233937760a0865f1bb944566ca8eeb222947d698c8afb1e363cac8b98afb1e362be4615924b17b239045e88c3518664c648978d3523ea137c5a68f1920ca30dc73f8c1f15e642ec5b58b7116ea2dbc7cc8edb0282370412d904322be07746588cbf197646e466d50bb94f6056473f8c1f15f63c6c57c8c2b24962e0c5c48c3518664c648978d3509be419491d8f5f159e335c5958d7721222db45df90bb1cfe2bec78d8bd917a22e147008c3518664c648978d3516a2447458e90df1f3142ee76d8dc118de096c85d8e7f17062e245958d7721220b5c6b59086a177354c10f8deb233a410c6e992f895e747d473f8c1f22e62bec78d8af91856492c61a8c33263244bc69a84df169a3c648328af316d62dc45ba8b6f1f324afc76d8c79028232ec6e0825b21752bce8b98afb1e362be4615924b1d7647d473f8c1f170a30d46199319225e34d426f8e0120ca48ec7af8acf15e62d4461b8cd7212639fc60f8af91856492c26f8b4d1e32419463c8c7302822c7476d8dc104b645c482188d315ce003c8d090e92395424e7cc90931db631bc85b825b18de37048c88e7f183e2e0c5c48b85169a) (ReplayFast.packedGroup 6 0x45cc6a4908919ae4c4c7cc91731a923c6c7d38e05232e335c6988c211a1e3eec5bc911c964f45cc6a48f1b20ca3a6442f8acf1ad6335c5958d7717ee2fc469a919717f62c9c7358aff16e62e245c18db323b92c9e8b98d491e36419474c885f159e2fdc5f88d3517f62d6c8b98d49164e2dcc8b98d491e363e9c8448e05232e335c6988c211a1e44747dd4b279f3218fc5934d0f9946327c6f28c6d23be4b9496b908100123da2844d0891a1e41a47d68d2f1dad343e7038e051a1e45cc6a48f1b19ae381c8328e9910be2b3c6b58b2b17ee2fc469a8bfb16724a0457f8b73262a4c6a844d08920d23eb46978ed6a11345cc6a48b151e3641948448c2b1ab542268b98d491e3641948cb911f1c95356e7ac9160961f419458a8edb22c32ce49254b5b95fe2ce494053139b4a35ac5958d7716fa4c4c5ad9160a23f3d6488f4b2796e2381468791731a923c6c8328e9910be2b3c6b58cd716562fdc5f88d3517f62ce49408b2716e235ac98a4b27a6362bfa687d1731a923c6c8328e9910be2b3c5fb8bf11a6a2fec66b8e6b15fe2dcc687531ba6363f928b9d17319aa2c9c5a68ed6a31336448c44af595ce2c1a855ca2123cd2c9e91d8fad20d22c4c5848b2718562d448558fad20d24c6457d8f1b15ea3caa855cef9225e42ac78d8b0f161a3d7c6ad50ab9672476a8cece7f197631dc73f8c1f043e2bcc97c8dcb1ba6467257acfad20d22c4c5849173263244bc69a8b2715ea42ac7dc8afb1e36335c5958af7211238147298fad20d22c4c5849319225e34d43de84df18e6231491a8c6918ca457a729cf991ca63f4c8728d6f1e121ef410f84df1c2e39fc60f85292092003c6ae8d0d1aca2c140aa8e149e133c242cb90b302aa3852844cfad20d22bec78d8af91da23eb48348afb21123e646cd8b711b4a35ac5898b0922e64c648978d35164e2bd48558fb909be3c6c5a68f1919ae2cac6bb8b5117ca33446698d07170a2e245ee8be126662dc488e8e7ea6673f4c6379333170a381c90892af14f64642999d33304b63c242cb922d264e443c8c88331212a3c7c909914d16da2efc5e08eeb02ea38d495f8ec1222a206c1bf9044a1cb2d445c28b711b3243948a6914b0f023ef428090d91c29394e3de821f09be33446698dc118de37ac73f8c1f1ca6410c8ce88d315ce374c8d091aca6672f445c28d9b1cfe18ec6378b71183e14a47e59333001e07746e58e71194a3a6a844ccd722e63eb4593906926322bd48558fb9167241a45898b09263244bc69a8afb1e3642246688141118a334c8fb8fd316de2c72844cf092112351c7e950ab9cfe2c9c7d6906916262c248b99319225e34d457c8afb1e36335c68390ab1da214ec5b98b4d1e3241ac5958b5118563344669864924e63e947e98deb223245cc7d6906926322bec78d8fa51fa649cc5938b13161244bc69a8af919ae341c8558ed10a762d346688cd3118a180463691f7260a3c2400483a11c523c5481d8c0b1a2d44667cc908f24963aec5c28be1243644647a88d3917ba37ac59587a51e0e346c8c88c71177e3cea69ccd5f198a355c69c8e1721362dcc78c8b2b1abe331493b8d9519ee464269ccf0904f6165c69c8b6d177e2f047578a7b19ee48649658ed51b06350c8a688c11d8638d42919055222a413c7a34eaf9bd63c6466a9191257e36545118c7106da204c75790591d2e0d927a8cb89170a423c6d28afb1e36419474c8b2b1aee2d447a89191201e42427d2d27322e62be47d6906915f63c6c66b8d07164e42ac7688b73169a3c645898b09263244bc69a8fa521b649cc5938fad20d22c4c5849173263244bc69a8af915f63c6c66b8d0721563b445a68fa5118a18047b38de70c02231429d8b7316562e145c48cc72226357c4db8d570fba293481d4f679e1209ec2cb8e291ece35bc5c74f678a762dcc57d8f1b16562be47b38b851712331c9948fd51aea37fc83c8ea2a1b73e6484790db171a366429d8b731f5a41a457d8f1b16562be47b38aab1bc22e145c490e5265a452c6af8e071aae444c3ee8a4d20f3357483c5273a2e62be47d6906915f63c6c66b8d07164e42ac7688b73169a3c645898b09263244bc69a817113463c247e99273164e45cc57c8fad20d22bec78d8cd71a0e42ac768860116262c2498c912f1a6a300460188c5169a05c47848e2920f23ab46028de720760e8489f8ce1206a3e947b38d6f171d49ce7cc90db211f10f484750db96e63eb48348afb1e362e1486d8e070a8a49cc69f4fd3a0ca3b6c6814f679856492c7b38eba9c532dcc5958cd51c521b7c5268d1f1aae092c6af8fd3036a346a768d23b1ebe2b3c59c8d52a1572dcc7d6906915f63c6c5a68f1916262c2498c912f1a6a419491d8af91ebe2b3c5958c2b19a2334c7028d6b1a1e381c85589a70c7e3e6498a88c51abe44746ab8edb0fba293463691f71bca3c247b492190742464481d8d9518063b42593cb271cfd4cce2948c6f1b824ccc7e588d326152c9e5938fad20d22bec78d93191e56335c5938e0319ee3b540ac8fad20d24c6457a8e951f722c4c584912f1a6a2be459c8afb1e3649945958f9d265e3c2490c922d16661ef418d930724ae2fac5738dc118de4bec8194e03964e3eb48348afb1e364c647958b2715f245cc7d6906916722bec78d926526322bd474a8fb9183a2c4c584912f1a6a)) (q (ReplayFast.packedGroup 6 0x465c7258b451692307453d870b18de31645b88b85170e4abc70381752382036495b8f7701e2377c76a8f6519ee48143cb52dd9cfa14a496e91c102ea2e148ab8e3520962d1a96acb8d223e465c7258b451692446c3cb8d9b01be29ec385889d048231bc8de8ca318ba315c64f8c5918b62fc45b88b85170e2e2490d92af229a481470381751eca47046ef8e7f18620ce496a4cf3a2e63c648de8ca31736464478f52dd983a31bc96e52dba5a639fa5adcb5b22e64b6c6158d49186e3b5c7d690691e362c3c8cb9199231e2c546158d5b02b22dbc6794b5ba2e64b6c6a48c371dae3eb48348f1b23ba465a7ddd18f22e6465c6a48edb1f7630ec6228f1a9a63352478d8d30a5b74b6c83491691f594b6e8c78e9910be2b3c8b991971c96352478d8b331f76447c96d91dd232d3d968928b411ec94b863be8e7115c24b82673cd9119cd2f1e54590a2a0bb2f1c82e4bf7969a45cc5fb8bf11a6a352458a8bfb19ae2d6c8c78e9910be2b3c9408c3718563b5c7d690691e3639ac5a48aff168a1e5c6bf91c31afe2d6c8b9928116922c546158b450f2e2fdc5f88d3517f6463c74c885f159e39ac57f8d0b250245cc61b8ed71f5a41a46a48f1b232e1e948ee4d0b9a162dcc7ac8b392495342e8b98c2b231e2c546ad9173186e3b5c7d6906919ae2ca478c8d5f1ee2355c70e89c504f6064c5c68d0b113a3cfc59c85f1162a30ac6a48f1b24963aec8928b8517122b441e54d0b9bce18048de8b991946342c71f8ef71736470478f8a95026a22147418d08a3873e648e18b7d1c0a30ac5a28b29186e3b5c78c91bd232e328c62c85f123be33146af8f712072355c70e827b0326381c5c68d0723ba486c8e081591dee04d44429089161e37ac5428c710bae3c3c7c7877d1d7a3c5484e8523118240648108f4d19be0d4470f51c396723d6492551dfa32e1e948ee4f3f9bce18048de8b991946327c32f8f411e9e0e8479f913f18ea3bdc67f8b9b24f647028d8cd93236135fe5ad91731a924a0461b8ed71f5a41a478d8b4918562d143cb8cd717ee2fc469a8bfb231e3a6442f8acf1cd62bfc5949197233235fc8b99281231e477c66b91731e322d6c9408c371dae35247d690691e362fdc5f88d3517f6463c74c885f159e39ac57f91c3232e30ac8cc8b49162a2d143cb8b29237a328c5b985f11ee23e1481c81932496381c75d8b85170e477490d81590e163bdc96f920518ea2c3c89292d71bca197c77951df967230ac58a8f59249535fe7cc8b7d0c7e35fc8cb87a523b935fe81c85f11cfa2e145c48d7f23b9423e75d924aa387465c3d291dc9a6334c48cb5281a2e6463c74c885f25023d2c8cb4b27a32e2c9c7558e8f166a2cdc3cb4b27967a2cfc3cb5281a31e3a6442f8acf16b645cc5fb8bf11a6a35245fd8cd718622d3c76b8fad20d23c6c9408b49168a2bfc3cb8b272386423c8cb8e4b223e1e945948f19237a3dc44e2827b03262e348ef8c311732327c67f8c7521ae39fa8efcb9b238239fc6188ca321ae49c463a927b1ded423e7cc908f16521e945be8cc51e323dc413d8b8d170a2e2468391c123be39fa847d197223e392a8e1cb2714f645cc5fb8bf11a6a2fec8c78e9910be2b3c5a78c311dae3eb4834928115fe352459991c31f32366c5be863f170a452a6bfcb7d14f61e945948fe5229617146bf508996fa36648f051df94f617149388d7f1c6a4532593d17318623b5c7d690691a923c6c8ee9196a31f45cc6a490651e3641a47d68d2f1dad349e8b98f19237a465c6a48ca317363c7c6938ed71f5a41a478d8d30a387335c5ad91731e32465c7258d4918622d3c76b8fad20d23c6c5a48b4523861e5c8c7911f1652465c59387a502b23dc496f89c51f7631b496b8de50012477c9709088964f47748cb51b191de453a970cc311946327c40192e096b72d6c83491691f592d6e8b98d491e362d6c8d89173232e2c9c6a48f1b16b630ac8cc8bf717e234d45fd90651d32217c5678e6b15fe39fc5b98c2b1f4e3b5c8b98d491e36335c5958d771e3246f48cb8b151946423c76b8f191bb646f2847cf991b4a423c9258ebb170a2e2468391dd243642443d28159113a29ec67b8b6d177e0b5c8078d5f198a3b5477b90871aae47046dd822511323a4c6c185bb026a2c3c8a6901918e238d430e85231d663b0c82c8fb11c5e449401b8020a36330ac8328b1516723d649254ddb9bce2dcc5958d77232e328c5c48b8317a22f645ee91dd2436424478f87a519ee2db45df8d5f1daa3bdc6ab8dbb18ea0db46ed8e3d1c82231440980911ead376e63c8c5d18ae37f40bf86a91bb546668328e9910be2b3c59c912296b745cc6a48f1b20ca3a6442f8acf164e2fdc5f88d3517f62d6c8cc91731a923c6c8328e9910be2b3c59991b11cfd46668b98d491e36465c725911fa0ca447a6edcddb22ed46c65b98fa71dae45cc6a48f1b19ae2cac6bb8f19237a465c6518c5718b6324c69891b1232e2dcc5958d771e3246f465190d718ea2e245c1919923b946c67cc8da523623eec5c48d0723ba486c84886490f4a33dc5b68bbf1782331476a8ef71e8e28546388a571a9d2c9e5938e7ea113341c8e04b27964e41a47d68d2f1dad2c9e8b98d49162a3c6c593908918564c4c8328f58a6272ce49255089a2e6352478d90651d32217c5678bf717e234d45fd8b5b164e) (ReplayFast.packedGroup 6 0x231457392e52151465e8b98d491a9630dc76b8fad20d23c6c8ee9196961f2c3c6378deb1f0622d45e78f770efa3c5462689a9214623048b4cdd31a853e9e7d38b0e9a9739fc8b98d4b22d2435c7b78d491e3641a47d68ed71862349c500815919463c648de8b9917be2e6c78f8cd5199e321c6418be5231e3a6442f8bf7232e316466b86f308263de45fb8c1f22e6352c8b490d71ede352478d90691f5a3b5c6188d2714f6328c78c91bd17322f7c5cd8f1f187633546678c8719062f948c78e9910be465c62c8cd70de6104c70b834d0a523eec294834d14f6056465191bd17363c7c61e8c3b19aa333c6188e9910be36645bb92db24b24704642861d1f0e2c1c77b80431f5616047ac4fbb9f7637ac7c18f770efa381c33d8e5b238239d4923908d1d1e3aac9248f589ef32e347bc8fbb18de3e0c45a877d1ce2396c00792c32382116c92391d51fce2d74747850b0dd23aac7768e3d1b7639043528fff22f63894812924e9ef336645bb8e78a4b3465c92391d524b132166428c831ef14b6e65191bd17363c7c703867b24b2491c8e050d79cfe2f946f38bf718e60a5c63c91731a9245a478d90691f5a3b5c6188d27231e315c62c8c5b19ae307c86b8bf7183e31cc5f2829718f245cc6a491691e3641a47d68ed71862349c4888ca31e322e645ef8b9b187a321464191bd18ae316462d8cd7069a4b6c2948d7d1f7639dc5738e631c6a428c2918b6d1976330477b91c116f6010c80250d7a1ae2e347d68ed718763a6442f8f591f5a3b5c6188b6f02b239e49768d83165e2c9a86bcfbb1f4f3e0c45a8f770efa26a485151d585a2097c8ea4d319b322ddc73c5169a2e645a47d690691a6239fc8b98be517ee45a47d690691f4e352462c8cd721ae3e647bf8fbb16ee366467981591cf133ce8ee91969eff0c6c7bf50d798e6435a969d2d31cfd2f9673f8be5171a45cc58a8cf31856352461b8ed71f5a41a478d8b45232e46645a48b5117ee2d6c8c78f19237a328c66b8fcb1f3232645fa8ddf1bda2e6c78f91dd0e16446c3cb8fa123fa3aec8928b85170e48146ad4fa184823e842228bd11e592fd664c8cf3186e3b5c7d6906922e6352466b8bf716b63c6c8cb8c2b23322f947e58f99171a2c545a28b4918de463c78c91bd194631646838b9b1e3e2fd444e80df1222446c3cb92d91c0e05d48e08339170a2e245e88bd9243638f472084fb1f8e0ce46158bbf16fe1f8c5408ec71fda38d4948861d1f0e3fac51b8d5b0f16355a948d053204216ec71292911da93f1e77b8cbb14463f1c5118cbb067230ac75e8e710632003c82c8feb1ab638bc6ff8b710e813f1e8998fc71c5a3cb422292f71aae28dc4098fc11fd54b6653d8c371dae3eb483491731a92335c5fb8f1b1f963e648c78b1525b12fd68ee91969f833f0482c52f78402265c7fb52d99856356c5b892d89fd7307c2838339208d4b665c292ae993333cc61b8ed71f5a41a48b98d4919ae2fdc5ad8f1b232e30ac8cc8be51f963e6460f8b8d162a2d145a48c6f231e3c649728ae70f3632646e88ddf1bda341c96c824114f6280488d87971fd645cc58a8cf31856352461b8ed71f5a41a478d8b451692335c5f28b8d232e46645fb8f1916b63f2c7cc8c9916a2377c96c911b0f2e1c2c8c791fd1d7644945c28b87240a356a7f5cfeb25ee47045108fa09fd7307c972850d18b6315c6f98cbf220630ac58a8feb097645d471a92751ab53fae5cd8cc9237a328c8e08feb08b628845fa8fe91c4e45d27d0cfa123ce0e7c6b49125211d32666378c1f25ca1f543cd877d15ce315c62d8df3197e41ec8818c2b168a465c8cc8b491932316464991331c5a341c96c824101be446c3cb8b21197e37cc62e8c571bea41f46ba8dbf0d5245d413391c102ea42aa590ce3925ee47040ba8b20a5ef1c0c60f8507097626c48238c5320a52c8622d8a211f422c847fb52d9a3ba465a7e5cc1f171a2d145a48c371dae31bc78c8ca318ae326464f8c5918b6324c63c81411bca3f2c06f911b0f2e341c96c8c2925ee002479c8f871e2a43fc8818523226626a465d804f1c5a38e482386b7146e314c8298d57238208044cb8a211fed4b666f292e525b21db40bf8f1c9853050463c8c1f186e42a49008ae70eda3b2472189a918a2411a7e5d1dd232d4b666f28c9918b2324c972877d0eda1f548998f1d0c9a38e25f2ccf3186e3b5c5ad8f191cfe2fdc38e9173185635247d690691e36465c8cc8c3718de46f46518c57193e316462d8cd7183e4b4c7cc8d9b188e2b9c00792e5215239c45f292d91d62372c6e78dd11bda38b42eb90a31f961c8402783af18523b545e88bdd24363c7c77b91a5020e3c327e5d1dd232d311e2948c1f1afa311c7e552d3983e05049694cf3a31e3a6442f8acf22e6465c6799209166630c462252e7925e4b9a679d17319e6465c8c78e9910be3d2a679ccf317ee2d6c8b98f19232e392c6a48cd718623b5c7d690691e364b548cb8e4b18623b5c60e82b501be31bc78c8c59017e379496d8b8d1a0e447c6f280bf186231bc62c8d851b0639fc6bd8ed5109a27cc79e850b03d247047f992e123c5447e88f8b451692446c3cb80bf1862037c44e8241170a2e2473f8d7b1daa21344f9920d163e2c6459088d9174e3fd296acf991a0e4b546cd8c1d1be229ec6378c5718b2316c38e92dd0e3a))) (q (q (ReplayFast.packedGroup 6 0x1f0467a51dda3ba420a70ecc7d18f6402470e855d1d39315e62b8bf7179e41045e78ca117ca488c70e8f5e97cb486c8dd50419942010c90d91ba979f1c0c73f4c5798ae307c73f4c5798ae2f3c8208bf716ee36645f29283162e381c63b8d37001e3bfc63e8c7b1f9e38b45bb8d99244605648b252c5960634ac5ff9129258a42b2941d2c10bd64a0c9114c579942315c90d91ba98af2f3c8208bf71c22315a820ce7f1a562f3c64e8f371732410467f8bcb1d424b145ff8b03225242b470891bd24522f9458b8e0718fa2ff45fc8c7b183e47e471692e91f9e3a444428f92a3f3335c8208bcf193a3cdc5cc8cff16fe2e6c6508ee91dde47e45e58d331a3a24445df8fdf153a3b625e5cf3717362e646508c9d1dd23bbc8fc8b7f1a3a24440ac8d9900863eac5e58d23177a2ec47ef4bcb96fe347453d91f9229a24447208bcb17d2316472f5041993a2e6479b8ee91a3a2e6c5f28b171c0e32845fb9041252a49349148cfd171a307c5838ae71cde398471d8cdf256541065e78bf717ca3cdc68e8159178238b47d64bc1962e381c73f8b9198ee32ec5c84b8d9e6e34740ac8f8b1cf92f3e5e78b8d17ca336a5c6cb8d1a094936777884f0f9649326d5cbc11b55336e63c8c77162e381c5ff8ca1193a39fc60f8cbb160e4be40ee8dcd1cce3c747b4817f19b52f3e6508bcf20822fda5e7d21b23753e4e2468f9324aa3b0c5e750419a562ffc8dc904118e633ba820d0411a3a05649778b7b1eea3aa473e5041a5de3cdc6828c731cfe3dd65f28b171c0e31f464b8c7b1922307c6be8f75001e3bfc8778fcf0a2a4102977d2e91a0e3cdc960922302b23d7c3f18b151cbd3d7e5bd815922ce3d7c9778e5e9ebf24445df8bb11d8d4ba654092c11a0e3cda8decd331db63a8483291bd19dd2f965f28bf6a37b2c0c58b8d2b17fe46f2947c96f1d66358c30e928f1f01464e6fa8cb923252f965f28d071e6d2c565b7858122cd2e366838f36967f2cfc5c68fae97cb2f941a692c1162a488a793cf2725d1474679391d09aa73d7c6a94e579ebe395a78ccecd1e3148ee91d928699cb34bc67252099e4e48227a5cf271e95345669786f31a2a482c88b51bb9dee46ea857cf5f215d41ce6979072a19734bc8654eab9e4e3aaa750d23b1d4141d6697907499b734bc66d50819a5e4202842cd2f2109420e6979082a15334bc85450779a5e41da890cf5f2241347e6978d1ea14334bc85051239ebe448a76cd23b1db13b7691d8edc9e3f3c7c8dd4f939a5e3e4a58acb15185248ec7d34c2982b24baa58ad23b16de3e9e76e8d44971b2c0c6958bff166a2cf48ca4b3f960634ac5ff8b37167e4652967cb6d12d949a659592189f5b36645bb9150a37b097c1689194a4f32efc93c51c7a3763c7c9338ef7256a33f295cd2b902fe02448e34be597ca488c0ac8bf716f639e47af8d2b1b3e46f46158fac98af488c0ac8d051b32315a8c7d18f24d146f669590ad16062ffc80a4b0f97a22f648d24c59977e3f7a62bcbf7008635228c7cb03162e34ac5ff808701ee46525f2cbe51a0e3cda962cb03162e34ac5ff8a1b125e465292dcd2b17fe46e458b817519dd2f965fb8be51a892fde91d8ea11a892f9673f91bb2476328490d8ef71dba46ec6978ca117363c7c5f2922302b22c5c7038b6f229e06b45fb8f5f244634ac6158b3924b6448a5fbcbf716922d149628faf19ca33dc66b4bf79e4e3d2c69552379ebe488c6958c2b167248da973cf27162e4b9c6954be59ebe31dc58b8e071a5636346d08d9f1b3234149338f1d253e3eb659c91229daf2df459287a5230e3f9456e8cd69e2f277c78b4e658d3a3e52896cd1322594a266f68df72511497e59283711fc942fe65d90be9fbb1df489a4dab9b560c1c1dc8fdc9717056492f8b8a96cf2d9c72f8b2b2432362473252f5a5ea400277ccaff1df135ae6b59086986f06c478e4d4b9bd644d26aacd73001636b449c8d549803411c6008d369a932dec8a84b678ee205645b786d722a236146c18fdd16ce421a732c1bf1cc945ce2b78def200149d60ba92749e031b2c3958ea69fb3252c7ec4f179bd21c9478e50eba1d63c5c7808e5c9f733c2c7dc51919e4e47445cf8b39161a3c6c9324f6d96262c2459c8d35173a44bc78d8f6ca5a739fc58b8e07192e2fcc636871d183e4b4c6eecd371bba1dd48618f729dd72c5c7038bff18da37946e08c2b24421c7460e8d3703ba399c7b490bb1a413d0e6368de522fa1db47b451bb87fe19245cb8f192376465c7a18c8d1d893d0e78c91bb232e3d0c5cc8eea9ebf2b3c793cb9f1e4e48ec7af4f19969a3c62931d263232d3c9e6838f26993f3c9c5cc8c9f1dd13c9e5ff8f27232d4bd67ca85a0a01b370c65e9102a02b48ec7af9014a3b72ce45a091db173a3b4c7b75013a02626548064d1da5ea34728f6d19123d9465e5a68e7f232e24440ac91731a92352c61b8ed71f5a41a478d8be517ee087c615918f18ae316462d8cd7183e2c3c60f821f18563c648de8c5718b2316c63c8c731bce4b3c5c68fa71bce31cc60f8b151856087c6518c57193e316c6148ca325ca1db46ac8e3502fe48946254c2998524c144628ae11d5a3d046ad8d1922c12c3e7cc8b0f02b234c2596cb2d1ade48625e7cc4d1b4d477627d9022a2c3449475d9160a59f31cc60f8c371946327c1a692cf188e) (ReplayFast.packedGroup 6 0x32446ec8f19185648846998911243a10e46218d2124fa037c6998c2b244231bc58b8e0724b637947b48cd71e6e2d146998c2b244231bc5a48b171c0e4c0c8a28db6a4fb49f445a8cd726122efc6828b7f10a63fb290ec3af1222037c6838f37243a33946488dd91e3234cc615922118de3d846508f1f16922c5c7038d2b1f4637947a18d111b722d145a08eab215a40b465f91771c6a19346d18b0ea05b34847b4800921ee40b45b68e5d228a26a477592c09cbb31fc63d8e5f1e422dd439d8ec70f162d62816cc2b24423d8479b8b4918fe31ec10c887b228a14a49604fa39a0a2dfc4298fed177e335a93ecc2b1a5642b45a08eaaa2ef49f48bb4f439a6630ac9108f61162e381c5ff8f431f46348290ecc911a0e376478c8f611e6e328478f8b171c0e320463d8a151b7a48748168d0509da214c72e902f1c4a363c6fc9223161e0ebc6ce90309bb330ac9108f611a0e3cdc6508f1f1a662c5c7038c8118fe31ec41e83391bb248dc38e92c1150234ec61592211a66341c79b92370e3a4b045408dd91b7a339466b87e3176134ee8b5902d21ee13b469d8ffb177e1f8c6908f431a0a2dfc9118bb1122233947f68e5d020e1e145874bb1985634ac9118b4101be3aac95e90aca46f30ac9108339107a34cc6378f611a0e3cdc58b8e0718fe31ec69b877515ce003c0ee8f871cd239bc8be8e711cce187469d8ffb1b9e44d45df8d211c5a3da46718d051af22dfc5ac894b244624443958ec69bb320f46998c2b244231bc7b08b171c0e36e48be88b515ce4b0a627c5231a6637ac58b8e07194232748118b1b09f6313c1ec89a92106376480f50419a662c5c7038c971922352c8208e38a31f385c5e74f27962e34ac7939208a43b3d846998b171c0e28546de902d1e8613b490e8d2096072c0c6958bff231d2fde6958bff23722c5c92d912304be33ba59fcd9d2299315e5428d4a9ec330ac60e92209a3b2ca46af8b589f5b262402790529af331f463f89671c354b266998a8525913d6e6bc8f5a99f334cc6f58cf89c6f34cc6378b171c0e38da72ace551f9d34ce5a48d331a0e3cdc6508b9b1e3e3eb45878d1d1ec246ec62b8c91238e22f468292831e3134ce6838f3719422e6c78f8fad161e34cc9608b3f0dda315c9108d4517ee48dc76e4b3f967e341c79b8bf718ae498c67a8b791762453c6c68c572442351474c8d1d1ec246ec59f8d071e6e2fdc9318cf516f2364c8d8923917624794682865f1ea638b491187a51a664b045aa8b171c0e31f463d8c91253a44fc78c800906ce3bc47b8926b20112ec66a28e991b262fdc0d68edc9ea7351474c8d931a0e2cfc79b8bf718ae498c67a8b790eb2459a6c9cb3f1a0e3cdc5fb8c5724c633d45bc8cd717fa2fcc5a292231b5e33dc6728e791a0e3cdc62b922116723d847d68d3325822fdc5cd8c2b162e381c6958ca11b1a364c6cf8d992472448c68288ad0cbe25dc6dd91c7227e3d4c80f4f619a0e3cdc5fb8c5724c633d45bc8cd7177e064c021922312223b1c7b08bb122cd3d860ac92229f5b3eb40ac9222967f05649114fad9a0e3cdc5fb82091b42315c9318cf516f2454268ecca12435385e9108c2b162e2ff473d8bf31c2d2c6e58b8e07194232742919021203613ec25d90829c2f021c4d38e16a50748846158b1717fa39ec5f9854504be385a94ecb171c0e31f463d8c7514e64a7478e4b5599ae315c9108c2b162e2ff473d8bf316522d5470bd12115fd4aa665d8d5122ba055c9544d339a662fdc62b926319ea2de466b827b1652385c9418b49168a360c91185eb24d21e940ac91671f5e2c6c7ea4d339a66315c79b8d1d1f5a3f5c75085eb18ae3f5c750815919ae48846158bfd1cf62fcc76e8b3f18ae3f5c76e8f611d4205643d28cd7244230ac6958b2904f63dc45a991511b3e448a59fcaff224242bc96f8b529a673cdc68e81590f4a335c62b922118562c0c58b8d331a562ffc74c8edb225247642f5906116aa2d4c67a827b16f23f5458d91669faf48846158b03162e34ac5ff912923b241847eb90ac9f5b3cdc68e87a519ae315c9108c2b16062c5c6998d2b17fe3d847d685eb1d422cfc76c4fad98ae48846958bff23723eb46778e7f25d2379c79b8d1d02b232745cc8ee919422e6c78f8e17162e381c64b8bf321f24ba46508b9b193a2e6479b8ee91dde34744888cd718ae488458b8e0724f21f8c5df8e351a9a3b1c6ac922917ce399c72089891a4613ec93f9022a1f333fc95c8d5900122b847338eb321f243f487f8ead1aba26247d49149195e32ec62b9221162e381c64b8c911132354475b91dc995f48a474e8ea11dba32bc91c88ad0cbe40a27b0cc57160634cc5ff8f612252418467a8b7316f23b627b0cea116de3b72974cde719422e6c64e8b991e6e3ba47778d1d1222385c66b8c5724422c5c7038b6b18ea33fc97492790fc62efc71a8d4d1d8e48a45f38e411a4613ec7b087431cce33f44c4832120453eb679b8d1d02b2315c59b8ea10bd63eb259bd22118562c0c58b8d2b17fe44a48ec9061087a33d259fd12923b241845aa8cf504f63dc45968b3e96a72c5c5a99269166d410619091dda046313c6d34f318a46379c58b8e07194232744c688851e62477259bcb35166e3eba74ed22118562c0c58b8d2b17fe44a48ec90611d392f3e9108c2b162e34ac89190af1d3b)) (q (ReplayFast.packedGroup 6 0x32ec6998c71162e381c6508c9d235600243b68eb31cb64164956881321513c666488f18a4433d8465d8d3318e2335c6958bff244246e46e08b171c0e325c44c8e7b1ec222646508b9b1e3e488c53d87a5197634cc6388cd71a562ffc91091b9162e381c5cc8c7d193a32046f58b6323264cc46778b37237e3b747748b711e6e498c9608b0f19ea34746ce8d1f026a39a41a4835d215e3b8c80b4e7b9cf633bc63c8a95235600247338eb322022c8c4c4905907ee414c6718135227939ee58b8bfd1cf62fcc96953319a6637ac44c8cbb18e2335c9108dc1162e381c5ff8c97152a46ac998800909f604d462a9101227a3d5a8c9cd331bd62c5c7038ca1193a07dc45e83211aa2464c2ff928f2151347e79b8f611132488c1d78a7b1b3a39a45a68d1f003e3fe458b8e0718f616ec11290eb0472406a7fccce51b5a0f9405d8ff89cd338d45c2914ca37f328490d50af8bf20d7481052d3a5a610f450d90af15fd4b4e9108c2b162e34ac89091230c7e33d26a2cd071e6d3c666838f189ec33d84650921b23753d865cd8d2b1ec23d2c6838f371a8a2dd466b8bbf1cfe4b4c8df8d331cd21dd45b58c6f1fd628dc5ac894b0f163fba5b5ce691112341c79b8d4519ae2efc73f92d3237e498c67a8b8103262dac96492c1150231fc4668b591a3a1e2c86e879298ff341c79b8b451692498c67a92d3237e39fc7348cd703262ca43718d3317fa31fc63d8bf3160631846318c6d10f634142dd8b3719ca3b7491187a51ee233dc6d74b03960624449114b039a0e2dac73483ad1606335c79b926319ea064c5c0841d07422efc73f92d3237e2c5c7038ca1193a3bec7f687e11c6a3b1c1909023203613ec25d90a89d8f341c79b8ca11e3e34cc58b8e071c6a46ac6828107161d437686e8ec69a8b3b746a24b6b99ae341c79b926319ea064c73483a1177e3d846998b171c0e34ac5b58fd71dba488c59c8911224618fc682928b235539a666b8e7f1a0e4b4c8df8f611e6e498c63e8c7f1cd24a145b592c315024b044c68e7319ea3f5c5c08b2903263b7491187a51faa357c6ff925316b14b0e5ff91831a0e3cdc7b0928516d639a466b8e7f25a646fc9318ca11a66370458b8e0717fa327473d8bf325864a147348cd7177e39fc6838f371ec22d1496991bf169234ac63e8c7f1c022e040c98fd71dba488c59c891122463b1c7448e2f0f164b045ac898d1c354b0e57f8c1f06723a1490084fb2586335c6838f3718fa31fc3f1894b25822d6451b9066a587488c48892c319ae2efc5bf92c51d8e3b7468392d3237e3cdc717878b1af22d62961cd0518f24b0c8d580091cce3eb48814e739cfe341c96991bf1e6e2a04960898d1a662c5c7038c1f1ce61c742468e631af9460e5b0918296d7498c6998b171a5631bc6368cf51a0a18fc21e9122a50b39a48618cd7177e39fc68392d3237e3cdc9318d3318fa31fc9428b6b18de31b467a8d0503262cdc76e92230f4a24448778cd7165234cc6f58e7f1a0e4b4c8df8f371c16325c63d8bf31c5a2a04960898d110a2a1470e8f0f091a3dcc76188ad1e9143be7638e2f0f1643bc5ac52859cd2430c73f8d071e6e4b4c8df8e31250a4a644889222a5333bec7168a812582263494c4efb99ae341c79b926319ea064c5c08bbf1cfe4b4c8df8ca11e3e31f463f8ec71fda38bc77d8e3519ae39fc68392d3237e3cdc6998b171c0e46ac5708f391aba313c7988e25044a4b0467289f31fe6037c9114efb9a0a2cdc77d8edd0f4a3474877c8cd1c3704d470d52c3994232742a6844724014a166998deb162e381c64b8bf31922307c19c88b5250a4b0c7bb800f1f0e3dcc6ae8e7121de18744568d4b2082369c4f28e38a53334cc6f592989fdf341c96991bf1cfe0ce460f8f3719423c7c91189111d8e3fbc540837b25822c3c2878e369ce73cdc6998e2d150239cc9604b039e6e34cc7168a811606352a969cd071e6e498c5a48b1717fa2fcc9698cf517020d9c9118b450f4a3b7c70b8cd69dbf39f476f8bbf16522e245c190911aee3dc46d74e17a5a63a7491189111a66341c79b92831a0a37946368c79162e498c67a83671702385c5e78bbf24763b746ec8f371a6637045ff8e2d15024b04542923d1a9605dc4d48e71261d2c0e54292c0a5a74b4c58192d31cfa397c7b08d071e6e4b348b88665177e2dfc4298fed1222488a8b8cd0522e23b7492a4b039dba2c0a969cf611a0e3cdc6998d2b2446037c73f92d31cfe488c6838f37243a4b042b092cf1a0e3cdc90e92c1244624447188c8919ad4b3e5ac873b1e6e4b049668d33116a307c4888b7518de2c5c7038c7f18f634dc5738e6f153a3b1c7be92cea5a73c9c59c8b4517ee448c9698b490ac22a048a28cd6a5a74b0429492d2a2e331e469988b51bd631bc6e08b171c0e2ffc60f8cd722e226a472a915ea2e32c5c7038c791a66335c5ff917118de325c5f98ddc9cab2c8c6288ef2a43b341c73f92cd1a6622d46f58c1f19423c7c91183af18de3d8479b8b171c0e2ff45fc85291afa48f471b8ae7128638944bb9179161e33946d690311b3a341496990a0a59b34cc45a8deb18de3cdc7168a81259a4b026ecca9d1d8d3d8673f8d33185648846378f611a0e3cdc58b8e0718fa31ec6488dd91e3248743328cd6a43b48747168a81258214a438e8e551af948769118d071e6e) (ReplayFast.packedGroup 6 0x31cc78e4d0da00234347618006a36b0c6c8214e5b9cb646d28cbc37f18e2354265ccde518e232e41bf8dfb1d361df47738f9506a239fa5fecc37222d46465fe91909edb2ff47b651db97fa476a606cbfd18194c665fe9318a41f2ff49074db197fa36c2723ce47232d43c65fe90f0a22f445c8cb4ed397fa3b4a83fcbfd20fd3d8e5fe8f62a14f2ff4853510597fa4412838cbfd20e13b167629196a13f2ff484f4f1b97fa3c6a7cccbfd1f31429665f8ee6a30346048524d618f7a3ee2613ca0b1f2940d651d90349f7f14ec7df4e9f9b863a7a732ccbd1bee399274fc76d1d3e308c61390a4a1ab2ff486a4bfb805248525f8c37f2429499661a8aff1a6943566178c2d21a946a65fe8c35186643528cec4df1cfe46747404ccb99a2332c5e88bd924812e865d08bd5179a46a2856cd2d215a3ca28e8cbfd23a22c045868ed316723dbc93251c5a38a465a928cfb924a247445f88bfb15fe358275acc33185a3d2a90ad215232d401e5ea91bb17a633fa64dd1951e5234a477a8bc9986a30cc8664bd397a62f246668c9b1c8947c655691951ada3ca48f851af97fa36e46d89007235d45ce65b856f22e63ad482b4d6d986a30cc6b64f1fa32e2e6478f8c8f193648567749214a3db47b48cb4c5f98ea3542649c77b00120cbc6f48c751e3a451c8018c4910c6450a98fc957057e4c7a8cecbf1233946866e18c9323413f0e7008e311f852bce3de8c5f15e546265b89188a07b37ac637903c9f3f3e7c5a150fb98b643ea8bfcc5b16c245fa8c1cc5b23054606613918099ff33fc3244ee99dd21922752cb731d49457e639915e9c5738ac7364b918e062e428b9cdf722e54bfe60e92fea46b31cc91a4d7d983e35f28e7cb75239d30de6398c369a93119c6a4525f9702497a76bc63f1dad356e8328d5aa5d72dbc97552a196524a82754cb751d512f5e6388bd69b3f367c73c4ce796e2339a5b3c6d716cd4ae695c875ca35731b48d55187964a461a952c7cb25492cee6368b3a99df33bc8324f299e163ca2755d0611d564482928d1d1160249447254e9d96723a846948b411de93d862098eeca32f465c5fecbfd1cfd4b9e2eb8c569dcb36740cd8ee4a24742b48918eab98563aaa5fecbfd19ae4b9c6e98dcb1ec23a749108c1f1a662c5c7038c9717e6336c45a8b07233e3dda66dd2e71be637c46e58cdb1ec232ec74e9221183e34cc6378b171c0e328464b8c9d17e62fdc78c926f19b64b9c6f88bf71e3237cc7b08cbb1d3a488460f8d3318de328464e871d1fd648846998b171c0e3d8466d92e71be22fdc78c8df319763a746378ca1193a37fc51b8c4d18a2314c6e28e610b763f348548a23204218747598d451aa13f3666d92e71be22fdc78c8c53162e381c9108f611bfe28dc6268c511b8a39842dd8cbb1d3a34cc6378c970f36171c2ff9021144644f46a28fcc9fd73fac3ba8ae703ba398c9008e6f1d2e288c9228d511636389c2dd8e2d1c4a33949608d01244549be583926f1eee1dd4573800f03ba398c86192011cde43b474b8f73144613ec5e0924520b22c6c0fb85bb19d2416c2f68c7c97fb4b9c6f88f61244234cc58b8e0717fa2fe490490a1116a2bd2730cf611d3a488460f8b171c0e398491390189b8b336c9738df117ee3c646f98f612442307c6508c9d1b8a288c51a908121ee39826e2ce25244234cc38e8cdb25ce37c45fb8f191b8a37cc6e58f6118de2c5c7038ca1192e32745f992971c4e16ec88083190bfe25bc8678ebd21a642a4876922319ca4b046808e2d22663dcc7068119014a416a880ccdb25ce37c45fb8f1924422c5c7038f61252e37cc65d8e9d1a6631bc6508c97193a41646a881f7094244047178cdb25ce37c45fb8f190b764884699871d1b8a372c6748c7d219e3c4469592c51d323b7491c8b7107ae488c44e8b890e81440684091012279340615a80df169233dc4f98d011fea2cc44558faea5834b046838f3699cb33946838f369a5734ac5ff91b919b633ba6a2cd331c5a488438e92e71be234ac6a28b3916b24b0467292232246080406f92bc98fb31f464087cf0eca388a973ccdb1ec232ec74e9221183e34cc6378dc1162e381c5ff8ca118fa327464092e718563a147b08cbb2442307c6998c6f1b822c5c7038bff116a4be45834e8597ee3c64742921f25f2420c14987cf0eca0c6469b9047144613ec922871d189a41646a88b1b0b7633a40fb8e239c46416a973cf611976488460f8d3318de370458b8e0717fe482445a92f9160d482666d8f6124422c5c7038d2b24124b9c9468f1924b60b4475590aca5cf34ac5ff91b919b633ba904cd2b17fe46e466d920925ce33ba66dcf61244234cc6378b171c0e2ff45fc8cdb1ec234cc9108c6f162e381c94f92b12355336e66d88b51e4e34cc6f28c791ec232ec74e9221183e31bc6e08b171c0e2ffc72a8c791ec232ec9108c1f1a6631bc6e08bff25f1395672a90469e4f3c9c78c8a95235642843b64cdb9ec2336c9104e9da4421c0c7b05221a442341c79b5221a4423c6474e8edd24461e947b08cd724c633d4941836d1a394a0e66b926319ea2ca49108f19162e0d9c5cd8b451a562ffc8dc928319de3a7476e918f19423c7c91183af0f4a34cc7b08c7116922ff45f98cf9258234747b88daf19ee48646728d891aea360c9568e3524ce1ad41f29030a55b)))) (q (q (q (ReplayFast.packedGroup 6 0x35dc7958e7f1706447464f8f6d15f63c6c866931917c63ee46f88bf3244144767cc8b71170a366c789914d1c6a2e2490d8e61223a475c7e98d9f23762fc45c84bf39996327c6398e7f183e370412d8de517e6234c60590430eea2b9c8d090e91ec52f8e6308f6d15f63c6c5f18fd31b8239fc8c48c211be243346dc89a31bd63f747cc8c6d167645fc8be91c9214531865c18ccc967737ac4d18b3a9fbb47b46658dc11e562dcc7b68cd7165635dc6d28f131712486c73091d723762fc46388f611fb92cee0c3877d1a86303c59d4be39eda3cac5b98b8923da335c5958d771cfe2e0c5f19090a31347b47958b731eda2bec78d8cd7165635dc73f8b8323123f4c5c4909105ae2e2a5e1d1ed17062cac5c48f5aa3132e0c6668deb193e332c8f68f6d219a2bec5c18ccd1346464429d8cd716563cac5b98d771e2639fc8c48195178631846348a8b1eee44e47cc877d1e2a230470c8b8917a22f6490d8e611eb6475c67f91bb17e23e547624bc3a3da327c8c48dc11eda2bec5c191911e562dcc66b8b2b1aee2e248488f5b16da2f0c5df8ef323da332c7318f6d219a2e0c66689a319ae2cac7958b731aee3c4c5c28bd9243641ec8dd8e35167e454c8d28545117a3c7a83dcccb1b82335c73f8bd92436398467f91bb17e23b146388e9b1c86465c3be8e71087e45fc7ca8dd520f53bce7cc8c7918da197c5918ef2a31347b47318ccb1eda433457c8afb1e362e0c66689a319ae2cac7958b731aee3c4c73f9161171242447ad8bc3177e462464f91ed19ae3db45958af915f63c6c5c18d771e562dcc8b08ccd1ae62e248488e7f05ae2db486689a31b82464429d8c7918da2c8c4608d431aea421a8c4cf992312339c71a8bd92436398467f8f1f23762fc47628c711c8642fa666d1ed1e562dcc7008f6d15f63c6c66b8b2b1aee2be473f918705ae2e248484d739cc6332c8f68cd71cfe05dc6348f6d16563cac5b98d7715f62e0c78990cd13463ddc7cc8ce71c6a2e245e88bd9243639848eb8f5b19fe46ec7628e431ae53dde7b690cd1346335c5958f2b16e635dc5c18ccb23da335c73f817718d23c4c5c48bd117b2486c8488f5b19fe2efc76291bb1c8649048cb4c4d9996327c3de83391b8231bc6f58c4d1eee1dd457388d3214632f47b14f2b9eda2bec78d8f2aa3af47b46d28b7f23ad2f5618d9190a4bb2dc45c29230a2d3010c8dd4e199ba238626e5cdcb22d133fe6658c5119fe3ba2803cfcd1a312e865d08cd3200d367e7e6825b1b3e3f4a918ce63246148d63de9234a00f332c8dd90071c823bba8b0cc9f22c230ac92e4d73a32e48525e6d1ed16f239f472f8b251aee2e245c1909117c70b5c5c54f6d993e2ab47b64f2d999633f47968ccb19fa2f8c5e68d73249d3cb68d28f2d17aa3334774503396361ad41f28f88a18b3ac46098fce9c87327c638837f197a370418c85ff1d7a44d46e58dd1243e3e545458cd6a6074c0c72190c5206646d43208c0923e543163ba800f218a357475191429bfb332c67e8dfd1a263cb49278ec5179a35ce6698ee89fd730846de8fea99433c749608ca09ec337c473f917f19763d82710cd731c412cb659691ec9fa337dc3a48fd099ff33447775203a48a480a668ccd11c812e8666591bb174233fa84fcc9f185e30b484f5223993e2ce45a08c9a9e57327c8dc8f2aa583327c76e8b3916824652672cc9f1d422ce45a091f09fa7327c8dc8fd2a303332c6f68dc1192a400c2f08863215237cc8c05187993e47b48dc8ed1230e3ee258dc3af23d9491648891ec9d2f0ad48f64e6f81be47b2731ca7b23d9351638591eca04322748f64fcd82b247b2612c7a523d9308e6118c25203931268d58c49228d371664f8ecf1eda41a47658eed193e0b046e24e6197a22f646284dc59b6228546de931e98a736645bb8e78a4433cac9108fd2a48735cc5929242960f0c6c583519f9bce467a8b6ca57184245b2866cc9f2199305e64f8cf723e1305660a8c17208531466668cd31737390471e4f1fa22e391c6468ee8a14b0d448524b93972640ca668ccc919a23912651ccbb0e063542583cb071cfd327e64f8ca3243549069208f1e9997332c78f51c79736471a587cb0f1e3d468e5cd91a2a49f493c78f5179a2f23c7a95acb9b256949ee5cd927a9c8b2e6c7224f2d9e5a3c7a71ece3d1e3d3bbe5cd8eeea34b469478f4cfd973633f27b0cc21214535865568af9232a35848d9505d9b8231b483d4d7d8c7631cc6be4d159a2a41747b04f1f97361d7478f4c4d9a6e0ce473f4dff965227147f251e196e647827f5ca1522d543365898b0926324332937ce7f15ba335a808cebd091a404278cc0791f292fde3738f1c993b3e6c69a5027a28e312478e4c8f817e323a72cd0011cb2409a650cc731f71467e14b8c8e99b72ca413d8f7097e7335c73f8dc118e631e459d8f770efa39c44d4917f20f5325e5b68cbb21222dfc8dd4f8da3da29ec7c6514fa3da05645b78da1229d2c5e6588cb7242934ce6599214a48302440bf9240a44347b40ac8b6f1b3d306660c8c1521453c2e4708d50a0e72fb45f790729b7736f46dd8d2c9dcf37ec25d8ee69df32ab461a8c331df13d166ba8dbd1e8a421a60ec43f1aa139b60bb8d509ee7379463a8c8b1cfe2f5c18c8ebd1e72434c8999147137a3dca895d12b12dd2d0e2c08faa991f) (ReplayFast.packedGroup 6 0x324c6b18df51f02178484050a5a14a3e528aecdf7196e370c63a8c7922b9307665b8319183a417a928d251186a30cc64e5251a4a230bc6168c9c981b30349795301983e4c0274fcdf71d3d3f8e1f286b525363f8c67f8bb3139a3e22952c46b1976354482b864114ca4a948544c939bd211ac4b78eb31ac6324c2f09002a2bb45745e38f94a2bb37a463a8e7f19761db42e385ff0b42451c8ae9057200633b489e4c279a26309a629cc7506fe32dc979877d1e2a3af462980090632451c82b8cd719e232e48544c5382fe02448544f8d9f723e348ca4fcd9f9a314a921d24323d9305e60b91eca4c349149305069a0d23a5c68a51e19f9a4782731ce63167d30966128cdaa2a33f348a84d61993e358264bcc9723d937fe6128dfe9d3b327c74e51a9993e46a28d7cc9f235d435664f90d4a6473f349914c9b993e326a8f8cc9f23e12c567e68b149dcb398c77251d1993e47427adcf5b23d935ae6b591ec9aab3a5c6aa4b6796ce47b26d5cdab23d9332e66591c6a02b327c80a4f01a48a3c025c5cb8b23d935267e68d48a4bf309492f52b999964ae276bced723d93b4664f8ed0981b332c64f8c0c9d4b41a46128ea49fb349147ec4f139e2647b2975cfcd25d53dee7e68f7a9647327c5915269a4d247b2936cc2524d9465664f91949d533f347545097a12e47b296fcfcd25bd4abe73192aea237446c8f652b599964ad293dcccb24f5483e64f920ea5374a6c8f6521f993e487a90dcccb243536c664f8db0a45f48bc8f64c5b98b62d8465a815105722bf2722cccb1c893dc66128f709a333f3468c50f1993e43c2843d08723d933de67b91ec9ddb3bb4834508199964202842cccb210942a666590a8a0ff332c64f907ea14f332c64f90a6a20b332c64f9104a0e3327c8384f8b9f9a3e2a79acf3520d13b2e7658f1aa5f3327c97c4ef5993e3bd2893cc9f224d44a664f9128a3b3327c8ec51b3993e46ca777cccb1ddd473e92291cea13342648f65091a12247b267ecccb19f92d5e6128b569cf33f3473c4b1b96363f12810d0210041459e7e69166a2cb3f348b251539cc6454a8a6ce632299452e731914a9a8b351475c4f8996363e22737ce6f1fed3fd67378ff49fe739bc7f94ff19cde3fc27f6d2451fd93f966128fe49fc739bc7f14fe19cde3f82753d2451d4d3f7e9228fdea4eb398c8d192749e3f2e6478f4bc79cfe45fc5e34eff9ce23bfc2a090c497ab1d2473251b99ede3f4a834d0691e37327c5ce8f1b23722f547dc90cd1eda3e648c886e718c1464664f8b9d1eda3e6478d91b917aa3ee48669191170618046664f6d993e30947318ccb23da43347038f6d19ae3cac5ce8f1b23722f547dc8b73236e4a845898b09225e34d45958d771cfe36946668f13170a452c8a98d991c6a3f4c4d18b8917a22f6467d921b1cc2475c7ad8cff082646ec5f88ec518e2390c9544bd5993e2e748668bd51eda2be45ce8f1b26312f567cc80bf0282464298ccc9f219a4c646cd8ed1043e2f5298cce631e562dc48668e07170a452a866cc9f1e5639fc7b68af915f6433498c8f1b17c63ee460f8d9f0f7a4c247cc9043193e3db457d93091f324c645f18fb91e562dbc6cc8c0918ee2e149188b43193e3db457d8f2b1e362be481b8d9f23224c645f18fb9219a39fc19c883d25fe37848039160a0873f4c6e08c6f20861dd4573800f230635747388f83032a303c8b08dcb1b2243a48d08c4d21e540de7308fcd1eda3cac57d8f1b15f240dc7e68c9f19963db498c8be31f72302463b8f2b16de2bec9848f991b32383c7048fab243645a2707cc9f1cc6367c6f08f6d219a14ec98c8be31f72137c6048c7715f64c247cc8d991e562dbc3de8e7f183e383c64f8ccb1ec6367c6f08f6d219a14ec98c8be31f72137c6048c7718c62bec9848f991b321ef473f8c1f1e5638d48d18b43067241243ba8ae7001e3d3c7738d5d24023a8c5558b949c1f4534707925d16860ce48248775001e3d3c6ae8d251b8e3a8a81bcd1922c1468e66591a310a646ea5a1cfcd16de445c5d0804316853d8e64f8d9f1eda433429d931917c63ee426f8f2b15f64c247cc8d990f7a39fc60f8f6320920ce4879d25d23893d8e6658c9f1bc21dd40078f4f1ec635740378ea321e6371c81b4c099996327c7b690cd26322f8c7dc8d9f0f7a39fc60f8afb1e362be4821877515ce003c7a78d5d181214ec57990bb1b96468487492011ec640d48038f2aa06b45846f08aab00de40d2604cc9f001e35747b68f2b15f6433498c8be31f72367c3de8f1b15f246446dc8ea3200e4582821cc9f1eda433498c8be31f72367c3de8e7f183e335c60090430c8226a426f8c09232237c46dc917d22d6061c5918dcd1a854c2664f8f6d219a4c645f18fb91b3e1ef473f8c1f19ae31cc6f39235232236e49849302a46b327c6658c730f7a39fc60f84df15e648d4821915f118a1dd485d8cb12401367e64f8f6d26322f8c7dc8afb1e36433457c8ed11b3e327c7b68af915f63c6c76893192442327c7958b711eda433498c8be31f722be457d8f1b1da244748c891891996486a8c4ce6123da39fc60f8c6f09be096c8218cd716562e0c6bb8f13216a2e248eb4d9f9f3231e45f99220a16b327c0078e711b8239fc8dd8cbb17e242d497c511d9cc6327c66591ed1eda4c645f18fb915f63c6c66b8b2b219a)) (q (ReplayFast.packedGroup 6 0x32f46fb8def0dda1d245e44c53a2422c347698b011fa63a847b791d91cae2dc47dc863f255d47c658791f118a6448466b91672246332c6598fdea2472e5c8908c5322ce335c8f88b1524362c2c8b48ec5174a45725e4c69d25e930365808c0d202a2d445e48b392245459e5808edd244535ae59583b91ad545465b7915122ce2d228f8d1f1161d49860c99260a3e344846298f0523e237a46368dc118f249447a590c117fa3ee474f8ecb1c5a31e4540921b162d43065cb91212182250c56181f71d963b148748ba0a18344845808de918da494480a8f4b1b82335c8609121160237a46369251202a3d2c66b8e7f18f2315c6068bc7167a2ea2860cecb21823ee48748e4f181a446c5a48c37191632549528caa986f30dc22d8a21115639ba7efcb75177e38d454e8fde97fb44845808bab970a2e249118edd16e62e9c5d590209d3f250c5e34e4fa07a393c8cf4c379cfe307c6f48c79186e37a466b8e7f18f2457474f8ba117f930de8e29127186d371667d8dc4a3db33ec7a291eca3a33b3c8e84c9f9d9e327c8ed4ea599f63a9285ccb4521713bb667d8eec9f372d147cd4ed39d9e3b4a76dcedb20c53cd667d8f349d973b3c7654b4996922d147cf4ebba24a3aea7accf5920c53b6676c9062962f2e6473f91bb162e4292874ccd716021f8c87450c199ae2ea466b827b160243a691192611db92ea690d8b0b17512f1e6e08e7f0e3a307c2948e87226a1df41d68ebd178e2f5487490c1091a3f3c853895922752cf666b8b011f722e040c98b3d24c23b72782cb011d42488a893c009224e1db274fccbd1d3d315e4a18dc11bd231e462b86ed150a1df478a8f031e0a23040048c231e2e306460d87ff16da32c465e8cbf1c8a32f46588a851bd6429c0cf8d0319ad39163be8c571286135417491c5173248547228cfd1b524a6c55e8f211c4e4262606cb392159314e7678bed17de2ab46298e2d181a32cc73f8cd720e6314c6068cb3220a2c3a839d07321963acc87d8d511bd241dc8859001155935467968cfd1aa22d9c2798ecb18be46ea6a8ce2d18f23b148b48dc3197a31d46a881771d91400667d8ecf19ae38b467b8eed1bf2400430485eb1d954036580900c99a73bbc6698bd31c8144167678de91cfe38b45cb8ba5008617ac7659105204e31d490d9168a20b00243b68bd5220a3b1463a8ba09967010c66551a597a22f648d251059d6644147628cb31962415c5d04c0d98a638b463c8c0d18e646ac0a08bf31e3930366298e2d155a35dc66b8b2b181a31b46f28e9b1e2a47c46244bc799ae39fc3908bc6a357448458090731d3a3c549794c53955a35dc8908b0118a639fc66b8b2b235638046398c1f162a3b7458791f116722d045c48b83243637a46948f8723763bd438184df0282411c7288ca0a357314c55691211602403458a8c52a2a349a46c19150a01b4b045e68fb897532e945d48ec49f0f2dec89ccbbf2121314e63c8e7f18a6307c6398f1d1b8237945f9825b028241cc78a90fb164644e48068f8698a72ab466b8b2b1aee314c6064f879962441278ececf18e6335c73f8aad22422c047508e9d161e47c48948141167237a478e9235001234b47c3911b1afa3b2a624c00920e637946368c4898a737946368c7925132e647308b0f24364a2490a4c8d9bca31b463c8e6d1e5a33f476291bb191a314a736cdc119ae39fc9448ec5174232ec0fb8e9b0efa3af48bf90a3063239b2944cdc119ae39fc65e8ac325123a6c5e3877c981b418c66b8ea11db22c3c8f88b3917122e0c90d8b0b172e2e948ec8ec51f722dcc8488bbf175346ec8aec56f22b947c65e891f0966b379462951f1961e2f6435b864d17352bde3a48af69d9f3b3c67dccfb082530066f88c73017e46846004c9b90063c7262fccbb02ae317a5abcf0320ed4a4e63c8c1f186e2c8c00450a5983e1c0c61cd21f18714946907876d204d2cf659e912920c249426fdcdfb19ae32f46e0837f183a429490f85ff1cd9434e82b83191d663af4869907325254946928819316523f945ab8c9a972712645c951759bf645d257bcdf7197a1a7428792f4a3a72b0c638919b23a5326e3578c9a96172f645f08bd119fd41968328e9916822ce45858b411d552c2e5808c9a967b2cf45858af7166a47c2755cb391d55448659c91209fe32efc3328fec9bff2de46ff4f199a263c62895ccb71a2601e489590be9fe73fcc5d48ff0a33737dc75e8c1d1cfd375e4558ff59cde12c47fa5167835a459a655cba11d8944e689a8cab227141de5f68bef20ed40765df8b75212130467a58fb89847308c8389077182236e480e4d0393521c848084f05950a315c7829012a023404489a4e4b83ee46ea893d0e922093aee75d9063a0c6418458091271c96340a6e7cc1f0e0630028beca9524f646ea733c1dd1cce2b9c60f8c7318f220f48be8dcf1bae323c874854d088e42a2607cc711d363af418c90bf1cfd3f8e22d8fe2a4c32dd454e92609eff31bc12d8c211bd636e47bf831b181e302c8cd51798cca45e479ccbbf1fd931ae6e18cbd18d52c1e3de8b0718ee3d845734c93974246ec88b8cfd253639128dccda11b3a46e2952cde518ea39fc66b8cbb254a39fc65d8de51b8231d463c83190bfe324c75e8f3921a2487c60691352356307c42d8db4a54b4a9482b877d195a44ca649c96f1d66) (ReplayFast.packedGroup 6 0x446c72b8de70c0214ec813923515c23ee46ae9086a3a333bc7b791d1193e3a6476d8b3924362c2c80e91291d8a46ec78c8e351fc2486c5568d77165640748dd837f18e239848908b83179a15047388d4b1cfe2fbc8c34fe19d96446c7f08d531f7242e48ce5223a0ca3c147b78cd7244638d45e88bd9243649048e791baa44731e46f28c6d1b822f348908b01170a2e1c5e88bd924362c2c9118d971d8a3a6491c8e7f197a37ec73f8bcd1c662dd438a917924c2445c9498f4a9bf746ec1bf8dfb214a38f46a08f73173538f671e8f4b1d96390461289bd1692451c907876c9baf2f341f29121223611146eb8b489b2f365c01b847d1a8939c665b877d1ce2309c7768d551e3e288c4d890849e330dfc65b8c71155a415c765911b1aa637ac4d18d4b181e1df478f8d551dda3c6473f50578a82415c73f4ff39aaa3bb280ecb8317124072843c597165609ec8438ff31aea389480f4fe187ca165c59590871fc22ecc58d4ee99c6a2efc7748e35177e38cc59a8ba123763bbc93d8c93222e33248fd9032977f2efc5ba87e3148a3fb28e7cbbf239d396e2a6844717353ba67628ba125722e647744bcd979a3f3472d4bcd979a396c8f88b8323a2327c5c4921b234a466c6b691bb1f0e397c72d921b179a46948cd916916293e1e5af8b2b1f0d2f365e691211cb62c3476991f120ca3f347b74b938c762e4a5e6ce5b1f9a2ab472d912116022c3476991f117063dbc8e88c9f234a335c5e68d5b155a2cac5858b8916022dbc89c8f5b1da23b146868ecb0bd645425e6d21b1cb62d7c5c4912116022e0c5958f87237646945858fb916f22f345e18d1919ee42449918ec51d763bb45b68b8b1da237dc2b78de30292384c97a513996de4c8a72dd121161a3b4c8f88e5b1c6a44e48328f051ede335c5878c6f170a2f8490d8e61234a466c5fd8ded23762dfc8a691531b36381c7818c0c961f335c8908b0d1da647c489c90651ede396c71a8f4b1df22df45c291a5161e36048a64f03916a3c0c81e4bfb9c5a2fc45fd91bb1d962dfc6514f039e2a39c478188c1001e305289cce5b23e2335c89c91a499472efc3f18feca2732ab45958d77161e2ab45958d7722422c045868ed317063dbc5c4921b233646ec5df909116ea356a8cdcbd917a2466a5c0cb8122712c3e5c48bd117b2486c8eb91bb23371f2c4278b9a9cb7448472d8f052336335c587921b1945305660a91a720e1328e8908b0d1da647c48328f6f194638b44a18ac303ee3b2c5cc921523761f8c92f8b7f1e71328e89091671bda31bc6e091f11cc2328c8908b0d1da62e245c28e6117323ba48328f6f16e231bc71891a31c0e39fc9038e71001e49d460f8c6f067234dc38e92031d9549d688b885324ea3f646068f35116a4632903cb7118de481c7048a9d2041328e8dd8e7f194632ec18c85ff12de42948d48d631baa37cc6e9900321524604674811921a5468e6f69153255e468c6068f1f116a40f478a88c10ef6336278fcf1f1746471266cc3210cf633628cdcb0f1cb64484782919b22cd3d2e8908fb91e963ad4932519ba3e2335c8cd8ac31732398490d9214a337486c77c9121161a3b4c8328f6f16e22e0c8cd8b891eb5466e5cc8e611dd23b148908b0d1da641947b78b711bda37dc8cd8ded22422c3476990651ede39fc7328af7179217fc78f8c0d17ae49d28cdcecb170a2e2490191bb18e2466c73f91352266307470490d1204236d47178ba7175e45cc7128ff49df344845958b291df23042907ccbd241e3c647a58eed24863ee272dd1f122422c045568d771cfe335c5958e5b1f86396c8f891a51cfe335c7e98b971cfe2d5c7658aad19ae2cac6bb8b831d0e2dc4789921b19ae39b49018e4a9d0f39fc8e88be124362c2c26f8ec51d0e2b0c7368eca9fa72ab4595912116022c347698b831fa63a747b784df16e22e247ad8fde9f873b6476e8f5904b62c3c6778b3916822e2490d8d2923ae3bd48dd84df03ee3f0a721c25b18de2fbc76592032376390c6514bef84b631bc5f78bed0a521a7477f800f188e41d25abcc6f1bda3a1c4a184df16ae3a6a72dd1a5172e396a82bce4317ad497e46d925e9cb747c473f8cd71cb6415c89b8ecaa30f2cac6bb8b0d1da62c047b78c9f230e2e247dc82d716e6424282bcaad19ae2cac6bb905719ae486c5858ec52406474a82bcf5919de2e2490d8b0b23ae474c7624e6d9bda335c73f9203237631c465d8e9b1cda3af46ea8319183a34cc82b51d3a3a646ea89bccd71cfe44dc5e48b0b1d8944de4a185411bda2ab45958d7722422c045868ed3226e2f545858ec4a26f1df419285ff226e2f5c60990130c123bb400591871ede2e2490d91229cb72ab46dd8e5a9fbf2ab45958e011aee44845868ed316023f4c7508e9d1ede2d4459c8b8924362c2c8eb8ec5237615bc7e1863b1ac2446c7654d0d9bde37dc37687491a193f862cb827b1fc149b6592926c965b446c5968d2c9b772ab4595912116022c347698b831fa63a8474e8f6f225214ec59c8b8924362c2c7478fb916fa3d6c6dd8ec4a247475c8dd4e5ba2422c347698b011fa63a847b7912916723a3c6968ed71f71497e0f98c509b772f247658cbd1bee37bc7029121161a3b4c5808fd31d423dbc89491d91f72490c7768dbb029201e497a856f2376497c7038545203e3c7c72d81869793))) (q (q (ReplayFast.packedGroup 6 0x33dc8f68d831dda352450a92eb017e31cc92b8feb22de2b9c87d8c6b1b9e32aa975cc2b15f2405483092eb201937a666b8e7f155a37a47198c8f18562c346f48cd71cfe2be480a9061201a33dc7548b151dda39447168e58991f2c3405f8c8f1af938ce7198b7b199537be6178c2b0dda37bc5ea8fd10e92061c1928c23202539467c58cca991f39446474b7b9c662dec71a92b50e4a32cc7f88f1e9cb328546de82c10c1237e472c4f29961a327c7944f059e0a2d047554b9d98562c346178c2d173a2e7c5d28ed3202a41848328b0d173a3b4c5cf8b99155a35dc73e8ecb19ae2cac88d8edb1be22d3c5868aad19ae446c5958e7f1aee2e7c76e8b0d1be22ab466b911b165639fc6108d77174a2e5c9018bd11b8231b46468e3325e6334c67e8ee920fe37c45868de518da370473f8c2119ae32f459a8b2322ea002464d8c92a0ff3b1483f8ba11976487a5e8cb4f161a335c5cf8b991d4239845a08bd117b2486c80e91b3242a490463a8de71b862fdc7b0876c9dbb3b6476e92c118da37949448b4117122e0c90d91b325e63dfc5c08fb89db733bc7b78edb1eb23b4490d8e61203a37046f58c711ec22fc43be8e9aa0cb419478290d520e243c47b78e7f18b62c346f88c2118da31ac82e8cb120fd4bce5868de518da37045568cd70b2e2e645cb91bb1ec21df43b692f306fe3b147f1917d19363c7a67ecb0d19fa389c50a8eed09960e947104e7d973239f490d8e61242a3b647ac90a319dd39f65a78e7d155a35dc5ce8ed317322e145c38bd117b2486c7308d97242a370c73f8cd7197a2cac80e88e102ae3aec5868df11cfe308463a924118713aee6778f6f1db63aec78c8c711ce23f22851cb0d1be239fc6108dc118da32f401492f30efa45fc8514e7d9be22e6473e8fcd22ba38c463b921b1cc2469490a919b07a2370c58b515d9856335c5568b9f202a41845d28b991f9a2e0c90d8e61234a466c90a8e7f22ba2f248c34e7d961a37c45cc8e7d1842486c73091a5242a37dc6e18cbd0e921a7482f8ed91eb2487c6368cee9f9b2ab466b8b2b1aee407690d901d237532366658c8c985730ac5864b4f969e2c32616cc2d161937c66f88b0c985f30bc586cb0d1f9a3bd47a58b0d179a44845808aad16f231dc72f8dab1b4239f460f8f591dba33bc59c8b41161631e46944ef59dea44848b34ef5979a3e2c5864d299a523b1477a91a10282373a6d0cb0d1f162f3272fcb0d179a3e2c72f4b79955a2c345bc8f8797122e0c90d8f8723752de65868bcd1f16397a7a5cf4b161a2f348908aad1f1640327a5cf4b161a2de45e68da10412459274ece071b9d2c365cb8b0d22423a747728dad22cd3a765858ec51db2448490d8b8516722c0474e8b511d4244a47828bcd161a36745b8914d229638d40838e072376335c91c8e0117263b2c6eb8d61233a34b291ccedb179a44845c38b851b2e48e466b921b161a36745b8914d020e46ec7828b011d3a0fac5859231222e452c7038e351d4244a459c8e8f16a233947088c531f72378473f8c1711321a744708fbf110a3e444604c179d96305c843926d1dda3b0c79a852320a936b67728e7d1b5a307c6378e5f22422c04556825b1aee2cac59c8b4117122f8490d8e611a52475c8dd8edd216a3bd426f8e809b5b3b9489091671dca39f45e68d9d155a36b471a810709a200940cd8c5119a246ec78f8c7117c22c2c5f88ec52256425a6d6cee5179a36748908b01170a45345be92c11f71425e7768dad212d3b965e68d9d22422dc47728cb718de3c4c66b8e7f217e38d408384d1004a33446288f1f23763af45c28be122962fc47038b91207a1c746068dd71d9542fe5e68b71170a398a789ccb7179a3b945b88da5155a35dc66b8b2b1e2639fc85f8e35020e00946688c5119fe46ec7628bf11c8542fe5b88bcd170a398a65bcbcd1dca2dc48908cb71d9642fc7a592b91c6a041c268802519a231448dd8f1f18e2335c6128b491732490c67f8bf11dda3b148958e7ea17f2f345b890bf179a32dc7658cd71df2041c5df4ef9955a35dc5b88da51df23c4c7729121160238d4268802519a231448dd8f1f17e2303c6ef8deb165a44a474c8b85170e465a85fcb851cc5465e6cb92389d7b226465d877d1d7a0c648cb90bf20b232a48534cb7979a3b945b88d9d224232dc5e68ee516e236945568d7719ae2cac7899057170a398a65bcf4b257238d408384d1004a33448dd8f1f18e229cc5cc8cff170a3b148a58cb71e1618fc18c8c0d1d7a4b9a95ccbcd170a398a82bce35020e00946688cff2376415c7624b9398ee32dc4708b92961b2e5c586517da2fa445c78f92b9174133466688eee961b44845869167161a488c8e88aad1cfa397c5e68c6d1bca31246368c791b82397c5568b2b1aee39f478a92f317122e0c5f0921b1cc22c2c5f88ec5237632f45c08e5b22422c049604e5b9f72307c5914c49989238d45e88bd924362c2c72d92411e3e3b148dd86651aaa1c547538eed1e022eb403c8f3520663e247658e250a8200a42ae9010a3a333bc7ac52239db22c365e69121161a3b4c9118bcd22422c347698b01155a35dc66b8b2b23a22ab466b8b2b1aee2ce45a08bd117b2486c7308b0b1d8a40748dd9241166a3a848ec912116023a7463a8aad1cae39fc65e8aad11c2055c78585ff245e309c7764e579d96) (ReplayFast.packedGroup 4 0x398c9188e3524e23c7a6dccb0d173a30845b88db9164a490c7768a151fca3c7c52b82251d4a45b48b58e2b1aba38d48d78d8d22993f965ce88d10a8a3f927c6cb9d169e2be476b8f8c9b4b36945ce4e119c222e765868b9d16be36c484f8f2900122b9c66b8c2b0dce36e473f8c2122d610e48b38e2718e6467c98093051c660d349278f7b1d95389e7138b411d55389e6178b0d185a39fc5af8db1185636e479486e7184245ac41e8e271fd6381466b8d35173a2bfc5948b4d161a2d7c6d88f2918561b9c73f8feb1dda33dc66b4b4d969a2d240d68c2523c23dc48a78d851b0627149379068a2cf459c5a08eaa985730ac5a08eaa985739fc6158b5f22ce2d7c5ce8b4925be3032615cc2f18562d3c5868c2d19ae2d7c7948d351b622e7457c901520c242b46b5911b19ee3bb46e28feb1a26381c05f88031c8e37fc57f4b5f961a2e745af8aad15f22bec7698e7f19ae2cac5b38cef1ede327c7ac8b8917062c2c7c38b6f212244e47ad8ec505ae3b445c58dc3160e3ee25b3cb0d1be22ab466b8b2b1cfe30845b38b0d1bd239fc6108cd7155a2e5c80680bf0a5235f46008ae71cce3b1492b91c51fe63cb2806cc2b161a2e5c66b8e7f15f24054830900d19ee2c547c58eed1c5a37f47968dbd142a0b04762912d263d2d9e7658b6724d2)) (q (ReplayFast.packedGroup 3 0x36945868b4f1be22e7473f8c2119ae2ab457c8d7716563a845ce8b0d19ae2ab45958d771cfe30846e08c9718de096c5c48be1243639848eb90b523763a047b08bf118161df47584ea19d423b645b8901d16822e145c48b0b1eb632ec7628dc31c222c1c63b91b325f23a749574e11969e38445ce8b0d155a2be45a0919524362e145b88afb1da63e347dc91b31b723b2c0b88dee992f36945868df1173a37045568cd7165635dc57c8e7f18422e145c48be12436398458591d7192e46ec6388f6117e2487c3be8e9b1ba236348a68b7116fa4b047dc514d9b4a2e7466b8e7f1eb645347628e35183937be6f791a52372) (ReplayFast.packedGroup 2 0x1b322c3473c8b0d16ee2e726cccb0d1b322e72586cb0d185e30b46f88e7f18422d3c69a90711e0a316c5a08be1243639847558f9b161a30bc6168b9d1b4a37c490d8b9f16162e245a7916716e241c462d8f051cfe308466b8b2917563d6c9308ec5237631c46354f9b9f3631bc6359214969f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40040000000000000000080000000000800000000000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40040000000000000000080000000000800000000000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4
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
    exact eq.mpr (j4.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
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
  exact peel_all [8,59,103,174,186] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b51,b87,b93]) rfl
